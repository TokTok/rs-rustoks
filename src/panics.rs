//! Checks that peers can't make the program panic: no index out of bounds,
//! overflow, division by zero or `unwrap` on peer data. Peer data is followed
//! field by field through MIR: locals, references, calls, closures, return
//! values and other crates' summaries. Peer data kept in long-lived state for
//! a later event isn't followed.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use rustc_hir::HirId;
use rustc_hir::def::DefKind;
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_lint::{LateContext, LateLintPass};
use rustc_middle::lint::LintLevelSource;
use rustc_middle::mir::{
    AggregateKind, AssertKind, BinOp, Body, ClearCrossCrate, Local, Operand, Place, ProjectionElem,
    RETURN_PLACE, Rvalue, StatementKind, TerminatorKind,
};
use rustc_middle::ty::{self, Ty, TyCtxt};
use rustc_session::{declare_lint_pass, declare_tool_lint};
use rustc_span::{Span, Spanned, Symbol};

use crate::callgraph::{Graph, resolve};
use crate::eval::{Eval, Value, assignment};
use crate::growth;
use crate::summary;

declare_tool_lint! {
    pub tokstyle::PEER_PANIC,
    Deny,
    "a panic that peers can cause",
    report_in_external_macro: true
}

declare_lint_pass!(Panics => [PEER_PANIC]);

/// Standard functions that panic on some arguments, by type or module and name.
/// The `Receiver` says whether the length of the receiver alone can make the
/// call panic, as with `remove(0)`, or the contents too, as with `truncate`
/// cutting a character. Paths leave out the crate, as `std` shows them for
/// `core` and `alloc`.
const PANICS_ON: &[(&str, &[&str], Receiver)] = &[
    (
        "vec::Vec::<",
        &["remove", "insert", "swap_remove", "split_off", "drain"],
        Receiver::Length,
    ),
    (
        "collections::VecDeque::<",
        &[
            "insert",
            "split_off",
            "drain",
            "rotate_left",
            "rotate_right",
        ],
        Receiver::Length,
    ),
    (
        "collections::vec_deque::VecDeque::<",
        &[
            "insert",
            "split_off",
            "drain",
            "rotate_left",
            "rotate_right",
        ],
        Receiver::Length,
    ),
    (
        "slice::<impl [T]>::",
        &[
            "split_at",
            "split_at_mut",
            "copy_from_slice",
            "clone_from_slice",
            "swap",
            "chunks",
            "chunks_exact",
            "windows",
            "rotate_left",
            "rotate_right",
            "copy_within",
        ],
        Receiver::Length,
    ),
    (
        "str::<impl str>::",
        &["split_at", "split_at_mut"],
        Receiver::Content,
    ),
    (
        "string::String::",
        &[
            "insert",
            "insert_str",
            "remove",
            "truncate",
            "split_off",
            "drain",
            "replace_range",
        ],
        Receiver::Content,
    ),
    (
        "time::Duration::",
        &[
            "from_secs_f64",
            "from_secs_f32",
            "mul_f64",
            "mul_f32",
            "div_f64",
            "div_f32",
        ],
        Receiver::Content,
    ),
];

/// The part of the receiver that can make a call panic: the length only, or the
/// contents too.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Receiver {
    Length,
    Content,
}

/// Returns a description of the panic that a call can cause, if it can, and
/// the `Receiver` for its first argument.
fn call_panics(tcx: TyCtxt<'_>, f: DefId) -> Option<(String, Receiver)> {
    let path = ty::print::with_no_trimmed_paths!(tcx.def_path_str(f));
    let name = tcx.opt_item_name(f)?;
    let name = name.as_str();
    let Some(("std" | "core" | "alloc", path)) = path.split_once("::") else {
        return None;
    };
    if path.starts_with("panicking::") || path.starts_with("rt::begin_panic") {
        return Some(("a panic".to_owned(), Receiver::Content));
    }
    if (path.starts_with("option::Option::<") || path.starts_with("result::Result::<"))
        && matches!(name, "unwrap" | "expect" | "unwrap_err" | "expect_err")
    {
        return Some((format!("`{name}`"), Receiver::Content));
    }
    if path == "ops::Index::index" || path == "ops::IndexMut::index_mut" {
        return Some(("indexing".to_owned(), Receiver::Length));
    }
    PANICS_ON
        .iter()
        .find(|(prefix, names, _)| path.starts_with(prefix) && names.contains(&name))
        .map(|(.., receiver)| (format!("`{name}`"), *receiver))
}

fn operator(op: BinOp) -> &'static str {
    match op {
        BinOp::Add | BinOp::AddUnchecked | BinOp::AddWithOverflow => "+",
        BinOp::Sub | BinOp::SubUnchecked | BinOp::SubWithOverflow => "-",
        BinOp::Mul | BinOp::MulUnchecked | BinOp::MulWithOverflow => "*",
        BinOp::Div => "/",
        BinOp::Rem => "%",
        BinOp::Shl | BinOp::ShlUnchecked => "<<",
        BinOp::Shr | BinOp::ShrUnchecked => ">>",
        _ => "operation",
    }
}

/// A place in a function that can panic, and a description of the panic.
struct Site {
    what: String,
    span: Span,
    lint_root: HirId,
}

/// A step into a value: a field, a variant, the target of a reference, or the
/// elements of a type argument of a collection (not their number). E.g. the
/// keys of a map are `Element(0)` and the values `Element(1)`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Step {
    Deref,
    Field(usize),
    Variant(usize),
    Element(usize),
}

/// Paths have at most this many steps. A deeper part counts as the part that
/// holds it.
const DEPTH: usize = 6;

/// A part of a local. A path that isn't exact stands for something somewhere
/// inside it, e.g. an element of a collection, so it covers all of that part.
#[derive(Clone, PartialEq, Eq)]
struct Path {
    local: Local,
    steps: Vec<Step>,
    exact: bool,
}

impl Path {
    fn whole(local: Local) -> Self {
        Path {
            local,
            steps: Vec::new(),
            exact: true,
        }
    }

    fn step(mut self, step: Step) -> Self {
        if self.exact && self.steps.len() < DEPTH {
            self.steps.push(step);
        } else {
            self.exact = false;
        }
        self
    }

    fn inexact(self) -> Self {
        Path {
            exact: false,
            ..self
        }
    }
}

/// A reference held by a local, with the place in the local (`None` if it's
/// somewhere inside, e.g. in the result of a call) and the target.
#[derive(Clone, PartialEq)]
struct Ref {
    at: Option<Vec<Step>>,
    to: Path,
}

/// The start of peer data in a function.
#[derive(Clone, PartialEq, Eq, Hash)]
enum Start {
    /// Peer data from toxcore or a socket, or sent on a channel by peer code.
    Peers,
    /// A part of a parameter (0 is the first), when a caller passes peer data
    /// in it.
    Param(usize, Vec<Step>),
}

/// The effect of peer data from one start on a function: places that the data
/// can make panic, functions in this crate that get it, and parts of the return
/// value that hold it.
#[derive(Default)]
struct Reached {
    sites: Vec<Site>,
    calls: Vec<(LocalDefId, Start)>,
    /// The parts of the return value that hold peer data.
    returns: Vec<Vec<Step>>,
}

/// The channels that carry peer data between threads: the types they carry,
/// the enums among those, and the variants that peer code makes.
struct Channels<'tcx> {
    carried: HashSet<Ty<'tcx>>,
    enums: HashSet<DefId>,
    sent: HashSet<DefId>,
}

/// The parts of one function's locals that hold peer data.
struct Taint<'a, 'b, 'tcx> {
    analysis: &'b mut Analysis<'a, 'tcx>,
    f: LocalDefId,
    body: &'tcx Body<'tcx>,
    start: Start,
    tainted: HashMap<Local, Vec<Vec<Step>>>,
    /// The references each local holds.
    refs: HashMap<Local, Vec<Ref>>,
    calls: Vec<(LocalDefId, Start)>,
}

impl<'a, 'b, 'tcx> Taint<'a, 'b, 'tcx> {
    fn tcx(&self) -> TyCtxt<'tcx> {
        self.analysis.tcx
    }

    fn paths(&self, place: Place<'tcx>) -> Vec<Path> {
        let steps: Vec<Option<Step>> = place
            .projection
            .iter()
            .map(|elem| match elem {
                ProjectionElem::Deref => Some(Step::Deref),
                ProjectionElem::Field(field, _) => Some(Step::Field(field.as_usize())),
                ProjectionElem::Downcast(_, variant) => Some(Step::Variant(variant.as_usize())),
                // Indexing and the like: a part somewhere inside.
                _ => None,
            })
            .collect();
        self.walk(vec![Path::whole(place.local)], &steps)
    }

    fn walk(&self, mut paths: Vec<Path>, steps: &[Option<Step>]) -> Vec<Path> {
        for &step in steps {
            paths = paths
                .into_iter()
                .flat_map(|path| match step {
                    Some(Step::Deref) => self.deref(path),
                    Some(step) => vec![path.step(step)],
                    None => vec![path.inexact()],
                })
                .collect();
        }
        paths
    }

    /// Returns the targets of the reference at a path, as far as the function
    /// shows them.
    fn deref(&self, path: Path) -> Vec<Path> {
        let mut exact = Vec::new();
        let mut somewhere = Vec::new();
        for r in self.refs.get(&path.local).into_iter().flatten() {
            match &r.at {
                Some(at) if path.exact && *at == path.steps => exact.push(r.to.clone()),
                // A reference elsewhere in the local.
                Some(at) if !at.starts_with(&path.steps) && !path.steps.starts_with(at) => {}
                _ => somewhere.push(r.to.clone().inexact()),
            }
        }
        if exact.is_empty() && somewhere.is_empty() {
            return vec![path.step(Step::Deref)];
        }
        // A reference somewhere in the local, e.g. in a guard from
        // `borrow_mut`, can point to any target of the references in the local,
        // and to anything those targets reach.
        exact.extend(self.reachable(somewhere));
        exact
    }

    /// Returns the targets of the references at or inside a path, as paths
    /// that aren't exact.
    fn held_at(&self, path: &Path) -> Vec<Path> {
        self.refs
            .get(&path.local)
            .into_iter()
            .flatten()
            .filter(|r| match &r.at {
                Some(at) => at.starts_with(&path.steps) || path.steps.starts_with(at),
                None => true,
            })
            .map(|r| r.to.clone().inexact())
            .collect()
    }

    /// Returns the parts of a path that hold peer data, as steps from it.
    fn parts(&self, path: &Path) -> Vec<Vec<Step>> {
        let Some(tainted) = self.tainted.get(&path.local) else {
            return Vec::new();
        };
        tainted
            .iter()
            .filter_map(|t| {
                if path.steps.starts_with(t) {
                    Some(Vec::new())
                } else if t.starts_with(&path.steps) {
                    Some(if path.exact {
                        t[path.steps.len()..].to_vec()
                    } else {
                        Vec::new()
                    })
                } else {
                    None
                }
            })
            .collect()
    }

    fn taint(&mut self, path: &Path) -> bool {
        let tainted = self.tainted.entry(path.local).or_default();
        if tainted.iter().any(|t| path.steps.starts_with(t)) {
            return false;
        }
        tainted.retain(|t| !t.starts_with(&path.steps));
        tainted.push(path.steps.clone());
        true
    }

    fn taint_parts(&mut self, place: Place<'tcx>, parts: &[Vec<Step>]) -> bool {
        let mut changed = false;
        for base in self.paths(place) {
            for part in parts {
                let steps: Vec<Option<Step>> = part.iter().copied().map(Some).collect();
                for path in self.walk(vec![base.clone()], &steps) {
                    changed |= self.taint(&path);
                }
            }
        }
        changed
    }

    /// Returns true if a place is a variant that peer code doesn't make, so it
    /// holds no peer data, e.g. a key press next to a Tox event in one enum.
    fn unsent(&self, place: Place<'tcx>) -> bool {
        let channels = self.analysis.channels;
        place.iter_projections().any(|(base, elem)| {
            matches!(elem, ProjectionElem::Downcast(_, variant)
                if matches!(base.ty(&self.body.local_decls, self.tcx()).ty.kind(), ty::Adt(def, _)
                    if channels.enums.contains(&def.did())
                        && !channels.sent.contains(&def.variant(variant).def_id)))
        })
    }

    fn place_parts(&self, place: Place<'tcx>) -> Vec<Vec<Step>> {
        if self.unsent(place) {
            return Vec::new();
        }
        self.paths(place)
            .iter()
            .flat_map(|path| self.parts(path))
            .collect()
    }

    fn operand_parts(&self, operand: &Operand<'tcx>) -> Vec<Vec<Step>> {
        operand
            .place()
            .map(|place| self.place_parts(place))
            .unwrap_or_default()
    }

    /// Returns true if an operand's value holds peer data.
    fn operand(&self, operand: &Operand<'tcx>) -> bool {
        !self.operand_parts(operand).is_empty()
    }

    /// Returns the references in the value of an operand, with places and
    /// targets.
    fn held(&self, operand: &Operand<'tcx>) -> Vec<Ref> {
        let Some(place) = operand.place() else {
            return Vec::new();
        };
        let ty = place.ty(&self.body.local_decls, self.tcx()).ty;
        if ty.is_ref() || ty.is_raw_ptr() {
            return self
                .walk(self.paths(place), &[Some(Step::Deref)])
                .into_iter()
                .map(|to| Ref {
                    at: Some(Vec::new()),
                    to,
                })
                .collect();
        }
        let mut held = Vec::new();
        for path in self.paths(place) {
            for r in self.refs.get(&path.local).into_iter().flatten() {
                match &r.at {
                    Some(at) if path.exact && at.starts_with(&path.steps) => held.push(Ref {
                        at: Some(at[path.steps.len()..].to_vec()),
                        to: r.to.clone(),
                    }),
                    Some(at) if !at.starts_with(&path.steps) && !path.steps.starts_with(at) => {}
                    _ => held.push(Ref {
                        at: None,
                        to: r.to.clone().inexact(),
                    }),
                }
            }
        }
        held
    }

    fn pointees(&self, operand: &Operand<'tcx>) -> Vec<Path> {
        let ty = operand.ty(&self.body.local_decls, self.tcx());
        let held = self.held(operand).into_iter().map(|r| r.to);
        if ty.is_ref() || ty.is_raw_ptr() {
            held.collect()
        } else {
            held.map(Path::inexact).collect()
        }
    }

    /// Returns the paths and the targets of the references they hold, in turn.
    fn reachable(&self, paths: Vec<Path>) -> Vec<Path> {
        let mut found: Vec<Path> = Vec::new();
        let mut queue = paths;
        while let Some(path) = queue.pop() {
            if found.contains(&path) {
                continue;
            }
            queue.extend(self.held_at(&path));
            found.push(path);
        }
        found
    }

    /// Returns the parts of an argument that hold peer data, as steps from it.
    /// For a reference, these are the parts of its target.
    fn arg_parts(&self, operand: &Operand<'tcx>) -> Vec<Vec<Step>> {
        let mut parts = self.operand_parts(operand);
        let Some(place) = operand.place() else {
            return parts;
        };
        let ty = place.ty(&self.body.local_decls, self.tcx()).ty;
        for pointee in self.reachable(self.pointees(operand)) {
            for part in self.parts(&pointee) {
                parts.push(if ty.is_ref() || ty.is_raw_ptr() {
                    std::iter::once(Step::Deref)
                        .chain(part)
                        .take(DEPTH)
                        .collect()
                } else {
                    Vec::new()
                });
            }
        }
        // Keep only the outermost parts, as a part inside another adds nothing.
        let all = parts.clone();
        parts.retain(|p| !all.iter().any(|q| q != p && p.starts_with(q)));
        parts.sort_by_key(Vec::len);
        parts.dedup();
        parts
    }

    /// Returns true if peer data shapes the argument itself, e.g. the length,
    /// not only the elements.
    fn shapes(&self, operand: &Operand<'tcx>) -> bool {
        let shaped = |parts: Vec<Vec<Step>>| {
            parts
                .iter()
                .any(|part| !matches!(part.first(), Some(Step::Element(_))))
        };
        shaped(self.operand_parts(operand))
            || self
                .reachable(self.pointees(operand))
                .iter()
                .any(|p| shaped(self.parts(p)))
    }

    fn reaches(&self, operand: &Operand<'tcx>) -> bool {
        self.operand(operand) || self.through(operand)
    }

    /// Returns true if peer data is behind the references that an operand
    /// holds.
    fn through(&self, operand: &Operand<'tcx>) -> bool {
        self.reachable(self.pointees(operand))
            .iter()
            .any(|p| !self.parts(p).is_empty())
    }

    fn rvalue_parts(&self, rvalue: &Rvalue<'tcx>) -> Vec<Vec<Step>> {
        let whole = |any: bool| if any { vec![Vec::new()] } else { Vec::new() };
        match rvalue {
            Rvalue::Use(op, _) | Rvalue::Cast(_, op, _) => self.operand_parts(op),
            Rvalue::CopyForDeref(place) => self.place_parts(*place),
            // We follow the target of a reference through the reference
            // instead.
            Rvalue::Ref(..) | Rvalue::RawPtr(..) => Vec::new(),
            Rvalue::Aggregate(kind, operands) => {
                let variant = match **kind {
                    AggregateKind::Adt(def, variant, ..) if self.tcx().adt_def(def).is_enum() => {
                        Some(Step::Variant(variant.as_usize()))
                    }
                    AggregateKind::Array(_) => {
                        return whole(operands.iter().any(|op| self.operand(op)));
                    }
                    _ => None,
                };
                operands
                    .iter_enumerated()
                    .flat_map(|(field, op)| {
                        self.operand_parts(op).into_iter().map(move |part| {
                            variant
                                .into_iter()
                                .chain([Step::Field(field.as_usize())])
                                .chain(part)
                                .collect()
                        })
                    })
                    .collect()
            }
            Rvalue::BinaryOp(_, operands) => {
                whole(self.operand(&operands.0) || self.operand(&operands.1))
            }
            Rvalue::UnaryOp(_, op) | Rvalue::Repeat(op, _) => whole(self.operand(op)),
            Rvalue::Discriminant(place) => whole(!self.place_parts(*place).is_empty()),
            _ => Vec::new(),
        }
    }

    fn rvalue_refs(&self, rvalue: &Rvalue<'tcx>) -> Vec<Ref> {
        match rvalue {
            Rvalue::Ref(_, _, place) | Rvalue::RawPtr(_, place) => self
                .paths(*place)
                .into_iter()
                .map(|to| Ref {
                    at: Some(Vec::new()),
                    to,
                })
                .collect(),
            Rvalue::Use(op, _) | Rvalue::Cast(_, op, _) => self.held(op),
            Rvalue::CopyForDeref(place) => self.held(&Operand::Copy(*place)),
            Rvalue::Aggregate(kind, operands) => {
                let variant = match **kind {
                    AggregateKind::Adt(def, variant, ..) if self.tcx().adt_def(def).is_enum() => {
                        Some(Step::Variant(variant.as_usize()))
                    }
                    _ => None,
                };
                let array = matches!(**kind, AggregateKind::Array(_));
                operands
                    .iter_enumerated()
                    .flat_map(|(field, op)| {
                        self.held(op).into_iter().map(move |r| Ref {
                            at: r.at.filter(|_| !array).map(|at| {
                                variant
                                    .into_iter()
                                    .chain([Step::Field(field.as_usize())])
                                    .chain(at)
                                    .collect()
                            }),
                            to: r.to,
                        })
                    })
                    .collect()
            }
            _ => Vec::new(),
        }
    }

    /// Records the references that a place holds.
    fn point(&mut self, place: Place<'tcx>, held: Vec<Ref>) -> bool {
        if held.is_empty() || place.is_indirect() {
            return false;
        }
        // Find the steps to the place in the local, or `None` once it's
        // somewhere inside.
        let mut at = Some(Vec::new());
        for elem in place.projection {
            at = match (at, elem) {
                (Some(mut at), ProjectionElem::Field(field, _)) => {
                    at.push(Step::Field(field.as_usize()));
                    Some(at)
                }
                (Some(mut at), ProjectionElem::Downcast(_, variant)) => {
                    at.push(Step::Variant(variant.as_usize()));
                    Some(at)
                }
                _ => None,
            };
        }
        let known = self.refs.entry(place.local).or_default();
        let mut changed = false;
        for r in held {
            let r = Ref {
                at: at
                    .clone()
                    .zip(r.at)
                    .map(|(base, at)| base.into_iter().chain(at).collect()),
                ..r
            };
            if !known.contains(&r) {
                known.push(r);
                changed = true;
            }
        }
        changed
    }

    fn from_peers(&self, callee: DefId, args: &[Spanned<Operand<'tcx>>]) -> bool {
        let tcx = self.tcx();
        let carried = &self.analysis.channels.carried;
        let reads_tox = !callee.is_local()
            && tcx.crate_name(callee.krate).as_str() == "toxcore"
            && args
                .iter()
                .any(|arg| holds_handle(tcx, arg.node.ty(&self.body.local_decls, tcx), false, 6));
        reads_tox
            || growth::receives(tcx, callee)
            || args.iter().any(|arg| {
                let ty = arg.node.ty(&self.body.local_decls, tcx);
                growth::channel(tcx, ty.peel_refs(), &["Receiver", "UnboundedReceiver"])
                    .is_some_and(|ty| carried.contains(&ty))
            })
    }

    /// Returns the callee, if it's one of this crate's functions with a body.
    fn local_callee(&self, func: &Operand<'tcx>) -> Option<LocalDefId> {
        let tcx = self.tcx();
        let (callee, generics) = func.const_fn_def()?;
        let resolved = resolve(tcx, self.f, callee, generics).unwrap_or(callee);
        resolved.as_local().filter(|_| {
            tcx.is_mir_available(resolved)
                && matches!(
                    tcx.def_kind(resolved),
                    DefKind::Fn | DefKind::AssocFn | DefKind::Closure
                )
        })
    }

    /// Returns the steps from the first parameter of a closure to the values it
    /// captures. The parameter is the closure or a reference to it, or for a
    /// coroutine, the coroutine behind a `Pin<&mut _>`.
    fn env(&self, def: DefId, kind: &AggregateKind<'tcx>) -> Option<Vec<Step>> {
        match kind {
            AggregateKind::Closure(..) => {
                let env = self.tcx().optimized_mir(def).local_decls[Local::from_usize(1)].ty;
                Some(if env.is_ref() {
                    vec![Step::Deref]
                } else {
                    Vec::new()
                })
            }
            AggregateKind::Coroutine(..) => Some(vec![Step::Field(0), Step::Deref]),
            _ => None,
        }
    }

    /// Records that peer data is passed to a function in this crate.
    fn call(&mut self, f: LocalDefId, start: Start) {
        if !self.calls.contains(&(f, start.clone())) {
            self.calls.push((f, start));
        }
    }

    /// Follows peer data through the function until nothing changes.
    fn spread(&mut self) {
        let body = self.body;
        if let Start::Param(i, steps) = &self.start {
            let path = Path {
                local: Local::from_usize(i + 1),
                steps: steps.clone(),
                exact: true,
            };
            self.taint(&path);
        }
        loop {
            let mut changed = false;
            for block in body.basic_blocks.iter() {
                for statement in &block.statements {
                    let StatementKind::Assign(assign) = &statement.kind else {
                        continue;
                    };
                    let (place, rvalue) = &**assign;
                    changed |= self.point(*place, self.rvalue_refs(rvalue));
                    let parts = self.rvalue_parts(rvalue);
                    if !parts.is_empty() {
                        changed |= self.taint_parts(*place, &parts);
                    }
                    // A closure made from peer data captures it.
                    if let Rvalue::Aggregate(kind, operands) = rvalue
                        && let AggregateKind::Closure(def, _)
                        | AggregateKind::Coroutine(def, _)
                        | AggregateKind::CoroutineClosure(def, _) = **kind
                        && let Some(local) = def.as_local()
                    {
                        let env = self.env(def, kind);
                        for (field, op) in operands.iter_enumerated() {
                            for part in self.operand_parts(op) {
                                let steps = match &env {
                                    Some(env) => env
                                        .iter()
                                        .copied()
                                        .chain([Step::Field(field.as_usize())])
                                        .chain(part)
                                        .take(DEPTH)
                                        .collect(),
                                    None => Vec::new(),
                                };
                                self.call(local, Start::Param(0, steps));
                            }
                        }
                    }
                }
                let TerminatorKind::Call {
                    func,
                    args,
                    destination,
                    ..
                } = &block.terminator().kind
                else {
                    continue;
                };
                // A result that holds a reference can point into the arguments,
                // e.g. with `get_mut`.
                let result = destination.ty(&self.body.local_decls, self.tcx()).ty;
                let held: Vec<Ref> = args
                    .iter()
                    .filter(|_| can_borrow(result))
                    .filter(|arg| {
                        let ty = arg.node.ty(&self.body.local_decls, self.tcx());
                        ty.builtin_deref(true)
                            .is_none_or(|pointee| self.points_into(result, pointee))
                    })
                    .flat_map(|arg| self.pointees(&arg.node))
                    .map(|to| Ref {
                        at: None,
                        to: to.inexact(),
                    })
                    .collect();
                changed |= self.point(*destination, held);
                let reaching: Vec<usize> = (0..args.len())
                    .filter(|&i| self.reaches(&args[i].node))
                    .collect();
                let closures: Vec<(usize, DefId)> = args
                    .iter()
                    .enumerate()
                    .filter_map(|(i, arg)| Some((i, self.closure(&arg.node)?)))
                    .collect();
                // A closure called with peer data gets the data as arguments,
                // e.g. `map` passes the items of the iterator. The closure
                // itself carries the values it captured.
                if reaching
                    .iter()
                    .any(|i| !closures.iter().any(|(j, _)| j == i))
                {
                    for &(_, closure) in &closures {
                        let Some(local) = closure.as_local() else {
                            continue;
                        };
                        for i in 1..self.tcx().optimized_mir(closure).arg_count {
                            self.call(local, Start::Param(i, Vec::new()));
                        }
                    }
                }
                if let Some(callee) = self.local_callee(func) {
                    // The environment of a closure or coroutine gets peer data at
                    // the place where the closure is made.
                    let made = self.tcx().is_closure_like(callee.to_def_id());
                    for &i in reaching.iter().filter(|&&i| !(made && i == 0)) {
                        for steps in self.arg_parts(&args[i].node) {
                            let start = Start::Param(i, steps);
                            self.call(callee, start.clone());
                            match self.analysis.reached(callee, start) {
                                // Values it makes from the peer data it was
                                // given (e.g. a `parse` result) come back to
                                // the caller.
                                Some(reached) => {
                                    changed |= self.taint_parts(*destination, &reached.returns)
                                }
                                // Recursion: treat it as a call that isn't
                                // followed into.
                                None => changed |= self.opaque(args, *destination, false),
                            }
                        }
                    }
                    continue;
                }
                let given = self.start == Start::Peers
                    && func
                        .const_fn_def()
                        .is_some_and(|(callee, _)| self.from_peers(callee, args));
                if given || !reaching.is_empty() {
                    changed |= self.opaque(args, *destination, given);
                }
            }
            if !changed {
                return;
            }
        }
    }

    /// Handles a call that we don't follow into. Peer data reaches the result
    /// and the targets of `&mut` arguments, e.g. `buf.extend(peer)`, or with
    /// `given`, `socket.recv(&mut buf)`. The targets of `&` arguments stay as
    /// they are.
    fn opaque(
        &mut self,
        args: &[Spanned<Operand<'tcx>>],
        destination: Place<'tcx>,
        given: bool,
    ) -> bool {
        let tcx = self.tcx();
        // A result that borrows from the arguments, as with `get` or `iter`,
        // points into them, so we follow it through the contents of the
        // arguments.
        let result = destination.ty(&self.body.local_decls, tcx).ty;
        let borrows = can_borrow(result);
        let passes = |(i, arg): (usize, &Spanned<Operand<'tcx>>)| {
            let ty = arg.node.ty(&self.body.local_decls, tcx);
            // A predicate, e.g. for `find` or `position`, only picks items.
            if picks(tcx, ty) {
                return false;
            }
            if self.operand(&arg.node) {
                return true;
            }
            // The value that a key picks out, as in `get(&key)`, isn't peer
            // data. Apart from the receiver, a reference's target only passes
            // peer data into a result that can hold it.
            let Some(pointee) = ty.builtin_deref(true) else {
                return !borrows && self.through(&arg.node);
            };
            if borrows {
                return false;
            }
            let parts: Vec<Vec<Step>> = self
                .reachable(self.pointees(&arg.node))
                .iter()
                .flat_map(|p| self.parts(p))
                .collect();
            // A collection's elements only pass peer data into a result that
            // can hold them, as in `get` but not `len`.
            let elements = element_types(pointee);
            parts.iter().any(|part| match part.first() {
                Some(Step::Element(k)) => elements.get(*k).is_some_and(|e| self.holds(result, *e)),
                _ => i == 0 || self.holds(result, pointee),
            })
        };
        let mut changed = false;
        if given || args.iter().enumerate().any(passes) {
            changed |= self.taint_parts(destination, &[Vec::new()]);
        }
        for (i, arg) in args.iter().enumerate() {
            let ty = arg.node.ty(&self.body.local_decls, tcx);
            let Some(container) = ty.builtin_deref(true).filter(|_| ty.is_mutable_ptr()) else {
                continue;
            };
            // A source like `recv_from` fills the buffers it's given, but no
            // other arguments.
            let parts = if given {
                if self.holds(container, tcx.types.u8) {
                    vec![Vec::new()]
                } else {
                    Vec::new()
                }
            } else {
                self.stored(container, args, i)
            };
            for part in parts {
                let part: Vec<Option<Step>> = part.into_iter().map(Some).collect();
                for target in self.walk(self.pointees(&arg.node), &part) {
                    changed |= self.taint(&target);
                }
            }
        }
        changed
    }

    /// Returns the parts of a container that a call's other arguments put peer
    /// data in: an element for `push` and `insert`, all of it for `extend`, and
    /// nothing for an argument it can't hold, like an index.
    fn stored(
        &self,
        container: Ty<'tcx>,
        args: &[Spanned<Operand<'tcx>>],
        this: usize,
    ) -> Vec<Vec<Step>> {
        let elements = element_types(container);
        let mut stored = Vec::new();
        for (i, arg) in args.iter().enumerate() {
            let ty = arg.node.ty(&self.body.local_decls, self.tcx());
            if i == this || !self.reaches(&arg.node) {
                continue;
            }
            if let Some(k) = elements.iter().position(|e| *e == ty) {
                stored.push(vec![Step::Element(k)]);
            } else if self.holds(container, ty) {
                return vec![Vec::new()];
            }
        }
        stored
    }

    /// Returns the types that a value of a type is made of, as far as the type
    /// says: the type arguments, and for text, characters and bytes. Types that
    /// take no space, like an allocator, hold nothing.
    fn components(&self, ty: Ty<'tcx>) -> Vec<Ty<'tcx>> {
        let tcx = self.tcx();
        let env = ty::TypingEnv::post_analysis(tcx, self.f.to_def_id());
        let mut types: Vec<Ty<'tcx>> = ty.walk().filter_map(|arg| arg.as_type()).collect();
        let text = types.iter().any(|t| match t.kind() {
            ty::Str => true,
            ty::Adt(def, _) => tcx.is_diagnostic_item(Symbol::intern("String"), def.did()),
            _ => false,
        });
        if text {
            types.extend([tcx.types.str_, tcx.types.char, tcx.types.u8]);
        }
        types.retain(|t| {
            !tcx.layout_of(env.as_query_input(*t))
                .is_ok_and(|layout| layout.is_zst())
        });
        types
    }

    /// Returns true if a value of type `container` can hold one of type `ty`,
    /// as they're made of a type in common. E.g. a map can hold its values,
    /// and a `String` a `&str`.
    fn holds(&self, container: Ty<'tcx>, ty: Ty<'tcx>) -> bool {
        let made = self.components(container);
        self.components(ty).iter().any(|t| made.contains(t))
    }

    /// Returns true if the result of a call can point into the target of an
    /// argument: if the types the result refers to, or failing that its type
    /// arguments, can be inside that target. E.g. the result of `get_mut` points
    /// into the map, not into the key.
    fn points_into(&self, result: Ty<'tcx>, pointee: Ty<'tcx>) -> bool {
        let referred: Vec<Ty<'tcx>> = result
            .walk()
            .filter_map(|arg| arg.as_type())
            .filter_map(|t| {
                if t.is_ref() || t.is_raw_ptr() {
                    t.builtin_deref(true)
                } else {
                    None
                }
            })
            .collect();
        let types = if referred.is_empty() {
            match result.kind() {
                ty::Adt(_, generics) => generics.types().collect(),
                _ => Vec::new(),
            }
        } else {
            referred
        };
        types.is_empty() || types.iter().any(|t| self.holds(pointee, *t))
    }

    /// Returns the closure that an operand holds, if this function made it.
    fn closure(&self, operand: &Operand<'tcx>) -> Option<DefId> {
        let local = operand.place()?.as_local()?;
        self.body
            .basic_blocks
            .iter()
            .flat_map(|b| &b.statements)
            .find_map(|statement| match assignment(local, statement)? {
                Rvalue::Aggregate(kind, _) => match **kind {
                    AggregateKind::Closure(def, _)
                    | AggregateKind::Coroutine(def, _)
                    | AggregateKind::CoroutineClosure(def, _) => Some(def),
                    _ => None,
                },
                _ => None,
            })
    }

    /// Returns the places that peer data can make panic, the functions it's
    /// passed to, and the parts of it that are returned to the caller.
    fn reached(self) -> Reached {
        let tcx = self.tcx();
        let body = self.body;
        let mut reached = Reached {
            calls: self.calls.clone(),
            ..Reached::default()
        };
        reached.returns = self.tainted.get(&RETURN_PLACE).cloned().unwrap_or_default();
        let predecessors = body.basic_blocks.predecessors();
        for (b, block) in body.basic_blocks.iter_enumerated() {
            let terminator = block.terminator();
            let span = terminator.source_info.span;
            // We can't change macros from other crates, like `select!` in tokio.
            if span.in_external_macro(tcx.sess.source_map())
                || span
                    .ctxt()
                    .outer_expn_data()
                    .macro_def_id
                    .is_some_and(|m| !m.is_local())
            {
                continue;
            }
            let eval = Eval::new(tcx, self.f.to_def_id(), body, b);
            let what = match &terminator.kind {
                TerminatorKind::Assert {
                    cond,
                    expected,
                    msg,
                    ..
                } => {
                    if !self.operand(cond) || eval.operand(cond) == Some(Value::Bool(*expected)) {
                        continue;
                    }
                    match &**msg {
                        // A sum or product of lengths and small constants fits.
                        AssertKind::Overflow(op @ (BinOp::Add | BinOp::Mul), l, r)
                            if eval
                                .upper(l)
                                .zip(eval.upper(r))
                                .and_then(|(a, b)| {
                                    if *op == BinOp::Add {
                                        a.checked_add(b)
                                    } else {
                                        a.checked_mul(b)
                                    }
                                })
                                .zip(eval.range(l.ty(&body.local_decls, tcx)))
                                .is_some_and(|(sum, (_, max))| sum <= max) =>
                        {
                            None
                        }
                        // Counting one at a time, a 64-bit counter takes centuries
                        // to overflow, even at a billion a second.
                        AssertKind::Overflow(BinOp::Add, l, r)
                            if [l, r]
                                .iter()
                                .any(|o| eval.operand(o) == Some(Value::Int(1)))
                                && eval
                                    .range(l.ty(&body.local_decls, tcx))
                                    .is_some_and(|(_, max)| max >= i128::from(i64::MAX)) =>
                        {
                            None
                        }
                        AssertKind::BoundsCheck { .. } => Some("an index out of bounds".to_owned()),
                        AssertKind::Overflow(op, ..) => {
                            Some(format!("an overflowing `{}`", operator(*op)))
                        }
                        AssertKind::OverflowNeg(_) => Some("an overflowing negation".to_owned()),
                        AssertKind::DivisionByZero(_) => Some("a division by zero".to_owned()),
                        AssertKind::RemainderByZero(_) => Some("a remainder by zero".to_owned()),
                        _ => None,
                    }
                }
                TerminatorKind::Call { func, args, .. } => {
                    let Some((callee, generics)) = func.const_fn_def() else {
                        continue;
                    };
                    let arg = |i: usize| args.get(i).map(|a| &a.node);
                    let tainted: Vec<usize> = (0..args.len())
                        .filter(|&i| arg(i).is_some_and(|a| self.reaches(a)))
                        .collect();
                    let resolved = resolve(tcx, self.f, callee, generics).unwrap_or(callee);
                    let panics = call_panics(tcx, callee);
                    match panics
                        .as_ref()
                        .map(|(what, receiver)| (what.as_str(), *receiver))
                    {
                        // An explicit panic, as `assert!` makes, behind a branch on peer data.
                        Some(("a panic", _)) => predecessors[b]
                            .iter()
                            .any(|&p| {
                                matches!(&body.basic_blocks[p].terminator().kind,
                                TerminatorKind::SwitchInt { discr, .. } if self.operand(discr))
                            })
                            .then(|| "a panic".to_owned()),
                        // Only the size makes these panic.
                        Some((what @ ("`chunks`" | "`chunks_exact`" | "`windows`"), _)) => {
                            tainted.contains(&1).then(|| what.to_owned())
                        }
                        Some(("indexing", _))
                            if generics.types().count() >= 2
                                && arg(0).zip(arg(1)).is_some_and(|(indexed, index)| {
                                    eval.index_fits(
                                        generics.type_at(0),
                                        generics.type_at(1),
                                        indexed,
                                        index,
                                    )
                                }) =>
                        {
                            None
                        }
                        // Slices of the same fixed length.
                        Some(("`copy_from_slice`" | "`clone_from_slice`", _))
                            if arg(0).and_then(|a| eval.length(a)).is_some_and(|n| {
                                arg(1).and_then(|a| eval.length(a)) == Some(n)
                            }) =>
                        {
                            None
                        }
                        Some((what, receiver)) => {
                            // Indexing text can cut a character.
                            let text = what == "indexing"
                                && generics.types().next().is_some_and(|t| {
                                    match t.peel_refs().kind() {
                                        ty::Str => true,
                                        ty::Adt(def, _) => tcx.is_diagnostic_item(
                                            Symbol::intern("String"),
                                            def.did(),
                                        ),
                                        _ => false,
                                    }
                                });
                            let by_receiver = match receiver {
                                Receiver::Content => tainted.contains(&0),
                                Receiver::Length if text => tainted.contains(&0),
                                Receiver::Length => arg(0).is_some_and(|a| self.shapes(a)),
                            };
                            (by_receiver || tainted.iter().any(|&i| i > 0)).then(|| what.to_owned())
                        }
                        // A function in another crate that panics on a
                        // parameter.
                        None if !resolved.is_local() => summary::panics(tcx, resolved)
                            .iter()
                            .find(|(param, ..)| tainted.contains(param))
                            .map(|(_, what, place)| {
                                format!("{what} in `{}`, at {place}", tcx.def_path_str(resolved))
                            }),
                        None => None,
                    }
                }
                _ => None,
            };
            let Some(what) = what else { continue };
            let ClearCrossCrate::Set(data) =
                &body.source_scopes[terminator.source_info.scope].local_data
            else {
                continue;
            };
            if exempt(tcx, data.lint_root) {
                continue;
            }
            reached.sites.push(Site {
                what,
                span,
                lint_root: data.lint_root,
            });
        }
        reached
    }
}

/// Lints that, when expected with a reason, say that a panic can't happen at
/// that place.
const EXEMPTIONS: &[&str] = &[
    "clippy::expect_used",
    "clippy::unwrap_used",
    "clippy::panic",
    "clippy::unreachable",
];

/// Returns true if the code at `at`, or code around it, says why it can't
/// panic with an `#[expect]` of one of `EXEMPTIONS`.
fn exempt(tcx: TyCtxt<'_>, at: rustc_hir::HirId) -> bool {
    std::iter::once(at)
        .chain(tcx.hir_parent_id_iter(at))
        .flat_map(|id| tcx.hir_attrs(id))
        .any(|attr| {
            // Lint attributes stay unparsed.
            let rustc_hir::Attribute::Unparsed(item) = attr else {
                return false;
            };
            let text = tcx
                .sess
                .source_map()
                .span_to_snippet(item.span)
                .unwrap_or_default();
            (text.contains("expect(") || text.contains("allow("))
                && EXEMPTIONS.iter().any(|lint| text.contains(lint))
        })
}

/// Follows peer data through the crate, function by function, from where it
/// comes in or from some parameters.
struct Analysis<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    channels: &'a Channels<'tcx>,
    cache: HashMap<(LocalDefId, Start), Rc<Reached>>,
    /// The functions and starts being worked out, so recursion stops instead
    /// of looping.
    busy: HashSet<(LocalDefId, Start)>,
}

impl<'a, 'tcx> Analysis<'a, 'tcx> {
    fn new(tcx: TyCtxt<'tcx>, channels: &'a Channels<'tcx>) -> Self {
        Analysis {
            tcx,
            channels,
            cache: HashMap::new(),
            busy: HashSet::new(),
        }
    }

    /// Returns the effect of peer data from one start on a function, unless
    /// that is being worked out already.
    fn reached(&mut self, f: LocalDefId, start: Start) -> Option<Rc<Reached>> {
        let key = (f, start);
        if let Some(reached) = self.cache.get(&key) {
            return Some(Rc::clone(reached));
        }
        if !self.busy.insert(key.clone()) {
            return None;
        }
        let body = self.tcx.optimized_mir(f.to_def_id());
        let reached = match &key.1 {
            Start::Param(i, _) if *i >= body.arg_count => Reached::default(),
            start => {
                let mut taint = Taint {
                    analysis: self,
                    f,
                    body,
                    start: start.clone(),
                    tainted: HashMap::new(),
                    refs: HashMap::new(),
                    calls: Vec::new(),
                };
                taint.spread();
                taint.reached()
            }
        };
        self.busy.remove(&key);
        let reached = Rc::new(reached);
        self.cache.insert(key, Rc::clone(&reached));
        Some(reached)
    }

    /// Returns every function and start reachable from some starts, each with
    /// the root function it was first reached from.
    fn walk(&mut self, starts: Vec<(LocalDefId, Start)>) -> Vec<((LocalDefId, Start), LocalDefId)> {
        let mut seen: HashSet<(LocalDefId, Start)> = starts.iter().cloned().collect();
        let mut order: Vec<((LocalDefId, Start), LocalDefId)> =
            starts.iter().map(|(f, s)| ((*f, s.clone()), *f)).collect();
        let mut queue = order.clone();
        while let Some((node, root)) = queue.pop() {
            let Some(reached) = self.reached(node.0, node.1) else {
                continue;
            };
            for next in &reached.calls {
                if seen.insert(next.clone()) {
                    order.push((next.clone(), root));
                    queue.push((next.clone(), root));
                }
            }
        }
        order
    }
}

/// Returns the type arguments that a collection holds values of, or the element
/// type of a slice or array.
fn element_types(container: Ty<'_>) -> Vec<Ty<'_>> {
    match container.kind() {
        ty::Adt(_, generics) => generics.types().collect(),
        ty::Slice(element) | ty::Array(element, _) => vec![*element],
        _ => Vec::new(),
    }
}

/// Returns true if a value of the type is a predicate: a closure that returns
/// a `bool`, also behind references.
fn picks<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> bool {
    match ty.peel_refs().kind() {
        ty::Closure(_, generics) => generics.as_closure().sig().output().skip_binder().is_bool(),
        ty::FnDef(..) => ty.peel_refs().fn_sig(tcx).output().skip_binder().is_bool(),
        _ => false,
    }
}

/// Returns true if a value of the type can hold a reference, as it has a
/// lifetime or a raw pointer in it.
fn can_borrow(ty: Ty<'_>) -> bool {
    ty.walk()
        .any(|arg| arg.as_region().is_some() || arg.as_type().is_some_and(|t| t.is_raw_ptr()))
}

/// Returns true if a value of the type holds the C handle of a Tox instance: a
/// pointer in one of the toxcore types, e.g. `Tox` or a `Friend` that borrows
/// it, also behind references and inside wrappers like a `Mutex`.
fn holds_handle<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>, in_toxcore: bool, depth: usize) -> bool {
    let Some(depth) = depth.checked_sub(1) else {
        return false;
    };
    match ty.kind() {
        ty::RawPtr(..) => in_toxcore,
        ty::Ref(_, to, _) => holds_handle(tcx, *to, in_toxcore, depth),
        ty::Adt(def, generics) if tcx.crate_name(def.did().krate).as_str() == "toxcore" => {
            def.all_fields().any(|field| {
                holds_handle(
                    tcx,
                    field.ty(tcx, generics).skip_normalization(),
                    true,
                    depth,
                )
            })
        }
        ty::Adt(_, generics) => generics.types().any(|t| holds_handle(tcx, t, false, depth)),
        _ => false,
    }
}

/// Returns the bodies of the crate's functions and closures.
fn bodies(tcx: TyCtxt<'_>) -> Vec<LocalDefId> {
    tcx.hir_body_owners()
        .filter(|&f| {
            matches!(
                tcx.def_kind(f),
                DefKind::Fn | DefKind::AssocFn | DefKind::Closure
            ) && tcx.is_mir_available(f.to_def_id())
        })
        .collect()
}

fn channels<'tcx>(tcx: TyCtxt<'tcx>) -> Channels<'tcx> {
    let graph = Graph::build(tcx);
    let peer = growth::peer_of(tcx, &graph);
    let enums = peer
        .carried
        .iter()
        .filter_map(|t| match t.kind() {
            ty::Adt(def, _) if def.is_enum() => Some(def.did()),
            _ => None,
        })
        .collect();
    Channels {
        carried: peer.carried,
        enums,
        sent: peer.sent,
    }
}

impl<'tcx> LateLintPass<'tcx> for Panics {
    fn check_crate_post(&mut self, cx: &LateContext<'tcx>) {
        let tcx = cx.tcx;
        // Tests only talk to peers that they run themselves.
        if tcx.sess.opts.test {
            return;
        }
        let channels = channels(tcx);
        let mut analysis = Analysis::new(tcx, &channels);
        let starts = bodies(tcx).into_iter().map(|f| (f, Start::Peers)).collect();
        let mut reported = HashSet::new();
        let mut report = |site: &Site, note: String| {
            if !reported.insert(site.span) {
                return;
            }
            let message = format!("peers can make this panic ({})", site.what);
            tcx.emit_node_span_lint(
                PEER_PANIC,
                site.lint_root,
                site.span,
                rustc_errors::DiagDecorator(|diag| {
                    diag.primary_message(message);
                    diag.note(note);
                }),
            );
        };
        for ((f, start), root) in analysis.walk(starts) {
            let Some(reached) = analysis.reached(f, start) else {
                continue;
            };
            for site in &reached.sites {
                report(
                    site,
                    format!(
                        "peer data comes in at `{}`",
                        tcx.def_path_str(root.to_def_id())
                    ),
                );
            }
        }
        // Report the expected places that only callers in other crates can pass
        // peer data to, so the `expect`s there are fulfilled and give the
        // reason for those callers.
        for ((f, start), _) in analysis.walk(param_starts(tcx)) {
            let Some(reached) = analysis.reached(f, start) else {
                continue;
            };
            for site in reached
                .sites
                .iter()
                .filter(|site| expected(tcx, site.lint_root))
            {
                report(site, "callers can pass it peer data".to_owned());
            }
        }
    }
}

/// Returns every parameter of the crate's functions as a start.
fn param_starts(tcx: TyCtxt<'_>) -> Vec<(LocalDefId, Start)> {
    bodies(tcx)
        .into_iter()
        .filter(|&f| tcx.def_kind(f) != DefKind::Closure)
        .flat_map(|f| {
            (0..tcx.optimized_mir(f.to_def_id()).arg_count)
                .map(move |i| (f, Start::Param(i, Vec::new())))
        })
        .collect()
}

/// Returns true if an attribute expects or allows the lint at a place, which
/// says why the place can't panic. Flags like `--cap-lints` don't count.
fn expected(tcx: TyCtxt<'_>, at: HirId) -> bool {
    let spec = tcx.lint_level_spec_at_node(PEER_PANIC, at);
    matches!(spec.src, LintLevelSource::Node { .. }) && (spec.is_expect() || spec.is_allow())
}

/// Returns the parameters that can make each function panic, with the kind of
/// panic and its place, for crates that call it.
pub fn summaries(tcx: TyCtxt<'_>) -> Vec<(DefId, usize, String, String)> {
    let channels = Channels {
        carried: HashSet::new(),
        enums: HashSet::new(),
        sent: HashSet::new(),
    };
    let mut analysis = Analysis::new(tcx, &channels);
    let place = |span: Span| {
        let loc = tcx.sess.source_map().lookup_char_pos(span.lo());
        format!(
            "{}:{}",
            loc.file.name.prefer_remapped_unconditionally(),
            loc.line
        )
    };
    let mut found = Vec::new();
    for (f, start) in param_starts(tcx) {
        let Start::Param(i, _) = start else { continue };
        let first = analysis
            .walk(vec![(f, start)])
            .into_iter()
            .find_map(|((g, s), _)| {
                let reached = analysis.reached(g, s)?;
                let site = reached
                    .sites
                    .iter()
                    .find(|site| !expected(tcx, site.lint_root))?;
                Some((site.what.clone(), place(site.span)))
            });
        if let Some((what, at)) = first {
            found.push((f.to_def_id(), i, what, at));
        }
    }
    found
}
