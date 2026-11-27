//! Checks that every collection that peers can grow has a limit. A limit is a
//! comparison of the collection's `len()` that decides whether it grows or
//! shrinks again.

use std::collections::{BTreeSet, HashMap, HashSet};

use rustc_hir::def::{CtorOf, DefKind, Res};
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_hir::{
    BinOpKind, Expr, ExprKind, HirId, Node, Pat, PatExprKind, PatKind, QPath, StmtKind, UnOp,
};
use rustc_lint::{LateContext, LateLintPass};
use rustc_middle::ty::TypeckResults;
use rustc_middle::ty::{self, Ty, TyCtxt};
use rustc_session::{declare_lint_pass, declare_tool_lint};
use rustc_span::{Span, Symbol};

use crate::callgraph::{Graph, Reach, for_each_expr, resolve};
use crate::summary;

declare_tool_lint! {
    pub tokstyle::UNBOUNDED_GROWTH,
    Deny,
    "a collection that peers can grow without a limit"
}

declare_lint_pass!(Growth => [UNBOUNDED_GROWTH]);

const COLLECTIONS: &[&str] = &[
    "Vec",
    "VecDeque",
    "HashMap",
    "HashSet",
    "BTreeMap",
    "BTreeSet",
    "BinaryHeap",
    "String",
];

const GROWS: &[&str] = &[
    "push",
    "push_back",
    "push_front",
    "insert",
    "entry",
    "extend",
    "extend_from_slice",
    "append",
    "push_str",
];

const KEYED: &[&str] = &["HashMap", "HashSet", "BTreeMap", "BTreeSet"];

/// Calls that make a collection smaller.
const SHRINKS: &[&str] = &[
    "pop",
    "pop_back",
    "pop_front",
    "pop_first",
    "pop_last",
    "remove",
    "swap_remove",
    "truncate",
    "clear",
    "drain",
    "retain",
    "split_off",
];

/// Calls that return something inside the collection they're called on.
const INTO: &[&str] = &[
    "entry",
    "or_default",
    "or_insert",
    "or_insert_with",
    "get_mut",
    "first_mut",
    "last_mut",
    "unwrap",
];

pub fn receives(tcx: TyCtxt<'_>, f: DefId) -> bool {
    // Closures have no name.
    let Some(name) = tcx.opt_item_name(f) else {
        return false;
    };
    let name = name.as_str();
    if tcx.is_foreign_item(f) {
        return name.ends_with("_iterate");
    }
    match tcx.crate_name(f.krate).as_str() {
        "toxcore" => matches!(name, "events" | "iterate"),
        "std" => {
            let path = ty::print::with_no_trimmed_paths!(tcx.def_path_str(f));
            path.starts_with("std::net::") && (name.starts_with("recv") || name.starts_with("read"))
        }
        _ => false,
    }
}

/// Returns the type carried by a `std` or `tokio` channel end named in
/// `names`.
pub fn channel<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>, names: &[&str]) -> Option<Ty<'tcx>> {
    let ty::Adt(def, args) = ty.peel_refs().kind() else {
        return None;
    };
    let krate = tcx.crate_name(def.did().krate);
    (matches!(krate.as_str(), "std" | "tokio")
        && names.contains(&tcx.item_name(def.did()).as_str()))
    .then(|| tcx.erase_and_anonymize_regions(args.type_at(0)))
}

fn is_enum(ty: Ty<'_>) -> bool {
    matches!(ty.kind(), ty::Adt(def, _) if def.is_enum())
}

/// Returns true if the key has few values or is a toxcore id like a friend
/// number, which toxcore limits.
fn bounded_key<'tcx>(tcx: TyCtxt<'tcx>, key: Ty<'tcx>) -> bool {
    match key.kind() {
        ty::Bool => true,
        ty::Tuple(keys) => keys.iter().all(|k| bounded_key(tcx, k)),
        ty::Adt(def, _) if def.is_enum() => def.all_fields().next().is_none(),
        ty::Adt(def, args) if def.is_struct() => {
            tcx.crate_name(def.did().krate).as_str() == "toxcore"
                && def.all_fields().count() == 1
                && def
                    .all_fields()
                    .all(|f| f.ty(tcx, args).skip_normalization().is_integral())
        }
        _ => false,
    }
}

fn is_collection(tcx: TyCtxt<'_>, ty: Ty<'_>) -> bool {
    let ty::Adt(def, _) = ty.peel_refs().kind() else {
        return false;
    };
    matches!(tcx.crate_name(def.did().krate).as_str(), "std" | "alloc")
        && COLLECTIONS.contains(&tcx.item_name(def.did()).as_str())
}

/// Returns the field that a collection is in, e.g. `self.peers`, also through a
/// local bound to it. Returns None for other locals, because they're dropped
/// when the function returns.
fn field_expr<'tcx>(tcx: TyCtxt<'tcx>, mut expr: &'tcx Expr<'tcx>) -> Option<&'tcx Expr<'tcx>> {
    loop {
        expr = match expr.kind {
            ExprKind::Path(QPath::Resolved(None, path)) => match path.res {
                Res::Local(id) => match tcx.parent_hir_node(id) {
                    Node::LetStmt(local) => local.init?,
                    _ => return None,
                },
                _ => return None,
            },
            ExprKind::AddrOf(_, _, e)
            | ExprKind::Unary(UnOp::Deref, e)
            | ExprKind::Index(e, ..) => e,
            ExprKind::MethodCall(segment, e, ..) if INTO.contains(&segment.ident.as_str()) => e,
            ExprKind::Field(..) => return Some(expr),
            _ => return None,
        };
    }
}

/// Returns the field as written, without spaces.
fn field<'tcx>(tcx: TyCtxt<'tcx>, expr: &'tcx Expr<'tcx>) -> Option<String> {
    let text = tcx
        .sess
        .source_map()
        .span_to_snippet(field_expr(tcx, expr)?.span)
        .ok()?;
    Some(text.split_whitespace().collect())
}

/// Returns true if the field is declared with a bound in
/// `#[cfg_attr(tokstyle, tokstyle::bounded("..."))]`.
fn declared_bounded<'tcx>(
    tcx: TyCtxt<'tcx>,
    typeck: &TypeckResults<'tcx>,
    expr: &'tcx Expr<'tcx>,
) -> bool {
    let Some(field) = field_expr(tcx, expr) else {
        return false;
    };
    let ExprKind::Field(base, _) = field.kind else {
        return false;
    };
    let (Some(index), ty::Adt(def, _)) = (
        typeck.opt_field_index(field.hir_id),
        typeck.expr_ty_adjusted(base).peel_refs().kind(),
    ) else {
        return false;
    };
    let bounded = [Symbol::intern("tokstyle"), Symbol::intern("bounded")];
    def.is_struct()
        && tcx
            .get_attrs_by_path(def.non_enum_variant().fields[index].did, &bounded)
            .next()
            .is_some()
}

fn variant(tcx: TyCtxt<'_>, res: Res) -> Option<DefId> {
    match res {
        Res::Def(DefKind::Variant, v) => Some(v),
        Res::Def(DefKind::Ctor(CtorOf::Variant, _), ctor) => Some(tcx.parent(ctor)),
        _ => None,
    }
}

fn path_variant(
    tcx: TyCtxt<'_>,
    typeck: &TypeckResults<'_>,
    path: &QPath<'_>,
    id: HirId,
) -> Option<DefId> {
    variant(tcx, typeck.qpath_res(path, id))
}

/// Returns the variants that a pattern matches, or None for any.
fn pattern_variants(
    tcx: TyCtxt<'_>,
    typeck: &TypeckResults<'_>,
    pat: &Pat<'_>,
) -> Option<Vec<DefId>> {
    match pat.kind {
        PatKind::Wild | PatKind::Binding(.., None) => None,
        PatKind::Binding(.., Some(p))
        | PatKind::Box(p)
        | PatKind::Deref(p)
        | PatKind::Ref(p, ..) => pattern_variants(tcx, typeck, p),
        PatKind::TupleStruct(ref path, ..) | PatKind::Struct(ref path, ..) => Some(
            path_variant(tcx, typeck, path, pat.hir_id)
                .into_iter()
                .collect(),
        ),
        PatKind::Expr(e) => match e.kind {
            PatExprKind::Path(ref path) => Some(
                path_variant(tcx, typeck, path, e.hir_id)
                    .into_iter()
                    .collect(),
            ),
            _ => Some(Vec::new()),
        },
        PatKind::Or(pats) => {
            let mut all = Vec::new();
            for p in pats {
                all.extend(pattern_variants(tcx, typeck, p)?);
            }
            Some(all)
        }
        _ => Some(Vec::new()),
    }
}

/// An arm of a `match` on an enum.
struct Arm {
    variants: Option<Vec<DefId>>,
    span: Span,
}

struct Match {
    enum_def: DefId,
    arms: Vec<Arm>,
}

/// Returns the parameter (0 is `self`) that a place is in, also through
/// fields and a local bound to it.
fn param_of<'tcx>(
    tcx: TyCtxt<'tcx>,
    params: &[HirId],
    mut expr: &'tcx Expr<'tcx>,
) -> Option<usize> {
    loop {
        expr = match expr.kind {
            ExprKind::AddrOf(_, _, e)
            | ExprKind::Unary(UnOp::Deref, e)
            | ExprKind::Index(e, ..)
            | ExprKind::Field(e, _) => e,
            ExprKind::MethodCall(segment, e, ..) if INTO.contains(&segment.ident.as_str()) => e,
            ExprKind::Path(QPath::Resolved(None, path)) => match path.res {
                Res::Local(id) => {
                    if let Some(param) = params.iter().position(|p| *p == id) {
                        return Some(param);
                    }
                    match tcx.parent_hir_node(id) {
                        Node::LetStmt(local) => local.init?,
                        _ => return None,
                    }
                }
                _ => return None,
            },
            _ => return None,
        };
    }
}

/// Adds to `found` the fields with a `len()` in `expr`, e.g.
/// `self.buf.len() + n`.
fn lengths<'tcx>(tcx: TyCtxt<'tcx>, expr: &'tcx Expr<'tcx>, found: &mut HashSet<String>) {
    match expr.kind {
        ExprKind::MethodCall(segment, receiver, args, _) => {
            if segment.ident.as_str() == "len"
                && let Some(field) = field(tcx, receiver)
            {
                found.insert(field);
            }
            lengths(tcx, receiver, found);
            for arg in args {
                lengths(tcx, arg, found);
            }
        }
        ExprKind::Binary(_, l, r) => {
            lengths(tcx, l, found);
            lengths(tcx, r, found);
        }
        ExprKind::Unary(_, e) | ExprKind::Cast(e, _) | ExprKind::AddrOf(_, _, e) => {
            lengths(tcx, e, found)
        }
        _ => {}
    }
}

/// Adds the fields whose `len()` a condition compares to `found`, e.g.
/// `self.buf.len() < n` in `if self.buf.len() < n && ready`.
fn compared<'tcx>(tcx: TyCtxt<'tcx>, cond: &'tcx Expr<'tcx>, found: &mut HashSet<String>) {
    match cond.kind {
        ExprKind::Binary(op, l, r) => match op.node {
            BinOpKind::Lt
            | BinOpKind::Le
            | BinOpKind::Gt
            | BinOpKind::Ge
            | BinOpKind::Eq
            | BinOpKind::Ne => {
                lengths(tcx, l, found);
                lengths(tcx, r, found);
            }
            BinOpKind::And | BinOpKind::Or => {
                compared(tcx, l, found);
                compared(tcx, r, found);
            }
            _ => {}
        },
        ExprKind::Unary(UnOp::Not, e) | ExprKind::DropTemps(e) => compared(tcx, e, found),
        ExprKind::Block(block, _) => {
            if let Some(e) = block.expr {
                compared(tcx, e, found);
            }
        }
        _ => {}
    }
}

/// Returns the fields with a `len()` compared in the condition of a branch
/// around `expr`, or of an earlier `if` with a branch that returns, breaks or
/// panics, e.g. `if self.buf.len() >= MAX { return; }`.
fn guards<'tcx>(
    tcx: TyCtxt<'tcx>,
    typeck: &TypeckResults<'tcx>,
    expr: &'tcx Expr<'tcx>,
) -> HashSet<String> {
    let mut found = HashSet::new();
    let mut child = expr.hir_id;
    for (id, node) in tcx.hir_parent_iter(expr.hir_id) {
        match node {
            Node::Expr(e) => match e.kind {
                ExprKind::If(cond, ..) if cond.hir_id != child => compared(tcx, cond, &mut found),
                ExprKind::Closure(_) => break,
                _ => {}
            },
            Node::Arm(arm) => {
                if let Some(guard) = arm.guard
                    && guard.hir_id != child
                {
                    compared(tcx, guard, &mut found);
                }
            }
            Node::Block(block) => {
                let before = block.stmts.iter().take_while(|stmt| stmt.hir_id != child);
                for stmt in before {
                    if let StmtKind::Expr(e) | StmtKind::Semi(e) = stmt.kind
                        && let ExprKind::If(cond, then, other) = e.kind
                        && (typeck.expr_ty(then).is_never()
                            || other.is_some_and(|o| typeck.expr_ty(o).is_never()))
                    {
                        compared(tcx, cond, &mut found);
                    }
                }
            }
            Node::Item(_) | Node::ImplItem(_) | Node::TraitItem(_) => break,
            _ => {}
        }
        child = id;
    }
    found
}

/// Growth of a collection held in a field, a parameter or both.
struct Grows {
    field: Option<String>,
    param: Option<usize>,
    /// Fields with a `len()` that decides if the collection grows.
    guards: HashSet<String>,
    at: HirId,
    span: Span,
}

/// The field or parameter that a call argument comes from.
struct Arg {
    field: Option<String>,
    param: Option<usize>,
    bounded: bool,
}

/// A call to another function, with the arguments and the `len()` guards around
/// the call.
struct Call {
    callee: DefId,
    args: Vec<Arg>,
    guards: HashSet<String>,
    at: HirId,
    span: Span,
}

#[derive(Default)]
struct Facts<'tcx> {
    /// Types sent on the channels it holds a sender for.
    sends: Vec<Ty<'tcx>>,
    /// Types received from the channels it reads.
    receives: Vec<Ty<'tcx>>,
    /// The enum variants it makes.
    makes: Vec<DefId>,
    matches: Vec<Match>,
    grows: Vec<Grows>,
    calls: Vec<Call>,
    /// Fields it shrinks under a `len()` condition, e.g. in
    /// `while self.buf.len() > MAX { self.buf.pop_front(); }`.
    limits: HashSet<String>,
}

impl Facts<'_> {
    fn limited(&self, field: &str, guards: &HashSet<String>) -> bool {
        guards.contains(field) || self.limits.contains(field)
    }
}

fn facts<'tcx>(tcx: TyCtxt<'tcx>, owner: LocalDefId) -> Facts<'tcx> {
    let mut facts = Facts::default();
    let params: Vec<HirId> = tcx
        .hir_body_owned_by(owner)
        .params
        .iter()
        .map(|p| p.pat.hir_id)
        .collect();
    for_each_expr(tcx, owner, |expr, typeck| {
        let arg = |e: &'tcx Expr<'tcx>| Arg {
            field: field(tcx, e),
            param: param_of(tcx, &params, e),
            bounded: declared_bounded(tcx, typeck, e),
        };
        let callee = match expr.kind {
            ExprKind::MethodCall(..) => typeck
                .type_dependent_def_id(expr.hir_id)
                .map(|f| (f, typeck.node_args(expr.hir_id))),
            ExprKind::Call(f, _) => match *typeck.expr_ty(f).kind() {
                ty::FnDef(f, args) => Some((f, args.skip_binder())),
                _ => None,
            },
            _ => None,
        };
        if let Some(callee) = callee.and_then(|(f, args)| resolve(tcx, owner, f, args)) {
            let args: Vec<Arg> = match expr.kind {
                ExprKind::MethodCall(_, receiver, args, _) => {
                    std::iter::once(receiver).chain(args).map(arg).collect()
                }
                ExprKind::Call(_, args) => args.iter().map(arg).collect(),
                _ => Vec::new(),
            };
            facts.calls.push(Call {
                callee,
                args,
                guards: guards(tcx, typeck, expr),
                at: expr.hir_id,
                span: expr.span,
            });
        }
        if let Some(carries) = channel(
            tcx,
            typeck.expr_ty(expr),
            &["Sender", "SyncSender", "UnboundedSender"],
        ) {
            facts.sends.push(carries);
        }
        match expr.kind {
            ExprKind::Path(ref path) => {
                facts
                    .makes
                    .extend(path_variant(tcx, typeck, path, expr.hir_id));
            }
            ExprKind::Struct(path, ..) => {
                facts
                    .makes
                    .extend(path_variant(tcx, typeck, path, expr.hir_id));
            }
            ExprKind::Match(scrutinee, arms, _) => {
                if let ty::Adt(def, _) = typeck.expr_ty(scrutinee).peel_refs().kind()
                    && def.is_enum()
                {
                    facts.matches.push(Match {
                        enum_def: def.did(),
                        arms: arms
                            .iter()
                            .map(|arm| Arm {
                                variants: pattern_variants(tcx, typeck, arm.pat),
                                span: arm.body.span,
                            })
                            .collect(),
                    });
                }
            }
            ExprKind::MethodCall(segment, receiver, ..) => {
                if let Some(carries) = channel(
                    tcx,
                    typeck.expr_ty(receiver),
                    &["Receiver", "UnboundedReceiver"],
                ) {
                    facts.receives.push(carries);
                }
                let collection = typeck.expr_ty(receiver).peel_refs();
                let key = match collection.kind() {
                    ty::Adt(def, args) if KEYED.contains(&tcx.item_name(def.did()).as_str()) => {
                        Some(args.type_at(0))
                    }
                    _ => None,
                };
                let grows = Grows {
                    field: field(tcx, receiver),
                    param: param_of(tcx, &params, receiver),
                    guards: guards(tcx, typeck, expr),
                    at: expr.hir_id,
                    span: expr.span,
                };
                if SHRINKS.contains(&segment.ident.as_str())
                    && is_collection(tcx, collection)
                    && let Some(field) = &grows.field
                    && grows.guards.contains(field)
                {
                    facts.limits.insert(field.clone());
                }
                if GROWS.contains(&segment.ident.as_str())
                    && is_collection(tcx, collection)
                    && !key.is_some_and(|key| bounded_key(tcx, key))
                    && !declared_bounded(tcx, typeck, receiver)
                    && (grows.field.is_some() || grows.param.is_some())
                {
                    facts.grows.push(grows);
                }
            }
            _ => {}
        }
    });
    facts
}

/// The paths that peer data takes: the functions where it comes in, each with
/// a note, the functions those reach, and the `match` arms in other functions
/// that channels bring it to.
pub struct Peer<'tcx> {
    pub roots: Vec<(LocalDefId, Span, &'static str)>,
    pub reach: Reach,
    pub arms: Vec<(LocalDefId, Span)>,
    /// Types carried by the channels that peer data goes through.
    pub carried: HashSet<Ty<'tcx>>,
    /// The variants of those types that peer code makes.
    pub sent: HashSet<DefId>,
}

/// Returns the paths that peer data takes, for checks other than this one.
pub fn peer_of<'tcx>(tcx: TyCtxt<'tcx>, graph: &Graph<'tcx>) -> Peer<'tcx> {
    let facts: HashMap<LocalDefId, Facts<'tcx>> =
        graph.bodies.iter().map(|&f| (f, facts(tcx, f))).collect();
    peer(tcx, graph, &facts)
}

fn peer<'tcx>(
    tcx: TyCtxt<'tcx>,
    graph: &Graph<'tcx>,
    facts: &HashMap<LocalDefId, Facts<'tcx>>,
) -> Peer<'tcx> {
    // Find our functions that get peer data from `events` or `iterate` in
    // toxcore, or from `recv` on a socket. Each gets a note for the diagnostic.
    let mut roots: Vec<(LocalDefId, Span, &'static str)> = graph
        .bodies
        .iter()
        .copied()
        .filter(|f| {
            graph.calls[f].iter().any(|call| {
                graph
                    .callees(call)
                    .iter()
                    .any(|&callee| graph.local_body(callee).is_none() && receives(tcx, callee))
            })
        })
        .map(|f| (f, tcx.def_span(f), "peer data comes in here"))
        .collect();
    // Follow peer data through channels. An enum is followed to the `match`
    // arms for the variants that peer code sends, and other types to the code
    // that receives them. Collect those arms and the functions they're in.
    let mut arms: Vec<(LocalDefId, Span)> = Vec::new();
    let (reach, carried, sent) = loop {
        let starts: Vec<LocalDefId> = roots.iter().map(|(f, ..)| *f).collect();
        let reach = graph.reach(&starts);
        let reached = reach.order.iter().map(|f| &facts[f]);
        let carried: HashSet<Ty<'tcx>> = reached
            .clone()
            .flat_map(|f| f.sends.iter().copied())
            .collect();
        let enums: HashSet<DefId> = carried
            .iter()
            .filter_map(|t| match t.kind() {
                ty::Adt(def, _) if def.is_enum() => Some(def.did()),
                _ => None,
            })
            .collect();
        let sent: HashSet<DefId> = reached
            .flat_map(|f| f.makes.iter().copied())
            .filter(|v| enums.contains(&tcx.parent(*v)))
            .collect();
        let mut more: Vec<(LocalDefId, Span, &str)> = Vec::new();
        arms.clear();
        for &f in &graph.bodies {
            if facts[&f]
                .receives
                .iter()
                .any(|t| carried.contains(t) && !is_enum(*t))
                && !starts.contains(&f)
            {
                more.push((
                    f,
                    tcx.def_span(f),
                    "peer data comes in here, through a channel",
                ));
            }
            for m in facts[&f]
                .matches
                .iter()
                .filter(|m| enums.contains(&m.enum_def))
            {
                let named: HashSet<DefId> = m
                    .arms
                    .iter()
                    .flat_map(|a| a.variants.iter().flatten().copied())
                    .collect();
                for arm in &m.arms {
                    let peers = match &arm.variants {
                        Some(vs) => vs.iter().any(|v| sent.contains(v)),
                        // Any variant that the other arms don't name.
                        None => sent
                            .iter()
                            .any(|v| tcx.parent(*v) == m.enum_def && !named.contains(v)),
                    };
                    if !peers {
                        continue;
                    }
                    arms.push((f, arm.span));
                    for call in graph.calls[&f].iter().filter(|c| arm.span.contains(c.span)) {
                        for &callee in graph.callees(call) {
                            if let Some(local) = graph.local_body(callee)
                                && !starts.contains(&local)
                                && !more.iter().any(|(g, ..)| *g == local)
                            {
                                more.push((
                                    local,
                                    arm.span,
                                    "peer data comes in here, through a channel",
                                ));
                            }
                        }
                    }
                }
            }
        }
        if more.is_empty() {
            break (reach, carried, sent);
        }
        roots.extend(more);
    };

    Peer {
        roots,
        reach,
        arms,
        carried,
        sent,
    }
}

impl<'tcx> LateLintPass<'tcx> for Growth {
    fn check_crate_post(&mut self, cx: &LateContext<'tcx>) {
        let tcx = cx.tcx;
        // Tests only talk to peers that they run themselves.
        if tcx.sess.opts.test {
            return;
        }
        let graph = Graph::build(tcx);
        let facts: HashMap<LocalDefId, Facts<'tcx>> =
            graph.bodies.iter().map(|&f| (f, facts(tcx, f))).collect();

        let Peer {
            roots, reach, arms, ..
        } = peer(tcx, &graph, &facts);

        // Find growth in a field, directly or by another crate's function that
        // the field is passed to.
        let sites_of = |f: LocalDefId, within: Option<Span>| -> Vec<(String, HirId, Span)> {
            let inside = |span: Span| within.is_none_or(|w| w.contains(span));
            let direct = facts[&f]
                .grows
                .iter()
                .filter(|g| inside(g.span))
                .filter_map(|g| Some((g.field.clone()?, g)))
                .filter(|(field, g)| !facts[&f].limited(field, &g.guards))
                .map(|(field, g)| (field, g.at, g.span));
            let called = facts[&f]
                .calls
                .iter()
                .filter(|c| inside(c.span) && graph.local_body(c.callee).is_none())
                .flat_map(|c| {
                    summary::grows(tcx, c.callee)
                        .iter()
                        .filter_map(|&i| c.args.get(i))
                        .filter(|a| !a.bounded)
                        .filter_map(|a| a.field.clone())
                        .filter(|field| !facts[&f].limited(field, &c.guards))
                        .map(|field| (field, c.at, c.span))
                });
            direct.chain(called).collect()
        };
        let mut sites: Vec<(LocalDefId, (String, HirId, Span))> = Vec::new();
        for &f in &reach.order {
            sites.extend(sites_of(f, None).into_iter().map(|s| (f, s)));
        }
        for &(f, span) in &arms {
            if !reach.order.contains(&f) {
                sites.extend(sites_of(f, Some(span)).into_iter().map(|s| (f, s)));
            }
        }
        let mut found = HashSet::new();
        for (f, (field, at, span)) in sites {
            if !found.insert((f, field.clone())) {
                continue;
            }
            let route = if reach.order.contains(&f) {
                reach.route(f)
            } else {
                vec![f]
            };
            let root = route[0];
            let (note_span, note) = roots.iter().find(|(r, ..)| *r == root).map_or(
                (
                    tcx.def_span(root),
                    "peer data comes in here, through a channel",
                ),
                |(_, s, n)| (*s, *n),
            );
            let message = format!(
                "nothing limits how far `{}` grows; reached from `{}`",
                field,
                tcx.def_path_str(root.to_def_id())
            );
            let through = graph.through(&route);
            tcx.emit_node_span_lint(
                UNBOUNDED_GROWTH,
                at,
                span,
                rustc_errors::DiagDecorator(|diag| {
                    diag.primary_message(message);
                    diag.span_note(note_span, note);
                    diag.note(through);
                }),
            );
        }
    }
}

pub fn summaries(tcx: TyCtxt<'_>, graph: &Graph<'_>) -> Vec<(DefId, Vec<usize>)> {
    let facts: HashMap<LocalDefId, Facts<'_>> =
        graph.bodies.iter().map(|&f| (f, facts(tcx, f))).collect();
    let unlimited = |f: LocalDefId, field: &Option<String>, guards: &HashSet<String>| {
        field
            .as_ref()
            .is_none_or(|field| !facts[&f].limited(field, guards))
    };
    let mut grows: HashMap<LocalDefId, BTreeSet<usize>> = graph
        .bodies
        .iter()
        .map(|&f| {
            let direct = facts[&f]
                .grows
                .iter()
                .filter(|g| unlimited(f, &g.field, &g.guards))
                .filter_map(|g| g.param)
                .collect();
            (f, direct)
        })
        .collect();
    loop {
        let mut changed = false;
        for &f in &graph.bodies {
            let mut more = Vec::new();
            for call in &facts[&f].calls {
                let grown: Vec<usize> = match graph.local_body(call.callee) {
                    Some(local) => grows[&local].iter().copied().collect(),
                    None => summary::grows(tcx, call.callee).to_vec(),
                };
                more.extend(
                    grown
                        .iter()
                        .filter_map(|&i| call.args.get(i))
                        .filter(|a| !a.bounded && unlimited(f, &a.field, &call.guards))
                        .filter_map(|a| a.param),
                );
            }
            let found = grows.entry(f).or_default();
            for param in more {
                changed |= found.insert(param);
            }
        }
        if !changed {
            break;
        }
    }
    graph
        .bodies
        .iter()
        .filter(|f| !grows[f].is_empty())
        .map(|f| (f.to_def_id(), grows[f].iter().copied().collect()))
        .collect()
}
