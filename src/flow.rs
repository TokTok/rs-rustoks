//! Follows values through a function's locals, fields, calls and closures. A
//! `Source` says where they start.

use std::collections::{BTreeSet, HashMap};

use rustc_hir::def::Res;
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_hir::intravisit::{self, Visitor};
use rustc_hir::{BodyId, Expr, ExprKind, HirId, LetStmt, Pat, QPath, StructTailExpr};
use rustc_middle::ty::{self, Ty, TyCtxt, TypeckResults};
use rustc_span::{Span, Symbol};

use crate::callgraph::{Graph, resolve};

/// E.g. `String` and `Vec<u8>` can, `usize` and `io::Result<()>` can't.
pub fn holds_bytes<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> bool {
    ty.walk().any(|arg| {
        arg.as_type().is_some_and(|t| match t.kind() {
            ty::Uint(ty::UintTy::U8)
            | ty::Int(ty::IntTy::I8)
            | ty::Char
            | ty::Str
            | ty::Param(_)
            | ty::Alias(..) => true,
            ty::Adt(def, _) => tcx.is_diagnostic_item(Symbol::intern("String"), def.did()),
            _ => false,
        })
    })
}

/// Returns true if `f`'s path starts with one of `prefixes`, e.g. `core::fmt::`.
pub fn is_std(tcx: TyCtxt<'_>, f: DefId, prefixes: &[&str]) -> bool {
    let path = ty::print::with_no_trimmed_paths!(tcx.def_path_str(f));
    prefixes.iter().any(|p| path.starts_with(p))
}

struct Collect<'tcx> {
    tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
    exprs: Vec<&'tcx Expr<'tcx>>,
    lets: Vec<(&'tcx Pat<'tcx>, &'tcx Expr<'tcx>)>,
    pats: Vec<&'tcx Pat<'tcx>>,
}

impl<'tcx> Visitor<'tcx> for Collect<'tcx> {
    type NestedFilter = rustc_middle::hir::nested_filter::OnlyBodies;

    fn maybe_tcx(&mut self) -> TyCtxt<'tcx> {
        self.tcx
    }

    // Walk closures as part of the function they're in. Skip constants.
    fn visit_nested_body(&mut self, id: BodyId) {
        let owner = self.tcx.hir_body_owner_def_id(id);
        if self.tcx.typeck_root_def_id(owner.to_def_id()) == self.owner.to_def_id() {
            intravisit::walk_body(self, self.tcx.hir_body(id));
        }
    }

    fn visit_local(&mut self, local: &'tcx LetStmt<'tcx>) {
        if let Some(init) = local.init {
            self.lets.push((local.pat, init));
        }
        intravisit::walk_local(self, local);
    }

    fn visit_pat(&mut self, pat: &'tcx Pat<'tcx>) {
        self.pats.push(pat);
        intravisit::walk_pat(self, pat);
    }

    fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
        self.exprs.push(expr);
        match expr.kind {
            ExprKind::Let(l) => self.lets.push((l.pat, l.init)),
            ExprKind::Match(scrutinee, arms, _) => {
                self.lets
                    .extend(arms.iter().map(|arm| (arm.pat, scrutinee)));
            }
            _ => {}
        }
        intravisit::walk_expr(self, expr);
    }
}

/// The expressions and patterns of a function, with the bindings made by `let`
/// and `match`.
pub struct Body<'tcx> {
    pub tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
    pub typeck: &'tcx TypeckResults<'tcx>,
    pub exprs: Vec<&'tcx Expr<'tcx>>,
    lets: Vec<(&'tcx Pat<'tcx>, &'tcx Expr<'tcx>)>,
    pub pats: Vec<&'tcx Pat<'tcx>>,
    pub params: Vec<&'tcx Pat<'tcx>>,
}

impl<'tcx> Body<'tcx> {
    pub fn new(tcx: TyCtxt<'tcx>, owner: LocalDefId) -> Self {
        let body = tcx.hir_body_owned_by(owner);
        let mut collect = Collect {
            tcx,
            owner,
            exprs: Vec::new(),
            lets: Vec::new(),
            pats: Vec::new(),
        };
        collect.visit_body(body);
        Body {
            tcx,
            owner,
            typeck: tcx.typeck(owner),
            exprs: collect.exprs,
            lets: collect.lets,
            pats: collect.pats,
            params: body.params.iter().map(|p| p.pat).collect(),
        }
    }

    pub fn ty(&self, expr: &Expr<'tcx>) -> Ty<'tcx> {
        self.typeck.expr_ty(expr)
    }

    pub fn callee(&self, expr: &Expr<'tcx>) -> Option<DefId> {
        let (f, args) = match expr.kind {
            ExprKind::MethodCall(..) => (
                self.typeck.type_dependent_def_id(expr.hir_id)?,
                self.typeck.node_args(expr.hir_id),
            ),
            ExprKind::Call(f, _) => match *self.typeck.expr_ty(f).kind() {
                ty::FnDef(f, args) => (f, args.skip_binder()),
                _ => return None,
            },
            _ => return None,
        };
        resolve(self.tcx, self.owner, f, args).or(Some(f))
    }
}

pub fn bodies<'tcx>(graph: &Graph<'tcx>) -> HashMap<LocalDefId, Body<'tcx>> {
    graph
        .bodies
        .iter()
        .map(|&f| (f, Body::new(graph.tcx, f)))
        .collect()
}

/// Returns a call's arguments, receiver first.
pub fn args<'tcx>(expr: &'tcx Expr<'tcx>) -> Vec<&'tcx Expr<'tcx>> {
    match expr.kind {
        ExprKind::MethodCall(_, receiver, args, _) => {
            std::iter::once(receiver).chain(args).collect()
        }
        ExprKind::Call(_, args) => args.iter().collect(),
        _ => Vec::new(),
    }
}

/// A kind of value that a check follows, and where such values start.
pub trait Source<'tcx> {
    /// Returns true if values of `ty` don't carry the values they're made of,
    /// e.g. a secret made from bytes is a secret again, not a read.
    fn keeps(&self, _body: &Body<'tcx>, _ty: Ty<'tcx>) -> bool {
        false
    }

    /// Like `starts`, for `expr` after coercions.
    fn adjusted(&self, _body: &Body<'tcx>, _expr: &'tcx Expr<'tcx>) -> Option<Option<Span>> {
        None
    }

    /// Returns `Some(Some(span))` if `expr` starts a value at `span`,
    /// `Some(None)` if it holds none, and `None` to look at its parts.
    fn starts(&self, body: &Body<'tcx>, expr: &'tcx Expr<'tcx>) -> Option<Option<Span>>;

    /// Returns the bindings that start a value, e.g. `bytes` in
    /// `SecretKey(bytes)`.
    fn bindings(&self, _body: &Body<'tcx>) -> Vec<(HirId, Span)> {
        Vec::new()
    }
}

/// A value from a `Source` that reaches a call.
pub struct Reached {
    /// The value's start.
    pub from: Span,
    /// The call that the value reaches.
    pub at: HirId,
    /// The argument it is in (0 is the receiver).
    pub arg: usize,
    pub span: Span,
    /// The call the value passes through on the way to the sink, or `None` if
    /// it reaches the sink directly.
    pub via: Option<DefId>,
}

/// The parameters of each function that reach a sink (0 is `self`).
pub type Params = HashMap<LocalDefId, BTreeSet<usize>>;

/// The calls a check looks for, and parameters of functions in other crates
/// that reach them.
pub struct Sinks<'a, 'tcx> {
    pub graph: &'a Graph<'tcx>,
    pub is_sink: &'a dyn Fn(DefId) -> bool,
    pub imported: &'a dyn Fn(DefId) -> &'static [usize],
}

/// The locals in one function that hold a value from a `Source`, each with
/// the span where the value started.
pub struct Flow<'a, 'tcx> {
    pub body: &'a Body<'tcx>,
    source: &'a dyn Source<'tcx>,
    locals: HashMap<HirId, Span>,
}

impl<'a, 'tcx> Flow<'a, 'tcx> {
    pub fn new(body: &'a Body<'tcx>, source: &'a dyn Source<'tcx>) -> Self {
        Flow {
            body,
            source,
            locals: HashMap::new(),
        }
    }

    /// Returns the span where the value of `expr` started, as `expr` is used
    /// after coercions.
    pub fn flows(&self, expr: &'tcx Expr<'tcx>) -> Option<Span> {
        match self.source.adjusted(self.body, expr) {
            Some(from) => from,
            None => self.read(expr),
        }
    }

    fn read(&self, expr: &'tcx Expr<'tcx>) -> Option<Span> {
        if self.source.keeps(self.body, self.body.ty(expr)) {
            return None;
        }
        if let Some(from) = self.source.starts(self.body, expr) {
            return from;
        }
        match expr.kind {
            ExprKind::Path(QPath::Resolved(None, path)) => match path.res {
                Res::Local(id) => self.locals.get(&id).copied(),
                _ => None,
            },
            ExprKind::Field(e, _)
            | ExprKind::Index(e, ..)
            | ExprKind::Unary(_, e)
            | ExprKind::AddrOf(_, _, e)
            | ExprKind::Cast(e, _)
            | ExprKind::Type(e, _)
            | ExprKind::DropTemps(e)
            | ExprKind::Use(e, _)
            | ExprKind::Repeat(e, _) => self.flows(e),
            ExprKind::Block(block, _) => block.expr.and_then(|e| self.flows(e)),
            ExprKind::If(_, then, other) => self
                .flows(then)
                .or_else(|| other.and_then(|e| self.flows(e))),
            ExprKind::Match(_, arms, _) => arms.iter().find_map(|arm| self.flows(arm.body)),
            ExprKind::Tup(es) | ExprKind::Array(es) => es.iter().find_map(|e| self.flows(e)),
            ExprKind::Struct(_, fields, tail) => fields
                .iter()
                .find_map(|f| self.flows(f.expr))
                .or_else(|| match tail {
                    StructTailExpr::Base(e) => self.flows(e),
                    _ => None,
                }),
            // Results of calls that can hold bytes carry the values of the
            // arguments.
            ExprKind::Call(..) | ExprKind::MethodCall(..)
                if holds_bytes(self.body.tcx, self.body.ty(expr)) =>
            {
                args(expr).into_iter().find_map(|a| self.flows(a))
            }
            _ => None,
        }
    }

    fn mark(&mut self, id: HirId, from: Span) -> bool {
        let ty = self.body.typeck.node_type(id);
        if self.source.keeps(self.body, ty) || self.locals.contains_key(&id) {
            return false;
        }
        self.locals.insert(id, from);
        true
    }

    pub fn mark_pat(&mut self, pat: &Pat<'_>, from: Span) -> bool {
        let mut ids = Vec::new();
        pat.each_binding(|_, id, _, _| ids.push(id));
        ids.into_iter()
            .fold(false, |changed, id| self.mark(id, from) | changed)
    }

    /// E.g. `buf` in `&mut buf`.
    fn local(expr: &Expr<'_>) -> Option<HirId> {
        match expr.kind {
            ExprKind::AddrOf(_, _, e) => Self::local(e),
            ExprKind::Path(QPath::Resolved(None, path)) => match path.res {
                Res::Local(id) => Some(id),
                _ => None,
            },
            _ => None,
        }
    }

    /// Follows values through the function until nothing changes.
    pub fn spread(&mut self) {
        let body = self.body;
        for (id, span) in self.source.bindings(body) {
            self.mark(id, span);
        }
        loop {
            let mut changed = false;
            for &(pat, init) in &body.lets {
                if let Some(from) = self.flows(init) {
                    changed |= self.mark_pat(pat, from);
                }
            }
            for &expr in &body.exprs {
                match expr.kind {
                    ExprKind::Assign(lhs, rhs, _) | ExprKind::AssignOp(_, lhs, rhs) => {
                        if let (Some(from), Some(id)) = (self.flows(rhs), Self::local(lhs)) {
                            changed |= self.mark(id, from);
                        }
                    }
                    ExprKind::Call(..) | ExprKind::MethodCall(..) => {
                        let args = args(expr);
                        let Some(from) = args.iter().find_map(|a| self.flows(a)) else {
                            continue;
                        };
                        // E.g. `buf.extend_from_slice(&key.0)` puts the value
                        // into `buf`.
                        if let ExprKind::MethodCall(_, receiver, ..) = expr.kind
                            && let Some(id) = Self::local(receiver)
                            && holds_bytes(body.tcx, body.typeck.node_type(id))
                        {
                            changed |= self.mark(id, from);
                        }
                        // E.g. `key.0.iter().map(|b| ...)` passes the value to
                        // the closure as `b`.
                        for a in &args {
                            if let ExprKind::Closure(closure) = a.kind {
                                for param in body.tcx.hir_body(closure.body).params {
                                    changed |= self.mark_pat(param.pat, from);
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            if !changed {
                return;
            }
        }
    }

    /// Returns the calls that a value reaches: sinks, and functions with a
    /// parameter that reaches a sink.
    pub fn reached(&self, sinks: &Sinks<'_, 'tcx>, params: &Params) -> Vec<Reached> {
        let mut found = Vec::new();
        for &expr in &self.body.exprs {
            let Some(callee) = self.body.callee(expr) else {
                continue;
            };
            let sink = (sinks.is_sink)(callee);
            let taken: Vec<usize> = if sink {
                (0..args(expr).len()).collect()
            } else if let Some(local) = sinks.graph.local_body(callee) {
                if local.to_def_id() != callee {
                    // Parameters of a closure aren't parameters of the
                    // function.
                    continue;
                }
                params
                    .get(&local)
                    .map_or_else(Vec::new, |s| s.iter().copied().collect())
            } else {
                (sinks.imported)(callee).to_vec()
            };
            let args = args(expr);
            for (arg, from) in taken
                .iter()
                .filter_map(|&i| Some((i, self.flows(args.get(i)?)?)))
            {
                found.push(Reached {
                    from,
                    at: expr.hir_id,
                    arg,
                    span: expr.span,
                    via: (!sink).then_some(callee),
                });
            }
        }
        found
    }
}

/// A source that only follows a marked parameter. It keeps apart the same
/// types as the wrapped source, if there is one.
pub struct OnlyParam<'a, 'tcx>(pub Option<&'a dyn Source<'tcx>>);

impl<'tcx> Source<'tcx> for OnlyParam<'_, 'tcx> {
    fn keeps(&self, body: &Body<'tcx>, ty: Ty<'tcx>) -> bool {
        self.0.is_some_and(|s| s.keeps(body, ty))
    }

    fn adjusted(&self, body: &Body<'tcx>, expr: &'tcx Expr<'tcx>) -> Option<Option<Span>> {
        self.keeps(body, body.typeck.expr_ty_adjusted(expr))
            .then_some(None)
    }

    fn starts(&self, _body: &Body<'tcx>, _expr: &'tcx Expr<'tcx>) -> Option<Option<Span>> {
        None
    }
}

/// Returns the parameters of each function that reach a sink, also through
/// its callees. `source` decides which types stay apart, e.g. secrets.
pub fn params<'tcx>(
    bodies: &HashMap<LocalDefId, Body<'tcx>>,
    sinks: &Sinks<'_, 'tcx>,
    source: Option<&dyn Source<'tcx>>,
) -> Params {
    let tcx = sinks.graph.tcx;
    let mut params: Params = HashMap::new();
    loop {
        let mut changed = false;
        for &f in &sinks.graph.bodies {
            let body = &bodies[&f];
            for (i, pat) in body.params.iter().enumerate() {
                if params.get(&f).is_some_and(|s| s.contains(&i))
                    || !holds_bytes(tcx, body.typeck.pat_ty(pat))
                {
                    continue;
                }
                let param = OnlyParam(source);
                let mut flow = Flow::new(body, &param);
                flow.mark_pat(pat, pat.span);
                flow.spread();
                if !flow.reached(sinks, &params).is_empty() {
                    params.entry(f).or_default().insert(i);
                    changed = true;
                }
            }
        }
        if !changed {
            return params;
        }
    }
}
