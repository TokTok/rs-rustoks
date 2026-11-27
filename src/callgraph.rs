//! The crate's call graph, including calls through closures and function
//! pointers.

use std::collections::{HashMap, VecDeque};

use rustc_hir::def::DefKind;
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_hir::intravisit::{self, Visitor};
use rustc_hir::{BodyId, Expr, ExprKind, HirId};
use rustc_middle::ty::adjustment::{Adjust, PointerCoercion};
use rustc_middle::ty::{self, Instance, InstanceKind, Ty, TyCtxt, TypeckResults};
use rustc_span::Span;

struct Exprs<'tcx, F> {
    tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
    typeck: &'tcx TypeckResults<'tcx>,
    f: F,
}

impl<'tcx, F: FnMut(&'tcx Expr<'tcx>, &'tcx TypeckResults<'tcx>)> Visitor<'tcx> for Exprs<'tcx, F> {
    type NestedFilter = rustc_middle::hir::nested_filter::OnlyBodies;

    fn maybe_tcx(&mut self) -> TyCtxt<'tcx> {
        self.tcx
    }

    // Walk closures as part of the function they're in. Skip array lengths
    // and other constants, as those have their own type results.
    fn visit_nested_body(&mut self, id: BodyId) {
        let owner = self.tcx.hir_body_owner_def_id(id);
        if self.tcx.typeck_root_def_id(owner.to_def_id()) == self.owner.to_def_id() {
            intravisit::walk_body(self, self.tcx.hir_body(id));
        }
    }

    fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
        (self.f)(expr, self.typeck);
        intravisit::walk_expr(self, expr);
    }
}

/// Calls `f` on every expression in the body of `owner` and in its closures.
pub fn for_each_expr<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
    f: impl FnMut(&'tcx Expr<'tcx>, &'tcx TypeckResults<'tcx>),
) {
    let mut visitor = Exprs {
        tcx,
        owner,
        typeck: tcx.typeck(owner),
        f,
    };
    visitor.visit_body(tcx.hir_body_owned_by(owner));
}

pub enum Callee<'tcx> {
    Item(DefId),
    /// A function pointer of this type, with regions erased.
    Pointer(Ty<'tcx>),
}

pub struct Call<'tcx> {
    pub callee: Callee<'tcx>,
    pub at: HirId,
    pub span: Span,
}

pub fn resolve<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
    def_id: DefId,
    args: ty::GenericArgsRef<'tcx>,
) -> Option<DefId> {
    // Skip constructors of tuple structs and variants, which are called like
    // functions.
    if !matches!(tcx.def_kind(def_id), DefKind::Fn | DefKind::AssocFn) {
        return None;
    }
    let typing_env = ty::TypingEnv::post_analysis(tcx, owner);
    let args = tcx.erase_and_anonymize_regions(args);
    match Instance::try_resolve(tcx, typing_env, def_id, args) {
        Ok(Some(instance)) => match instance.def {
            InstanceKind::Item(callee) => Some(callee),
            // A `dyn` call: the callee was passed in.
            _ => None,
        },
        // A trait method on a generic type: the implementation was passed in
        // too.
        _ => Some(def_id),
    }
}

fn made_pointer(typeck: &TypeckResults<'_>, expr: &Expr<'_>) -> bool {
    typeck.expr_adjustments(expr).iter().any(|a| {
        matches!(
            a.kind,
            Adjust::Pointer(
                PointerCoercion::ReifyFnPointer(_) | PointerCoercion::ClosureFnPointer(_)
            )
        )
    })
}

pub struct Graph<'tcx> {
    pub tcx: TyCtxt<'tcx>,
    /// Functions with bodies, in source order. Closures belong to the function
    /// they're in.
    pub bodies: Vec<LocalDefId>,
    pub calls: HashMap<LocalDefId, Vec<Call<'tcx>>>,
    pointers: HashMap<Ty<'tcx>, Vec<DefId>>,
}

/// The functions we reach from some roots, in the order we reach them.
pub struct Reach {
    pub order: Vec<LocalDefId>,
    from: HashMap<LocalDefId, Option<LocalDefId>>,
}

impl Reach {
    /// Returns the functions on the way from a root to `f`, root first.
    pub fn route(&self, f: LocalDefId) -> Vec<LocalDefId> {
        let mut route = vec![f];
        while let Some(Some(from)) = self.from.get(route.last().unwrap()) {
            route.push(*from);
        }
        route.reverse();
        route
    }
}

impl<'tcx> Graph<'tcx> {
    pub fn build(tcx: TyCtxt<'tcx>) -> Self {
        let bodies: Vec<LocalDefId> = tcx
            .hir_body_owners()
            .filter(|f| tcx.typeck_root_def_id(f.to_def_id()) == f.to_def_id())
            .collect();
        let mut calls = HashMap::new();
        let mut pointers: HashMap<Ty<'tcx>, Vec<DefId>> = HashMap::new();
        for &owner in &bodies {
            let mut found = Vec::new();
            for_each_expr(tcx, owner, |expr, typeck| {
                let pointer_type =
                    || tcx.erase_and_anonymize_regions(typeck.expr_ty_adjusted(expr));
                let callee = match expr.kind {
                    ExprKind::MethodCall(..) => typeck
                        .type_dependent_def_id(expr.hir_id)
                        .and_then(|f| resolve(tcx, owner, f, typeck.node_args(expr.hir_id)))
                        .map(Callee::Item),
                    // Functions called or passed on, e.g. to `map`.
                    ExprKind::Path(_) => match *typeck.expr_ty(expr).kind() {
                        // Regions are erased before resolving.
                        ty::FnDef(f, args) => resolve(tcx, owner, f, args.skip_binder()).map(|f| {
                            if made_pointer(typeck, expr) {
                                pointers.entry(pointer_type()).or_default().push(f);
                            }
                            Callee::Item(f)
                        }),
                        _ => None,
                    },
                    ExprKind::Closure(closure) => {
                        if made_pointer(typeck, expr) {
                            pointers
                                .entry(pointer_type())
                                .or_default()
                                .push(closure.def_id.to_def_id());
                        }
                        None
                    }
                    ExprKind::Call(f, _) => match typeck.expr_ty_adjusted(f).kind() {
                        ty::FnPtr(..) => Some(Callee::Pointer(
                            tcx.erase_and_anonymize_regions(typeck.expr_ty_adjusted(f)),
                        )),
                        _ => None,
                    },
                    _ => None,
                };
                if let Some(callee) = callee {
                    found.push(Call {
                        callee,
                        at: expr.hir_id,
                        span: expr.span,
                    });
                }
            });
            calls.insert(owner, found);
        }
        Graph {
            tcx,
            bodies,
            calls,
            pointers,
        }
    }

    /// A call through a function pointer reaches every function turned into a
    /// pointer of its type.
    pub fn callees<'a>(&'a self, call: &'a Call<'tcx>) -> &'a [DefId] {
        match &call.callee {
            Callee::Item(f) => std::slice::from_ref(f),
            Callee::Pointer(ty) => self.pointers.get(ty).map_or(&[], Vec::as_slice),
        }
    }

    /// Returns the function in this crate that `f` is part of, if any.
    pub fn local_body(&self, f: DefId) -> Option<LocalDefId> {
        self.tcx
            .typeck_root_def_id(f)
            .as_local()
            .filter(|f| self.calls.contains_key(f))
    }

    pub fn reach(&self, roots: &[LocalDefId]) -> Reach {
        let mut from: HashMap<LocalDefId, Option<LocalDefId>> =
            roots.iter().map(|r| (*r, None)).collect();
        let mut order: Vec<LocalDefId> = roots.to_vec();
        let mut queue: VecDeque<LocalDefId> = roots.iter().copied().collect();
        while let Some(caller) = queue.pop_front() {
            for call in &self.calls[&caller] {
                for &callee in self.callees(call) {
                    if let Some(local) = self.local_body(callee)
                        && !from.contains_key(&local)
                    {
                        from.insert(local, Some(caller));
                        order.push(local);
                        queue.push_back(local);
                    }
                }
            }
        }
        Reach { order, from }
    }

    /// E.g. "through `update` -> `handle_key_event`".
    pub fn through(&self, route: &[LocalDefId]) -> String {
        let names: Vec<String> = route
            .iter()
            .map(|f| format!("`{}`", self.tcx.def_path_str(f.to_def_id())))
            .collect();
        format!("through {}", names.join(" -> "))
    }
}
