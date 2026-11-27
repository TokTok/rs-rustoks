//! Checks that toxcore ids, such as friend and group numbers, are not made up
//! or used as plain numbers, as toxcore reuses them. Id types are marked
//! `#[cfg_attr(tokstyle, tokstyle::id)]`, and their own crate may make and
//! unwrap them. Tests are not checked.

use rustc_hir::def::{CtorOf, DefKind, Res};
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_hir::{ExprKind, HirId, PatKind};
use rustc_lint::{LateContext, LateLintPass};
use rustc_middle::ty::{self, TyCtxt};
use rustc_session::{declare_lint_pass, declare_tool_lint};
use rustc_span::{Span, Symbol};

use crate::callgraph::Graph;
use crate::flow::Body;
use crate::summary;

declare_tool_lint! {
    pub tokstyle::RAW_ID,
    Deny,
    "a toxcore id made up or used as a number"
}

declare_lint_pass!(Ids => [RAW_ID]);

fn marked(tcx: TyCtxt<'_>, def: DefId) -> bool {
    let marker = [Symbol::intern("tokstyle"), Symbol::intern("id")];
    match def.as_local() {
        Some(_) => tcx.get_attrs_by_path(def, &marker).next().is_some(),
        None => summary::id(tcx, def),
    }
}

/// Returns the id type, if `res` is another crate's id constructor.
fn made(tcx: TyCtxt<'_>, res: Res) -> Option<DefId> {
    match res {
        Res::Def(DefKind::Ctor(CtorOf::Struct, _), ctor) => {
            let ty = tcx.parent(ctor);
            (!ty.is_local() && marked(tcx, ty)).then_some(ty)
        }
        _ => None,
    }
}

impl<'tcx> LateLintPass<'tcx> for Ids {
    fn check_crate_post(&mut self, cx: &LateContext<'tcx>) {
        let tcx = cx.tcx;
        if tcx.sess.opts.test {
            return;
        }
        let graph = Graph::build(tcx);
        let mut found: Vec<(HirId, Span, String)> = Vec::new();
        for &f in &graph.bodies {
            let body = Body::new(tcx, f);
            for &expr in &body.exprs {
                match expr.kind {
                    ExprKind::Field(base, field) if field.name.as_str() == "0" => {
                        if let ty::Adt(def, _) =
                            body.typeck.expr_ty_adjusted(base).peel_refs().kind()
                            && !def.did().is_local()
                            && marked(tcx, def.did())
                        {
                            found.push((
                                expr.hir_id,
                                expr.span,
                                format!("`{}` is used as a number", tcx.item_name(def.did())),
                            ));
                        }
                    }
                    ExprKind::Path(ref path) => {
                        let res = body.typeck.qpath_res(path, expr.hir_id);
                        if let Some(ty) = made(tcx, res) {
                            found.push((
                                expr.hir_id,
                                expr.span,
                                format!(
                                    "a `{}` is made up; only toxcore makes them",
                                    tcx.item_name(ty)
                                ),
                            ));
                        }
                    }
                    _ => {}
                }
            }
            for pat in &body.pats {
                if let PatKind::TupleStruct(ref path, ..) = pat.kind
                    && let Some(ty) = made(tcx, body.typeck.qpath_res(path, pat.hir_id))
                {
                    found.push((
                        pat.hir_id,
                        pat.span,
                        format!("`{}` is used as a number", tcx.item_name(ty)),
                    ));
                }
            }
        }
        for (at, span, message) in found {
            tcx.emit_node_span_lint(
                RAW_ID,
                at,
                span,
                rustc_errors::DiagDecorator(|diag| {
                    diag.primary_message(message);
                }),
            );
        }
    }
}

pub fn summaries(tcx: TyCtxt<'_>) -> Vec<DefId> {
    tcx.hir_crate_items(())
        .definitions()
        .map(LocalDefId::to_def_id)
        .filter(|&d| marked(tcx, d))
        .collect()
}
