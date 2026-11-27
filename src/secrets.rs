//! Checks that the fields and bytes of a secret, and values made from them, are
//! never formatted. Secret types are marked
//! `#[cfg_attr(tokstyle, tokstyle::secret)]`. A secret itself can go anywhere,
//! since the secret type implements its own formatting.

use std::collections::HashSet;

use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_hir::{Expr, ExprKind, HirId, Node, PatKind, UnOp};
use rustc_lint::{LateContext, LateLintPass};
use rustc_middle::ty::{self, Ty, TyCtxt};
use rustc_session::{declare_lint_pass, declare_tool_lint};
use rustc_span::{Span, Symbol};

use crate::callgraph::Graph;
use crate::flow::{self, Body, Flow, Sinks, Source, args, holds_bytes};
use crate::summary;

declare_tool_lint! {
    pub tokstyle::SHOWN_SECRET,
    Deny,
    "a secret read and formatted",
    report_in_external_macro: true
}

declare_lint_pass!(Secrets => [SHOWN_SECRET]);

const FMT: &[&str] = &["core::fmt::", "alloc::fmt::", "std::fmt::"];

/// Returns true if the type is marked secret, here or in its own crate.
fn marked(tcx: TyCtxt<'_>, def: DefId) -> bool {
    let marker = [Symbol::intern("tokstyle"), Symbol::intern("secret")];
    match def.as_local() {
        Some(_) => tcx.get_attrs_by_path(def, &marker).next().is_some(),
        None => summary::secret(tcx, def),
    }
}

/// Looks through references.
fn is_secret<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> bool {
    matches!(ty.peel_refs().kind(), ty::Adt(def, _) if marked(tcx, def.did()))
}

/// E.g. `Option<SecretKey>`.
fn holds_secret<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> bool {
    ty.walk()
        .any(|arg| arg.as_type().is_some_and(|t| is_secret(tcx, t)))
}

/// Values read from a secret.
struct Read;

impl<'tcx> Source<'tcx> for Read {
    fn keeps(&self, body: &Body<'tcx>, ty: Ty<'tcx>) -> bool {
        holds_secret(body.tcx, ty)
    }

    fn adjusted(&self, body: &Body<'tcx>, expr: &'tcx Expr<'tcx>) -> Option<Option<Span>> {
        let tcx = body.tcx;
        let adjusted = body.typeck.expr_ty_adjusted(expr);
        if holds_secret(tcx, adjusted) {
            return Some(None);
        }
        // A secret coerced to its bytes counts as read, e.g. `&SecretBytes` to
        // `&[u8]`. A secret coerced to `&dyn Debug` doesn't, as its own impl
        // controls the output.
        is_secret(tcx, body.ty(expr)).then(|| holds_bytes(tcx, adjusted).then_some(expr.span))
    }

    fn starts(&self, body: &Body<'tcx>, expr: &'tcx Expr<'tcx>) -> Option<Option<Span>> {
        let tcx = body.tcx;
        let read = match expr.kind {
            ExprKind::Field(base, _) | ExprKind::Index(base, ..) => {
                is_secret(tcx, body.typeck.expr_ty_adjusted(base))
            }
            ExprKind::Unary(UnOp::Deref, base) => is_secret(tcx, body.ty(base)),
            // A value made from a secret counts as read if its type can hold
            // bytes.
            ExprKind::Call(..) | ExprKind::MethodCall(..) if holds_bytes(tcx, body.ty(expr)) => {
                return args(expr)
                    .into_iter()
                    .find(|a| is_secret(tcx, body.ty(a)))
                    .map(|a| Some(a.span));
            }
            _ => false,
        };
        read.then_some(Some(expr.span))
    }

    fn bindings(&self, body: &Body<'tcx>) -> Vec<(HirId, Span)> {
        let tcx = body.tcx;
        body.pats
            .iter()
            .filter_map(|pat| match pat.kind {
                PatKind::Binding(_, id, ..) => Some((id, pat.span)),
                _ => None,
            })
            .filter(|(id, _)| {
                tcx.hir_parent_iter(*id)
                    .map_while(|(_, node)| match node {
                        Node::Pat(p) => Some(Some(p)),
                        Node::PatField(_) => Some(None),
                        _ => None,
                    })
                    .flatten()
                    .any(|p| is_secret(tcx, body.typeck.pat_ty(p)))
            })
            .collect()
    }
}

impl<'tcx> LateLintPass<'tcx> for Secrets {
    fn check_crate_post(&mut self, cx: &LateContext<'tcx>) {
        let tcx = cx.tcx;
        let graph = Graph::build(tcx);
        let bodies = flow::bodies(&graph);
        let is_fmt = |f| flow::is_std(tcx, f, FMT);
        let imported = |f| summary::shows(tcx, f);
        let sinks = Sinks {
            graph: &graph,
            is_sink: &is_fmt,
            imported: &imported,
        };
        let shows = flow::params(&bodies, &sinks, Some(&Read));
        let mut seen = HashSet::new();
        for f in &graph.bodies {
            let mut flow = Flow::new(&bodies[f], &Read);
            flow.spread();
            for shown in flow.reached(&sinks, &shows) {
                if !seen.insert((shown.from, shown.at)) {
                    continue;
                }
                let read = tcx
                    .sess
                    .source_map()
                    .span_to_snippet(shown.from)
                    .unwrap_or_else(|_| "this".to_owned());
                let note = match shown.via {
                    Some(via) => format!("`{}` formats it", tcx.def_path_str(via)),
                    None => "formatted here".to_owned(),
                };
                tcx.emit_node_span_lint(
                    SHOWN_SECRET,
                    shown.at,
                    shown.from,
                    rustc_errors::DiagDecorator(|diag| {
                        diag.primary_message(format!(
                            "`{read}` is read from a secret and formatted"
                        ));
                        diag.span_note(shown.span, note);
                    }),
                );
            }
        }
    }
}

pub fn summaries(tcx: TyCtxt<'_>, graph: &Graph<'_>) -> (Vec<DefId>, Vec<(DefId, Vec<usize>)>) {
    let secrets = tcx
        .hir_crate_items(())
        .definitions()
        .map(LocalDefId::to_def_id)
        .filter(|&d| marked(tcx, d))
        .collect();
    let is_fmt = |f| flow::is_std(tcx, f, FMT);
    let imported = |f| summary::shows(tcx, f);
    let sinks = Sinks {
        graph,
        is_sink: &is_fmt,
        imported: &imported,
    };
    let shows = flow::params(&flow::bodies(graph), &sinks, Some(&Read))
        .into_iter()
        .map(|(f, params)| (f.to_def_id(), params.into_iter().collect()))
        .collect();
    (secrets, shows)
}
