//! Checks that a crate decodes peer text in one place, so every name,
//! message and topic is decoded the same way. Peer text is the bytes that
//! toxcore's functions return. A place is a `from_utf8` call that the text
//! reaches directly or through the crate's own functions.

use std::collections::{HashMap, HashSet};

use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_hir::{Expr, ExprKind, HirId};
use rustc_lint::{LateContext, LateLintPass};
use rustc_middle::ty::TyCtxt;
use rustc_session::{declare_lint_pass, declare_tool_lint};
use rustc_span::Span;

use crate::callgraph::Graph;
use crate::flow::{self, Body, Flow, OnlyParam, Params, Reached, Sinks, Source, holds_bytes};

declare_tool_lint! {
    pub tokstyle::SCATTERED_DECODE,
    Deny,
    "peer text decoded in more than one place"
}

declare_lint_pass!(Decode => [SCATTERED_DECODE]);

fn is_decode(tcx: TyCtxt<'_>, f: DefId) -> bool {
    matches!(tcx.crate_name(f.krate).as_str(), "core" | "alloc" | "std")
        && tcx
            .opt_item_name(f)
            .is_some_and(|n| n.as_str().starts_with("from_utf8"))
}

/// Bytes that toxcore's functions return.
struct Peer;

impl<'tcx> Source<'tcx> for Peer {
    fn starts(&self, body: &Body<'tcx>, expr: &'tcx Expr<'tcx>) -> Option<Option<Span>> {
        let tcx = body.tcx;
        if !matches!(expr.kind, ExprKind::Call(..) | ExprKind::MethodCall(..)) {
            return None;
        }
        let f = body.callee(expr)?;
        (!f.is_local()
            && tcx.crate_name(f.krate).as_str() == "toxcore"
            && holds_bytes(tcx, body.ty(expr)))
        .then_some(Some(expr.span))
    }
}

/// Decode calls reached by each parameter of a function (0 is `self`).
type Places = HashMap<(LocalDefId, usize), HashSet<HirId>>;

fn places_of(graph: &Graph<'_>, places: &Places, reached: &Reached) -> HashSet<HirId> {
    match reached.via {
        None => HashSet::from([reached.at]),
        Some(via) => graph
            .local_body(via)
            .and_then(|f| places.get(&(f, reached.arg)))
            .cloned()
            .unwrap_or_default(),
    }
}

fn places<'tcx>(
    bodies: &HashMap<LocalDefId, Body<'tcx>>,
    sinks: &Sinks<'_, 'tcx>,
) -> (Places, Params) {
    let graph = sinks.graph;
    let mut places: Places = HashMap::new();
    let mut params: Params = HashMap::new();
    loop {
        let mut changed = false;
        for &f in &graph.bodies {
            let body = &bodies[&f];
            for (i, pat) in body.params.iter().enumerate() {
                if !holds_bytes(graph.tcx, body.typeck.pat_ty(pat)) {
                    continue;
                }
                let mut flow = Flow::new(body, &OnlyParam(None));
                flow.mark_pat(pat, pat.span);
                flow.spread();
                let found: HashSet<HirId> = flow
                    .reached(sinks, &params)
                    .iter()
                    .flat_map(|r| places_of(graph, &places, r))
                    .collect();
                if found.is_empty() {
                    continue;
                }
                let known = places.entry((f, i)).or_default();
                if !found.is_subset(known) {
                    known.extend(found);
                    params.entry(f).or_default().insert(i);
                    changed = true;
                }
            }
        }
        if !changed {
            return (places, params);
        }
    }
}

impl<'tcx> LateLintPass<'tcx> for Decode {
    fn check_crate_post(&mut self, cx: &LateContext<'tcx>) {
        let tcx = cx.tcx;
        // Tests may decode text from toxcore however they like.
        if tcx.sess.opts.test {
            return;
        }
        let graph = Graph::build(tcx);
        let bodies = flow::bodies(&graph);
        let is_decode = |f| is_decode(tcx, f);
        let imported = |_| -> &'static [usize] { &[] };
        let sinks = Sinks {
            graph: &graph,
            is_sink: &is_decode,
            imported: &imported,
        };
        let (places, params) = places(&bodies, &sinks);

        // Find the decode calls that each piece of peer text reaches.
        let mut decoded: Vec<(Reached, HashSet<HirId>)> = Vec::new();
        for f in &graph.bodies {
            let mut flow = Flow::new(&bodies[f], &Peer);
            flow.spread();
            for reached in flow.reached(&sinks, &params) {
                let at = places_of(&graph, &places, &reached);
                decoded.push((reached, at));
            }
        }
        // Pick the place where most peer text is decoded. The rest should use
        // that place too.
        let mut uses: HashMap<HirId, usize> = HashMap::new();
        for at in decoded.iter().flat_map(|(_, at)| at) {
            *uses.entry(*at).or_default() += 1;
        }
        if uses.len() < 2 {
            return;
        }
        let Some(main) = uses
            .iter()
            .max_by_key(|(at, n)| (**n, std::cmp::Reverse(tcx.hir_span(**at))))
            .map(|(at, _)| *at)
        else {
            return;
        };
        let main_span = tcx.hir_span(main);
        let mut seen = HashSet::new();
        for (reached, at) in decoded {
            if at.contains(&main) || !seen.insert(reached.at) {
                continue;
            }
            tcx.emit_node_span_lint(
                SCATTERED_DECODE,
                reached.at,
                reached.span,
                rustc_errors::DiagDecorator(|diag| {
                    diag.primary_message("peer text is decoded in more than one place");
                    diag.span_note(reached.from, "it comes from here");
                    diag.span_note(main_span, "most of it is decoded here");
                }),
            );
        }
    }
}
