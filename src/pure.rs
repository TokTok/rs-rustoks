//! Checks that functions marked `#[cfg_attr(tokstyle, tokstyle::pure)]` and
//! everything they call have no effects. Calls through `dyn` aren't followed,
//! so effects can be passed in. A call through a function pointer counts as a
//! call to every function turned into a pointer of that type.

use std::collections::{HashMap, HashSet};

use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_lint::{LateContext, LateLintPass};
use rustc_middle::ty::{self, TyCtxt};
use rustc_session::{declare_lint_pass, declare_tool_lint};
use rustc_span::Symbol;

use crate::callgraph::Graph;
use crate::summary;

declare_tool_lint! {
    pub tokstyle::IMPURE,
    Deny,
    "effects reached from a pure function"
}

declare_lint_pass!(Pure => [IMPURE]);

/// Effects and the path prefixes of the functions that have them. Calls into
/// C are effects too.
const EFFECTS: &[(&str, &[&str])] = &[
    ("uses the file system", &["std::fs::", "tokio::fs::"]),
    ("uses the network", &["std::net::", "tokio::net::"]),
    ("runs a process", &["std::process::", "tokio::process::"]),
    (
        "starts or pauses a thread",
        &[
            "std::thread::spawn",
            "std::thread::sleep",
            "std::thread::Builder::",
            "tokio::spawn",
            "tokio::task::spawn",
        ],
    ),
    (
        "reads the clock",
        &[
            "std::time::Instant::now",
            "std::time::SystemTime::now",
            "chrono::Local::now",
            "chrono::Utc::now",
            "tokio::time::",
        ],
    ),
    ("reads the environment", &["std::env::"]),
    (
        "uses the terminal",
        &[
            "std::io::stdin",
            "std::io::stdout",
            "std::io::stderr",
            "std::io::_print",
            "std::io::_eprint",
        ],
    ),
];

fn effect(tcx: TyCtxt<'_>, callee: DefId) -> Option<&'static str> {
    if tcx.is_foreign_item(callee) {
        return Some("calls C");
    }
    let path = ty::print::with_no_trimmed_paths!(tcx.def_path_str(callee));
    EFFECTS
        .iter()
        .find(|(_, prefixes)| prefixes.iter().any(|p| path.starts_with(p)))
        .map(|(what, _)| *what)
}

/// Returns the effects of calling `callee` in another crate, with the
/// functions that have them.
fn direct_effects(tcx: TyCtxt<'_>, callee: DefId) -> Vec<(String, String)> {
    let mut found = summary::effects(tcx, callee).to_vec();
    if let Some(kind) = effect(tcx, callee) {
        let path = ty::print::with_no_trimmed_paths!(tcx.def_path_str(callee));
        found.push((kind.to_owned(), path));
    }
    found
}

/// Returns one effect of each kind for each function, with the function that
/// has it.
pub fn effects(graph: &Graph<'_>) -> HashMap<LocalDefId, Vec<(String, String)>> {
    let tcx = graph.tcx;
    let mut effects: HashMap<LocalDefId, Vec<(String, String)>> = HashMap::new();
    for &f in &graph.bodies {
        let found = effects.entry(f).or_default();
        for call in &graph.calls[&f] {
            for &callee in graph.callees(call) {
                if graph.local_body(callee).is_none() {
                    for effect in direct_effects(tcx, callee) {
                        if !found.iter().any(|(kind, _)| *kind == effect.0) {
                            found.push(effect);
                        }
                    }
                }
            }
        }
    }
    // Add the effects of each function's callees in this crate.
    loop {
        let mut changed = false;
        for &f in &graph.bodies {
            let mut more = Vec::new();
            for call in &graph.calls[&f] {
                for &callee in graph.callees(call) {
                    if let Some(local) = graph.local_body(callee) {
                        more.extend(effects[&local].iter().cloned());
                    }
                }
            }
            let found = effects.entry(f).or_default();
            for effect in more {
                if !found.iter().any(|(kind, _)| *kind == effect.0) {
                    found.push(effect);
                    changed = true;
                }
            }
        }
        if !changed {
            return effects;
        }
    }
}

impl<'tcx> LateLintPass<'tcx> for Pure {
    fn check_crate_post(&mut self, cx: &LateContext<'tcx>) {
        let graph = Graph::build(cx.tcx);
        let pure = [Symbol::intern("tokstyle"), Symbol::intern("pure")];
        let roots: Vec<LocalDefId> = graph
            .bodies
            .iter()
            .copied()
            .filter(|f| {
                cx.tcx
                    .get_attrs_by_path(f.to_def_id(), &pure)
                    .next()
                    .is_some()
            })
            .collect();
        let reach = graph.reach(&roots);
        for &caller in &reach.order {
            // Report each kind of effect once per function.
            let mut found = HashSet::new();
            for call in &graph.calls[&caller] {
                for &callee in graph.callees(call) {
                    if graph.local_body(callee).is_some() {
                        continue;
                    }
                    for (what, via) in direct_effects(cx.tcx, callee) {
                        if !found.insert(what.clone()) {
                            continue;
                        }
                        let route = reach.route(caller);
                        let full = ty::print::with_no_trimmed_paths!(cx.tcx.def_path_str(callee));
                        // An effect from another crate's summary may be in a
                        // function that the callee calls, so name that function.
                        let via = if full == via {
                            String::new()
                        } else {
                            format!(" through `{via}`")
                        };
                        let message = format!(
                            "`{}` {what}{via}; reached from pure `{}`",
                            cx.tcx.def_path_str(callee),
                            cx.tcx.def_path_str(route[0].to_def_id())
                        );
                        let through = graph.through(&route);
                        let root_span = cx.tcx.def_span(route[0]);
                        cx.tcx.emit_node_span_lint(
                            IMPURE,
                            call.at,
                            call.span,
                            rustc_errors::DiagDecorator(|diag| {
                                diag.primary_message(message);
                                diag.span_note(root_span, "marked pure here");
                                diag.note(through);
                            }),
                        );
                    }
                }
            }
        }
    }
}
