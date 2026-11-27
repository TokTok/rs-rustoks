//! Summaries of other crates, which rs-rustoks wrote when it ran on them, as
//! tab-separated lines:
//!
//! - `tokstyle effect <hash> <kind> <via>`: an effect that a function reaches.
//! - `tokstyle grows <hash> <param>`: a parameter that the function grows
//!   without a limit (0 is `self`).
//! - `tokstyle shows <hash> <param>`: a parameter that the function formats.
//! - `tokstyle panics <hash> <param> <what> <where>`: a parameter that can
//!   make the function panic.
//! - `tokstyle secret <hash>`: a secret type.
//! - `tokstyle id <hash>`: an id type.
//!
//! Bazel puts the summaries of a crate's dependencies where clippy's config
//! would be, as rules_rust gives the driver no other input of ours.

use std::collections::{HashMap, HashSet};
use std::sync::OnceLock;

use rustc_hir::def_id::DefId;
use rustc_middle::ty::TyCtxt;

pub const PREFIX: &str = "tokstyle";

#[derive(Default)]
pub struct Imported {
    effects: HashMap<String, Vec<(String, String)>>,
    grows: HashMap<String, Vec<usize>>,
    shows: HashMap<String, Vec<usize>>,
    secrets: HashSet<String>,
    ids: HashSet<String>,
    panics: HashMap<String, Vec<(usize, String, String)>>,
}

static IMPORTED: OnceLock<Imported> = OnceLock::new();

pub fn key(tcx: TyCtxt<'_>, f: DefId) -> String {
    tcx.def_path_hash(f).0.to_hex()
}

fn load() -> Imported {
    let mut imported = Imported::default();
    let Some(dir) = std::env::var_os("CLIPPY_CONF_DIR") else {
        return imported;
    };
    let Ok(text) = std::fs::read_to_string(std::path::Path::new(&dir).join("clippy.toml")) else {
        return imported;
    };
    for line in text.lines() {
        match line.split('\t').collect::<Vec<_>>()[..] {
            [PREFIX, "effect", hash, kind, via] => {
                imported
                    .effects
                    .entry(hash.to_owned())
                    .or_default()
                    .push((kind.to_owned(), via.to_owned()));
            }
            [PREFIX, kind @ ("grows" | "shows"), hash, param] => {
                let params = match kind {
                    "grows" => &mut imported.grows,
                    _ => &mut imported.shows,
                };
                if let Ok(param) = param.parse() {
                    params.entry(hash.to_owned()).or_default().push(param);
                }
            }
            [PREFIX, "secret", hash] => {
                imported.secrets.insert(hash.to_owned());
            }
            [PREFIX, "id", hash] => {
                imported.ids.insert(hash.to_owned());
            }
            [PREFIX, "panics", hash, param, what, place] => {
                if let Ok(param) = param.parse() {
                    imported.panics.entry(hash.to_owned()).or_default().push((
                        param,
                        what.to_owned(),
                        place.to_owned(),
                    ));
                }
            }
            _ => {}
        }
    }
    imported
}

fn imported() -> &'static Imported {
    IMPORTED.get_or_init(load)
}

pub fn effects(tcx: TyCtxt<'_>, f: DefId) -> &'static [(String, String)] {
    imported()
        .effects
        .get(&key(tcx, f))
        .map_or(&[], Vec::as_slice)
}

pub fn grows(tcx: TyCtxt<'_>, f: DefId) -> &'static [usize] {
    imported()
        .grows
        .get(&key(tcx, f))
        .map_or(&[], Vec::as_slice)
}

pub fn shows(tcx: TyCtxt<'_>, f: DefId) -> &'static [usize] {
    imported()
        .shows
        .get(&key(tcx, f))
        .map_or(&[], Vec::as_slice)
}

pub fn secret(tcx: TyCtxt<'_>, def: DefId) -> bool {
    imported().secrets.contains(&key(tcx, def))
}

pub fn id(tcx: TyCtxt<'_>, def: DefId) -> bool {
    imported().ids.contains(&key(tcx, def))
}

pub fn panics(tcx: TyCtxt<'_>, f: DefId) -> &'static [(usize, String, String)] {
    imported()
        .panics
        .get(&key(tcx, f))
        .map_or(&[], Vec::as_slice)
}
