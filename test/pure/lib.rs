use std::time::Instant;

pub trait Clock {
    fn now(&self) -> Instant;
}

pub struct SystemClock;

impl Clock for SystemClock {
    fn now(&self) -> Instant {
        Instant::now()
    }
}

pub enum Cmd {
    Save(String),
}

fn file_names(dir: &str) -> Vec<String> {
    std::fs::read_dir(dir)
        .into_iter()
        .flatten()
        .flatten()
        .map(|entry| entry.file_name().to_string_lossy().into_owned())
        .collect()
}

fn complete(word: &str) -> Vec<String> {
    file_names(".")
        .into_iter()
        .filter(|name| name.starts_with(word))
        .collect()
}

fn user() -> String {
    #[cfg_attr(tokstyle, expect(tokstyle::impure, reason = "set before start"))]
    let user = std::env::var("USER");
    user.unwrap_or_default()
}

fn stamp(_: &str) -> u64 {
    Instant::now().elapsed().as_secs()
}

/// Commands by name: calls through this table are followed.
const COMMANDS: &[(&str, fn(&str) -> u64)] = &[("stamp", stamp), ("len", |s| s.len() as u64)];

#[cfg_attr(tokstyle, tokstyle::pure)]
pub fn run(name: &str) -> u64 {
    COMMANDS
        .iter()
        .find(|(n, _)| *n == name)
        .map_or(0, |(_, f)| f(name))
}

#[cfg_attr(tokstyle, tokstyle::pure)]
pub fn update(clock: &dyn Clock, line: &str) -> Vec<Cmd> {
    // Through `dyn`: fine.
    let _started = clock.now();
    let names = complete(line);
    let stamp = names.iter().map(|_| Instant::now()).count();
    vec![Cmd::Save(format!("{} {line} {stamp}", user()))]
}

/// Not marked pure: effects are fine.
pub fn save(cmd: &Cmd) {
    let Cmd::Save(text) = cmd;
    let _ = std::fs::write("out", text);
}
