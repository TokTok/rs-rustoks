use std::collections::HashMap;
use std::net::UdpSocket;
use std::sync::mpsc;

#[derive(Default)]
pub struct Peers {
    pub seen: HashMap<u8, usize>,
    pub log: Vec<u8>,
    pub recent: Vec<u8>,
    pub names: Vec<String>,
    pub kept: Vec<u8>,
    pub all: Vec<u8>,
    pub trimmed: Vec<u8>,
    pub capped: Vec<u8>,
    pub noted: Vec<u8>,
}

pub fn serve(socket: &UdpSocket, tx: &mpsc::Sender<u8>) -> std::io::Result<()> {
    let mut buf = [0; 1];
    socket.recv_from(&mut buf)?;
    tx.send(buf[0]).ok();
    Ok(())
}

/// Receives the bytes that `serve` sends.
pub fn run(rx: &mpsc::Receiver<u8>, peers: &mut Peers) {
    for byte in rx.iter() {
        handle(peers, byte);
    }
}

fn handle(peers: &mut Peers, byte: u8) {
    *peers.seen.entry(byte).or_default() += 1;
    peers.log.push(byte);
    if peers.recent.len() >= 16 {
        peers.recent.remove(0);
    }
    peers.recent.push(byte);
    let mut local = Vec::new();
    local.push(byte);
    keep(peers, byte);
    name(peers, byte);
    more(peers, byte);
}

/// Limits after and before the growth, and a comparison that decides nothing.
fn more(peers: &mut Peers, byte: u8) {
    peers.trimmed.push(byte);
    while peers.trimmed.len() > 16 {
        peers.trimmed.remove(0);
    }
    if peers.capped.len() >= 16 {
        return;
    }
    peers.capped.push(byte);
    if peers.noted.len() == 0 {
        println!("first");
    }
    peers.noted.push(byte);
}

/// Growth through locals bound to fields.
fn keep(peers: &mut Peers, byte: u8) {
    let kept = &mut peers.kept;
    if kept.len() < 100 {
        kept.push(byte);
    }
    let all = &mut peers.all;
    all.push(byte);
}

#[cfg_attr(tokstyle, expect(tokstyle::unbounded_growth, reason = "tests only"))]
fn name(peers: &mut Peers, byte: u8) {
    peers.names.push(byte.to_string());
}

/// Peers don't reach this.
pub fn start(peers: &mut Peers) {
    peers.log.push(0);
}

pub enum Msg {
    Peer(u8),
    Key(u8),
}

#[derive(Default)]
pub struct State {
    pub from_peers: Vec<u8>,
    pub keys: Vec<u8>,
}

pub fn listen(socket: &UdpSocket, tx: &mpsc::Sender<Msg>) -> std::io::Result<()> {
    let mut buf = [0; 1];
    socket.recv_from(&mut buf)?;
    tx.send(Msg::Peer(buf[0])).ok();
    Ok(())
}

pub fn type_key(tx: &mpsc::Sender<Msg>) {
    tx.send(Msg::Key(1)).ok();
}

/// Only the arm for the variant from peers gets peer data.
pub fn update(state: &mut State, msg: Msg) {
    match msg {
        Msg::Peer(byte) => on_peer(state, byte),
        Msg::Key(key) => on_key(state, key),
    }
}

fn on_peer(state: &mut State, byte: u8) {
    state.from_peers.push(byte);
}

fn on_key(state: &mut State, key: u8) {
    state.keys.push(key);
}

#[derive(Default)]
pub struct Friends {
    #[cfg_attr(tokstyle, tokstyle::bounded("one per friend"))]
    pub statuses: HashMap<[u8; 32], u8>,
}

pub fn status(socket: &UdpSocket, friends: &mut Friends) -> std::io::Result<()> {
    let mut buf = [0; 33];
    socket.recv_from(&mut buf)?;
    let mut key = [0; 32];
    key.copy_from_slice(&buf[..32]);
    friends.statuses.insert(key, buf[32]);
    Ok(())
}
