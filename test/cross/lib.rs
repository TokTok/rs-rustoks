use std::net::UdpSocket;

use cross_dep::{Key, Number, Store, at, first, show, uptime};

#[cfg_attr(tokstyle, tokstyle::pure)]
pub fn update(x: u64) -> u64 {
    x + uptime()
}

#[derive(Default)]
pub struct State {
    pub store: Store,
    pub kept: Store,
}

pub fn serve(socket: &UdpSocket, state: &mut State) -> std::io::Result<()> {
    let mut buf = [0; 1];
    socket.recv_from(&mut buf)?;
    state.store.add(buf[0]);
    state.kept.add_limited(buf[0]);
    println!("{}", at(&buf, 0));
    Ok(())
}

pub fn reveal(key: &Key) {
    show(&key.0);
}

pub fn ids(numbers: &[u32]) -> Vec<Number> {
    let given = first();
    println!("{given}");
    let made = Number(1);
    let raw = given.0 + made.0;
    let Number(inner) = given;
    println!("{raw} {inner}");
    numbers.iter().copied().map(Number).collect()
}
