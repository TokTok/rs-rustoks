use std::collections::HashMap;
use std::net::UdpSocket;

const PARTS: u32 = 4;

pub fn serve(
    socket: &UdpSocket,
    names: &mut Vec<String>,
    seen: &HashMap<u8, u32>,
) -> std::io::Result<()> {
    // Before any peer data.
    let warmup = names[0].len();
    let mut buf = [0; 8];
    let (n, _) = socket.recv_from(&mut buf)?;
    proven(&buf, names, n);
    let first = buf[usize::from(buf[0])];
    let part = &buf[1..n];
    let count = seen[&first];
    let total = count + u32::from(buf[3]);
    let share = total / u32::from(buf[1]);
    names.remove(usize::from(buf[2]));
    println!("{part:?} {share} {warmup}");
    safe(&buf, names);
    Ok(())
}

/// The analysis sees that these can't panic.
fn proven(buf: &[u8; 8], names: &[String], limit: usize) {
    let sum = buf.len() + 1 + names.len();
    let quarter = sum / PARTS as usize;
    let head = &buf[..4];
    let whole = &buf[..];
    let pairs = buf.chunks(2).count().max(limit);
    #[expect(clippy::expect_used, reason = "names start with one")]
    let first = names.first().expect("a first name");
    println!("{quarter} {head:?} {whole:?} {pairs} {first}");
}

/// None of these can panic.
fn safe(buf: &[u8], names: &[String]) {
    let first = buf.first().copied().unwrap_or(0);
    let total = u32::from(first).saturating_add(1);
    let name = names.get(usize::from(first));
    println!("{total} {name:?}");
}

/// Peers don't reach this.
pub fn local(names: &[String]) -> &String {
    &names[0]
}
