use std::fmt;
use std::ops::Deref;

#[cfg_attr(tokstyle, tokstyle::secret)]
pub struct Key(pub [u8; 4]);

impl fmt::Debug for Key {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Key(..)")
    }
}

impl fmt::Display for Key {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}", self.0)
    }
}

#[cfg_attr(tokstyle, tokstyle::secret)]
pub struct Bytes(Vec<u8>);

impl Deref for Bytes {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        &self.0
    }
}

#[derive(Debug)]
pub struct Profile {
    pub name: String,
    pub key: Key,
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn log(text: &str) {
    println!("{text}");
}

pub fn fine(profile: &Profile, data: &Bytes) {
    println!("{profile:?} {} {}", profile.name, data.len());
    let copy = hex(&[1, 2]);
    log(&copy);
}

pub fn read(profile: &Profile) {
    println!("{:?}", profile.key.0);
}

pub fn through_let(key: &Key) {
    let bytes = key.0;
    let text = hex(&bytes);
    println!("{text}");
}

pub fn through_helper(key: &Key) {
    log(&hex(&key.0));
}

pub fn through_closure(key: &Key) {
    key.0.iter().for_each(|b| println!("{b}"));
}

pub fn through_pattern(key: &Key) {
    let Key(bytes) = key;
    println!("{bytes:?}");
}

pub fn through_deref(data: &Bytes) {
    println!("{:?}", &data[..2]);
}

pub fn through_buffer(key: &Key) {
    let mut buf = Vec::new();
    buf.extend_from_slice(&key.0);
    println!("{buf:?}");
}
