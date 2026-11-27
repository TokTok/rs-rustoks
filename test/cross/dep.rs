use std::time::Instant;

pub fn uptime() -> u64 {
    Instant::now().elapsed().as_secs()
}

#[derive(Default)]
pub struct Store {
    pub items: Vec<u8>,
}

impl Store {
    pub fn add(&mut self, item: u8) {
        self.items.push(item);
    }

    pub fn add_limited(&mut self, item: u8) {
        if self.items.len() < 10 {
            self.items.push(item);
        }
    }
}

#[cfg_attr(tokstyle, tokstyle::secret)]
pub struct Key(pub [u8; 4]);

pub fn show(bytes: &[u8]) {
    println!("{bytes:?}");
}

#[cfg_attr(tokstyle, tokstyle::id)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Number(pub u32);

impl std::fmt::Display for Number {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.0)
    }
}

pub fn first() -> Number {
    Number(0)
}

pub fn at(items: &[u8], i: usize) -> u8 {
    items[i]
}
