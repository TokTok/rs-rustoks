pub struct Friend;

impl Friend {
    pub fn name(&self) -> Vec<u8> {
        Vec::new()
    }

    pub fn status_message(&self) -> Vec<u8> {
        Vec::new()
    }
}

pub fn message() -> &'static [u8] {
    b""
}
