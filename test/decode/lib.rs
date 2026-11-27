use toxcore::Friend;

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

pub fn name(friend: &Friend) -> String {
    text(&friend.name())
}

pub fn status(friend: &Friend) -> String {
    let bytes = friend.status_message();
    text(&bytes)
}

pub fn message() -> String {
    text(toxcore::message())
}

pub fn own(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

pub fn strict(friend: &Friend) -> Option<String> {
    String::from_utf8(friend.name()).ok()
}

fn other(bytes: &[u8]) -> &str {
    std::str::from_utf8(bytes).unwrap_or_default()
}

pub fn first_word(friend: &Friend) -> String {
    let name = friend.name();
    other(&name).split(' ').next().unwrap_or_default().to_owned()
}
