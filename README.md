# rs-rustoks

Rust style checker for TokTok projects.

## Usage

```python
load("//rs-rustoks:defs.bzl", "rs_rustoks")

rs_rustoks(
    name = "rustoks",
    testonly = True,
    deps = [":my_lib"],
)
```

Checks follow calls into dependencies that rs-rustoks also runs on.

## Checks

### `tokstyle::impure`

Checks that functions marked `#[cfg_attr(tokstyle, tokstyle::pure)]` and
everything they call have no effects, e.g. on the file system, network or
clock. Effects passed in through `dyn` traits are fine.

### `tokstyle::unbounded_growth`

Checks that every collection that peers can grow has a limit, e.g. a check of
`self.peers.len()` before `self.peers.insert(...)`. A field that something else
bounds is marked with the reason, e.g.
`#[cfg_attr(tokstyle, tokstyle::bounded("one per friend"))]`. Tests are not
checked.

### `tokstyle::peer_panic`

Checks that peers can't make the program panic: no index out of bounds,
overflow, division by zero, `unwrap` or other panic on peer data. Peer data is
the data that toxcore reads from a Tox instance, that sockets receive, and that
channels carry from code that handles peers. A panic that can't happen says why
with `#[cfg_attr(tokstyle, expect(tokstyle::peer_panic, reason = "..."))]`, or
the same for `clippy::expect_used`. Tests are not checked.

### `tokstyle::raw_id`

Checks that toxcore ids, such as friend and group numbers, are not made up or
used as plain numbers, as toxcore reuses them. Id types are marked
`#[cfg_attr(tokstyle, tokstyle::id)]`, and their own crate may make and unwrap
them. Tests are not checked.

### `tokstyle::scattered_decode`

Checks that a crate decodes peer text in one place, so every name, message and
topic is decoded the same way. Peer text is the bytes that toxcore's functions
return. Tests are not checked.

### `tokstyle::shown_secret`

Checks that no part of a secret is formatted: not its fields, its bytes or
values made from them, also through calls. Secret types are marked
`#[cfg_attr(tokstyle, tokstyle::secret)]`. A secret itself may be formatted, as
its own `Debug` impl controls the output.
