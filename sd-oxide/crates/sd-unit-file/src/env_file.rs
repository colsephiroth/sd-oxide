// SPDX-License-Identifier: LGPL-2.1-or-later
//! Shell-style `KEY=value` files such as `/etc/os-release` and
//! `/etc/machine-info`, ported from `parse_env_file_internal()` in systemd
//! v263's `src/basic/env-file.c`.
//!
//! [`parse`] is the state machine alone, on bytes: it returns every
//! assignment in file order and leaves it to the caller what to do with
//! them (upstream's callers differ there: `parse_env_file()` wants valid
//! UTF-8 and keeps the last value of the keys it asks for).
//!
//! The code sits in `verus!`, and Verus proves that nothing here panics:
//! every index is in bounds, no arithmetic overflows, every loop ends. It
//! has no specification beyond that; `tests/specifier_differential.rs`
//! compares its results with v263 through `$SYSTEMD_OS_RELEASE`.
//!
//! To check: `tools/verus.sh`.
// Verus proves the indexing in bounds.
#![allow(clippy::indexing_slicing)]

use vstd::prelude::*;

verus! {

/// One `KEY=value` of an environment file.
pub struct Assignment {
    pub key: Vec<u8>,
    /// `None` where upstream passes `NULL`: nothing follows the `=`.
    pub value: Option<Vec<u8>>,
}

enum State {
    PreKey,
    Key,
    PreValue,
    Value,
    ValueEscape,
    SingleQuoteValue,
    DoubleQuoteValue,
    DoubleQuoteValueEscape,
    Comment,
    CommentEscape,
}

/// `strchr(WHITESPACE, c)`
fn whitespace(c: u8) -> bool {
    c == b' ' || c == b'\t' || c == b'\n' || c == b'\r'
}

/// `strchr(NEWLINE, c)`
fn newline(c: u8) -> bool {
    c == b'\n' || c == b'\r'
}

/// `strchr(SHELL_NEED_ESCAPE, c)`
fn shell_need_escape(c: u8) -> bool {
    c == b'"' || c == b'\\' || c == b'`' || c == b'$'
}

/// The first `n` bytes of `v`, all of it when `n` is `None`.
fn cut(v: &[u8], n: Option<usize>) -> Vec<u8> {
    let end = match n {
        Some(n) => if n < v.len() {
            n
        } else {
            v.len()
        },
        None => v.len(),
    };
    let mut out = Vec::new();
    let mut i = 0;
    while i < end
        invariant
            end <= v.len(),
        decreases end - i,
    {
        out.push(v[i]);
        i += 1;
    }
    out
}

/// `parse_env_file_internal()`: the assignments of an environment file, in
/// the order they appear. Parsing stops at a NUL byte, where upstream's
/// string ends.
// port: src/basic/env-file.c parse_env_file_internal tested=specifier_differential
pub fn parse(contents: &[u8]) -> Vec<Assignment> {
    let mut out: Vec<Assignment> = Vec::new();
    let mut key: Vec<u8> = Vec::new();
    // `value` is NULL upstream until the first byte is stored.
    let mut value: Vec<u8> = Vec::new();
    let mut has_value = false;
    let mut last_value_whitespace: Option<usize> = None;
    let mut last_key_whitespace: Option<usize> = None;
    let mut state = State::PreKey;

    let mut i = 0;
    while i < contents.len() && contents[i] != 0
        invariant
            i <= contents.len(),
        decreases contents.len() - i,
    {
        let c = contents[i];
        i += 1;
        match state {
            State::PreKey => {
                if c == b'#' || c == b';' {
                    state = State::Comment;
                } else if !whitespace(c) {
                    state = State::Key;
                    last_key_whitespace = None;
                    key.push(c);
                }
            },
            State::Key => {
                if newline(c) {
                    state = State::PreKey;
                    key = Vec::new();
                } else if c == b'=' {
                    state = State::PreValue;
                    last_value_whitespace = None;
                } else {
                    if !whitespace(c) {
                        last_key_whitespace = None;
                    } else if last_key_whitespace.is_none() {
                        last_key_whitespace = Some(key.len());
                    }
                    key.push(c);
                }
            },
            State::PreValue => {
                if newline(c) {
                    state = State::PreKey;
                    // strip trailing whitespace from key
                    out.push(
                        Assignment {
                            key: cut(key.as_slice(), last_key_whitespace),
                            value: if has_value {
                                Some(cut(value.as_slice(), None))
                            } else {
                                None
                            },
                        },
                    );
                    key = Vec::new();
                    value = Vec::new();
                    has_value = false;
                } else if c == b'\'' {
                    state = State::SingleQuoteValue;
                } else if c == b'"' {
                    state = State::DoubleQuoteValue;
                } else if c == b'\\' {
                    state = State::ValueEscape;
                } else if !whitespace(c) {
                    state = State::Value;
                    value.push(c);
                    has_value = true;
                }
            },
            State::Value => {
                if newline(c) {
                    state = State::PreKey;
                    // Chomp off trailing whitespace from value, strip
                    // trailing whitespace from key
                    out.push(
                        Assignment {
                            key: cut(key.as_slice(), last_key_whitespace),
                            value: if has_value {
                                Some(cut(value.as_slice(), last_value_whitespace))
                            } else {
                                None
                            },
                        },
                    );
                    key = Vec::new();
                    value = Vec::new();
                    has_value = false;
                } else if c == b'\\' {
                    state = State::ValueEscape;
                    last_value_whitespace = None;
                } else {
                    if !whitespace(c) {
                        last_value_whitespace = None;
                    } else if last_value_whitespace.is_none() {
                        last_value_whitespace = Some(value.len());
                    }
                    value.push(c);
                    has_value = true;
                }
            },
            State::ValueEscape => {
                state = State::Value;
                if !newline(c) {
                    // Escaped newlines we eat up entirely
                    value.push(c);
                    has_value = true;
                }
            },
            State::SingleQuoteValue => {
                if c == b'\'' {
                    state = State::PreValue;
                } else {
                    value.push(c);
                    has_value = true;
                }
            },
            State::DoubleQuoteValue => {
                if c == b'"' {
                    state = State::PreValue;
                } else if c == b'\\' {
                    state = State::DoubleQuoteValueEscape;
                } else {
                    value.push(c);
                    has_value = true;
                }
            },
            State::DoubleQuoteValueEscape => {
                state = State::DoubleQuoteValue;
                if shell_need_escape(c) {
                    // If this is a char that needs escaping, just unescape it.
                    value.push(c);
                    has_value = true;
                } else if c != b'\n' {
                    // If other char than what needs escaping, keep the "\"
                    // in place, like the real shell does.
                    value.push(b'\\');
                    value.push(c);
                    has_value = true;
                }
                // Escaped newlines (aka "continuation lines") are eaten up entirely
            },
            State::Comment => {
                if c == b'\\' {
                    state = State::CommentEscape;
                } else if newline(c) {
                    state = State::PreKey;
                }
            },
            State::CommentEscape => {
                if newline(c) {
                    state = State::PreKey;
                } else {
                    state = State::Comment;
                }
            },
        }
    }

    let (pending, in_value) = match state {
        State::Value => (true, true),
        State::PreValue | State::ValueEscape | State::SingleQuoteValue | State::DoubleQuoteValue
        | State::DoubleQuoteValueEscape => (true, false),
        _ => (false, false),
    };
    if pending {
        out.push(
            Assignment {
                key: cut(key.as_slice(), last_key_whitespace),
                value: if has_value {
                    Some(cut(value.as_slice(), if in_value {
                        last_value_whitespace
                    } else {
                        None
                    }))
                } else {
                    None
                },
            },
        );
    }
    out
}

} // verus!

/// `parse_env_file()` for one key: the last value assigned to `key`.
/// `Ok(None)` when the key is absent or its last assignment has no value.
/// `Err(())` when any key or value in the file is not valid UTF-8, which
/// makes upstream give up on the whole file with `-EINVAL`.
// port: src/basic/env-file.c parse_env_file_push partial
// port: src/basic/env-file.c check_utf8ness_and_warn partial
#[allow(clippy::result_unit_err)]
pub fn last_value(contents: &[u8], key: &[u8]) -> Result<Option<Vec<u8>>, ()> {
    let mut found = None;
    for a in parse(contents) {
        if std::str::from_utf8(&a.key).is_err() || a.value.as_deref().is_some_and(|v| std::str::from_utf8(v).is_err())
        {
            return Err(());
        }
        if a.key == key {
            found = a.value;
        }
    }
    Ok(found)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn pairs(s: &str) -> Vec<(String, Option<String>)> {
        parse(s.as_bytes())
            .into_iter()
            .map(|a| {
                (
                    String::from_utf8_lossy(&a.key).into_owned(),
                    a.value.map(|v| String::from_utf8_lossy(&v).into_owned()),
                )
            })
            .collect()
    }

    fn pair(k: &str, v: &str) -> (String, Option<String>) {
        (k.to_owned(), Some(v.to_owned()))
    }

    #[test]
    fn quoting() {
        assert_eq!(pairs("A=b\n"), [pair("A", "b")]);
        assert_eq!(pairs("A = b c  \n"), [pair("A", "b c")]);
        assert_eq!(pairs("A=\"b c\" 'd' e"), [pair("A", "b cde")]);
        assert_eq!(pairs("A=\"x\\$y\\n\""), [pair("A", "x$y\\n")]);
        assert_eq!(pairs("A=b \"c\""), [pair("A", "b \"c\"")]);
        assert_eq!(pairs("A=b\\\nc\n"), [pair("A", "bc")]);
        assert_eq!(pairs("# c\n; d\nA=1\nB\nC=2"), [pair("A", "1"), pair("C", "2")]);
        assert_eq!(pairs("A=\nB=''\n"), [("A".to_owned(), None), ("B".to_owned(), None)]);
    }

    #[test]
    fn last_assignment_wins() {
        assert_eq!(last_value(b"ID=a\nID=b\n", b"ID"), Ok(Some(b"b".to_vec())));
        assert_eq!(last_value(b"ID=a\nID=\n", b"ID"), Ok(None));
        assert_eq!(last_value(b"ID=a\nX=\xff\n", b"ID"), Err(()));
    }
}
