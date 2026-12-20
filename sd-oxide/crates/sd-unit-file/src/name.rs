// SPDX-License-Identifier: LGPL-2.1-or-later
//! Unit name escaping, ported from systemd v263's `src/basic/unit-name.c`.
//!
//! Inputs are byte strings because `systemd-escape` accepts any bytes. An
//! escaped name is always ASCII, so escaping returns a `String`.

use crate::path;
use std::fmt;

/// Why a name could not be escaped or unescaped. Upstream returns `-EINVAL`
/// for all of these.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NameError {
    /// A backslash is not followed by `x` and two hex digits, or the escape
    /// is `\x00`.
    BadEscape,
    /// The path is not normalized: it has a `..` component, an over-long
    /// component, or is a relative `.`.
    PathNotNormalized,
    /// Input to path unescaping is empty.
    Empty,
    /// The unescaped path would start or end with a slash.
    SlashAtEdge,
}

impl fmt::Display for NameError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            NameError::BadEscape => "invalid \\x escape sequence",
            NameError::PathNotNormalized => "path is not normalized",
            NameError::Empty => "empty string",
            NameError::SlashAtEdge => "unescaped path starts or ends with a slash",
        })
    }
}

impl std::error::Error for NameError {}

/// `VALID_CHARS` minus `-` and `\`, which `do_escape()` always escapes.
fn passes_through(c: u8) -> bool {
    c.is_ascii_alphanumeric() || matches!(c, b':' | b'_' | b'.')
}

fn push_escaped(c: u8, out: &mut String) {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    out.push_str("\\x");
    for nibble in [c >> 4, c & 15] {
        if let Some(&h) = HEX.get(usize::from(nibble)) {
            out.push(char::from(h));
        }
    }
}

/// `unit_name_escape()`: `/` becomes `-`, a leading `.` and everything
/// outside `[A-Za-z0-9:_.]` becomes `\xNN`.
pub fn escape(input: &[u8]) -> String {
    let mut out = String::with_capacity(input.len());
    for (i, &c) in input.iter().enumerate() {
        if c == b'/' {
            out.push('-');
        } else if passes_through(c) && !(i == 0 && c == b'.') {
            out.push(char::from(c));
        } else {
            push_escaped(c, &mut out);
        }
    }
    out
}

fn unhexchar(c: Option<&u8>) -> Option<u8> {
    match *c? {
        c @ b'0'..=b'9' => Some(c - b'0'),
        c @ b'a'..=b'f' => Some(c - b'a' + 10),
        c @ b'A'..=b'F' => Some(c - b'A' + 10),
        _ => None,
    }
}

/// `unit_name_unescape()`: `-` becomes `/`, `\xNN` becomes that byte.
pub fn unescape(input: &[u8]) -> Result<Vec<u8>, NameError> {
    let mut out = Vec::with_capacity(input.len());
    let mut i = 0;
    while let Some(&c) = input.get(i) {
        match c {
            b'-' => out.push(b'/'),
            b'\\' => {
                if input.get(i + 1) != Some(&b'x') {
                    return Err(NameError::BadEscape);
                }
                let a = unhexchar(input.get(i + 2)).ok_or(NameError::BadEscape)?;
                let b = unhexchar(input.get(i + 3)).ok_or(NameError::BadEscape)?;
                let byte = (a << 4) | b;
                if byte == 0 {
                    return Err(NameError::BadEscape);
                }
                out.push(byte);
                i += 3;
            }
            _ => out.push(c),
        }
        i += 1;
    }
    Ok(out)
}

/// `unit_name_path_escape()`: simplify the path, then escape it without its
/// leading and trailing slashes. The root directory and the empty string
/// both become `-`.
pub fn path_escape(input: &[u8]) -> Result<String, NameError> {
    let p = path::simplify(input);
    if p.is_empty() || p == b"/" {
        return Ok("-".to_owned());
    }
    if !path::is_normalized(&p) {
        return Err(NameError::PathNotNormalized);
    }

    let mut s: &[u8] = &p;
    while let Some(rest) = s.strip_suffix(b"/") {
        s = rest;
    }
    while let Some(rest) = s.strip_prefix(b"/") {
        s = rest;
    }
    Ok(escape(s))
}

/// `unit_name_path_unescape()`. The result always starts with `/`.
pub fn path_unescape(input: &[u8]) -> Result<Vec<u8>, NameError> {
    if input.is_empty() {
        return Err(NameError::Empty);
    }
    if input == b"-" {
        return Ok(b"/".to_vec());
    }

    let w = unescape(input)?;
    if w.starts_with(b"/") || w.ends_with(b"/") {
        return Err(NameError::SlashAtEdge);
    }

    let mut s = Vec::with_capacity(w.len() + 1);
    s.push(b'/');
    s.extend_from_slice(&w);
    if !path::is_normalized(&s) {
        return Err(NameError::PathNotNormalized);
    }
    Ok(s)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn escape_examples() {
        assert_eq!(escape(b"Hallo Welt"), "Hallo\\x20Welt");
        assert_eq!(escape(b"/dev/sda-1"), "-dev-sda\\x2d1");
        assert_eq!(escape(b".hidden.x"), "\\x2ehidden.x");
        assert_eq!(escape(b"\xc3\xa4@"), "\\xc3\\xa4\\x40");
        assert_eq!(escape(b""), "");
    }

    #[test]
    fn unescape_examples() {
        assert_eq!(unescape(b"a-b\\x2dc\\X").err(), Some(NameError::BadEscape));
        assert_eq!(unescape(b"a-b\\x2Dc"), Ok(b"a/b-c".to_vec()));
        assert_eq!(unescape(b"\\x00").err(), Some(NameError::BadEscape));
        assert_eq!(unescape(b"\\x4").err(), Some(NameError::BadEscape));
    }

    #[test]
    fn path_examples() {
        assert_eq!(path_escape(b"/"), Ok("-".into()));
        assert_eq!(path_escape(b""), Ok("-".into()));
        assert_eq!(path_escape(b"//foo/./bar/"), Ok("foo-bar".into()));
        assert_eq!(path_escape(b"/.dot/x"), Ok("\\x2edot-x".into()));
        assert_eq!(path_escape(b"/a/../b").err(), Some(NameError::PathNotNormalized));
        assert_eq!(path_unescape(b"foo-bar"), Ok(b"/foo/bar".to_vec()));
        assert_eq!(path_unescape(b"-"), Ok(b"/".to_vec()));
        assert_eq!(path_unescape(b"-foo").err(), Some(NameError::SlashAtEdge));
        assert_eq!(path_unescape(b"").err(), Some(NameError::Empty));
    }
}
