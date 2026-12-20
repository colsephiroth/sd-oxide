// SPDX-License-Identifier: LGPL-2.1-or-later
//! Splitting values into words, ported from systemd v263's
//! `src/basic/extract-word.c`, with `cunescape_one()` from
//! `src/basic/escape.c` and `utf8_encode_unichar()` and
//! `unichar_is_valid()` from `src/basic/utf8.c`.
//!
//! Values are byte strings: a word can hold any byte that an escape such as
//! `\xff` produces. As in C, a NUL byte ends the input.

use std::fmt;
use std::ops::BitOr;

/// `ExtractFlags`. Combine with `|`. `KEEP_QUOTE` and `UNQUOTE` exclude each
/// other; upstream asserts that, here the call fails.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct ExtractFlags(u16);

impl ExtractFlags {
    pub const NONE: ExtractFlags = ExtractFlags(0);
    /// Allow unbalanced quotes and eat up a trailing backslash.
    pub const RELAX: ExtractFlags = ExtractFlags(1 << 0);
    /// Unescape known C escape sequences.
    pub const CUNESCAPE: ExtractFlags = ExtractFlags(1 << 1);
    /// Allow and keep unknown escape sequences and a trailing backslash.
    pub const UNESCAPE_RELAX: ExtractFlags = ExtractFlags(1 << 2);
    /// Unescape escaped separators and backslashes.
    pub const UNESCAPE_SEPARATORS: ExtractFlags = ExtractFlags(1 << 3);
    /// Don't split inside `""` and `''`, and keep the quotes.
    pub const KEEP_QUOTE: ExtractFlags = ExtractFlags(1 << 4);
    /// Don't split inside `""` and `''`, and remove the quotes.
    pub const UNQUOTE: ExtractFlags = ExtractFlags(1 << 5);
    /// Each separator ends a word, so adjacent ones give empty words.
    pub const DONT_COALESCE_SEPARATORS: ExtractFlags = ExtractFlags(1 << 6);
    /// A backslash is an ordinary character.
    pub const RETAIN_ESCAPE: ExtractFlags = ExtractFlags(1 << 7);
    /// Leave the cursor on the separator after a word.
    pub const RETAIN_SEPARATORS: ExtractFlags = ExtractFlags(1 << 8);

    pub fn contains(self, other: ExtractFlags) -> bool {
        self.0 & other.0 == other.0
    }

    fn any(self, other: ExtractFlags) -> bool {
        self.0 & other.0 != 0
    }

    /// The raw bits, as upstream numbers them.
    pub fn bits(self) -> u16 {
        self.0
    }

    /// Flags from upstream's bit values; unknown bits are dropped.
    pub fn from_bits_truncate(bits: u16) -> ExtractFlags {
        ExtractFlags(bits & 0x1ff)
    }
}

impl BitOr for ExtractFlags {
    type Output = ExtractFlags;
    fn bitor(self, rhs: ExtractFlags) -> ExtractFlags {
        ExtractFlags(self.0 | rhs.0)
    }
}

/// `WHITESPACE`: the default separators.
pub const WHITESPACE: &[u8] = b" \t\n\r";

/// Why a word could not be extracted. Upstream returns `-EINVAL` for all.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExtractError {
    /// A backslash at the end of the input.
    TrailingBackslash,
    /// An escape sequence that is not allowed with the given flags.
    BadEscape,
    /// A quote that is not closed.
    UnbalancedQuote,
    /// Both `KEEP_QUOTE` and `UNQUOTE`.
    BadFlags,
}

impl fmt::Display for ExtractError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            ExtractError::TrailingBackslash => "trailing backslash",
            ExtractError::BadEscape => "invalid escape sequence",
            ExtractError::UnbalancedQuote => "unbalanced quoting",
            ExtractError::BadFlags => "KEEP_QUOTE and UNQUOTE cannot be combined",
        })
    }
}

impl std::error::Error for ExtractError {}

fn unhexchar(c: u8) -> Option<u32> {
    char::from(c).to_digit(16)
}

fn unoctchar(c: u8) -> Option<u32> {
    char::from(c).to_digit(8)
}

/// `unichar_is_valid()`.
fn unichar_is_valid(ch: u32) -> bool {
    ch < 0x11_0000 && (ch & 0xffff_f800) != 0xd800 && !(0xfdd0..=0xfdef).contains(&ch) && (ch & 0xfffe) != 0xfffe
}

/// What `cunescape_one()` decoded.
struct Unescaped {
    /// The code point, or the byte when `eight_bit` is set.
    value: u32,
    /// Copy `value` as one byte instead of encoding it as UTF-8.
    eight_bit: bool,
    /// Bytes consumed after the backslash.
    len: usize,
}

/// `cunescape_one()` with `accept_nul` false: the escape after a backslash
/// at the start of `p`.
fn cunescape_one(p: &[u8]) -> Option<Unescaped> {
    let at = |i: usize| p.get(i).copied().unwrap_or(0);
    let simple = |value: u8| Some(Unescaped { value: u32::from(value), eight_bit: false, len: 1 });
    let hex = |from: usize, n: usize| -> Option<u32> {
        (from..from + n).try_fold(0u32, |acc, i| Some(acc << 4 | unhexchar(at(i))?))
    };
    match at(0) {
        b'a' => simple(0x07),
        b'b' => simple(0x08),
        b'f' => simple(0x0c),
        b'n' => simple(b'\n'),
        b'r' => simple(b'\r'),
        b't' => simple(b'\t'),
        b'v' => simple(0x0b),
        b'\\' => simple(b'\\'),
        b'"' => simple(b'"'),
        b'\'' => simple(b'\''),
        // An extension of the XDG syntax files.
        b's' => simple(b' '),
        b'x' => {
            let v = hex(1, 2)?;
            (v != 0).then_some(Unescaped { value: v, eight_bit: true, len: 3 })
        }
        b'u' => {
            // Noncharacters such as U+FFFE are allowed here, unlike \U.
            let v = hex(1, 4)?;
            (v != 0 && !(0xd800..=0xdfff).contains(&v)).then_some(Unescaped { value: v, eight_bit: false, len: 5 })
        }
        b'U' => {
            let v = hex(1, 8)?;
            (v != 0 && unichar_is_valid(v)).then_some(Unescaped { value: v, eight_bit: false, len: 9 })
        }
        b'0'..=b'7' => {
            let v = (0..3).try_fold(0u32, |acc, i| Some(acc << 3 | unoctchar(at(i))?))?;
            (v != 0 && v <= 255).then_some(Unescaped { value: v, eight_bit: true, len: 3 })
        }
        _ => None,
    }
}

/// `utf8_encode_unichar()`.
fn push_utf8(out: &mut Vec<u8>, g: u32) {
    // The casts keep the low bits, as upstream's char assignments do.
    if g < 1 << 7 {
        out.push((g & 0x7f) as u8);
    } else if g < 1 << 11 {
        out.extend_from_slice(&[0xc0 | ((g >> 6) & 0x1f) as u8, 0x80 | (g & 0x3f) as u8]);
    } else if g < 1 << 16 {
        out.extend_from_slice(&[
            0xe0 | ((g >> 12) & 0x0f) as u8,
            0x80 | ((g >> 6) & 0x3f) as u8,
            0x80 | (g & 0x3f) as u8,
        ]);
    } else if g < 1 << 21 {
        out.extend_from_slice(&[
            0xf0 | ((g >> 18) & 0x07) as u8,
            0x80 | ((g >> 12) & 0x3f) as u8,
            0x80 | ((g >> 6) & 0x3f) as u8,
            0x80 | (g & 0x3f) as u8,
        ]);
    }
}

/// `extract_first_word()`. `p` is the cursor: the rest of the input, or
/// `None` once the input is used up (upstream's `*p = NULL`). Returns the
/// word, or `None` when there is no further word. On error the cursor is
/// left at the character that failed, as upstream does.
///
/// `separators` defaults to `WHITESPACE`.
pub fn extract_first_word(
    p: &mut Option<&[u8]>,
    separators: Option<&[u8]>,
    flags: ExtractFlags,
) -> Result<Option<Vec<u8>>, ExtractError> {
    use ExtractFlags as F;

    if flags.contains(F::KEEP_QUOTE | F::UNQUOTE) {
        return Err(ExtractError::BadFlags);
    }
    let Some(input) = *p else {
        return Ok(None);
    };
    let seps = separators.unwrap_or(WHITESPACE);
    // strchr(separators, c) for c != NUL.
    let is_sep = |c: u8| c != 0 && seps.contains(&c);
    let at = |i: usize| input.get(i).copied().unwrap_or(0);
    let rest = |i: usize| Some(input.get(i..).unwrap_or_default());

    enum End {
        /// `finish_force_terminate`: the cursor becomes NULL.
        Terminate,
        /// `finish`: the cursor stays at `i`.
        Finish,
        /// `finish_force_next`: return the word even if empty, cursor at `i`.
        Next,
    }

    let mut i = 0;
    let mut s: Option<Vec<u8>> = None;
    if flags.contains(F::DONT_COALESCE_SEPARATORS) {
        s = Some(Vec::new());
    }

    // Skip leading separators.
    let end = 'outer: {
        loop {
            let c = at(i);
            if c == 0 {
                break 'outer End::Terminate;
            } else if is_sep(c) {
                if flags.contains(F::DONT_COALESCE_SEPARATORS) {
                    if !flags.contains(F::RETAIN_SEPARATORS) {
                        i += 1;
                    }
                    break 'outer End::Next;
                }
            } else {
                // A non-separator: there will be a word, even if empty.
                if s.is_none() {
                    s = Some(Vec::new());
                }
                break;
            }
            i += 1;
        }

        let word = s.get_or_insert_with(Vec::new);
        let mut quote: u8 = 0;
        let mut backslash = false;
        loop {
            let c = at(i);
            if backslash {
                if c == 0 {
                    if flags.contains(F::UNESCAPE_RELAX) && (quote == 0 || flags.contains(F::RELAX)) {
                        // Keep an unquoted trailing backslash verbatim.
                        word.push(b'\\');
                        break 'outer End::Terminate;
                    }
                    if flags.contains(F::RELAX) {
                        break 'outer End::Terminate;
                    }
                    *p = rest(i);
                    return Err(ExtractError::TrailingBackslash);
                }

                if flags.any(F::CUNESCAPE | F::UNESCAPE_SEPARATORS | F::UNESCAPE_RELAX) {
                    let decoded = if flags.contains(F::CUNESCAPE) {
                        cunescape_one(input.get(i..).unwrap_or_default())
                    } else {
                        None
                    };
                    if let Some(u) = decoded {
                        i += u.len - 1;
                        if u.eight_bit {
                            word.push((u.value & 0xff) as u8);
                        } else {
                            push_utf8(word, u.value);
                        }
                    } else if flags.contains(F::UNESCAPE_SEPARATORS) && (is_sep(c) || c == b'\\') {
                        word.push(c);
                    } else if flags.contains(F::UNESCAPE_RELAX) {
                        word.extend_from_slice(&[b'\\', c]);
                    } else {
                        *p = rest(i);
                        return Err(ExtractError::BadEscape);
                    }
                } else {
                    word.push(c);
                }
                backslash = false;
            } else if quote != 0 {
                // Inside single or double quotes.
                loop {
                    let c = at(i);
                    if c == 0 {
                        if flags.contains(F::RELAX) {
                            break 'outer End::Terminate;
                        }
                        *p = rest(i);
                        return Err(ExtractError::UnbalancedQuote);
                    } else if c == quote {
                        quote = 0;
                        if flags.contains(F::UNQUOTE) {
                            break;
                        }
                    } else if c == b'\\' && !flags.contains(F::RETAIN_ESCAPE) {
                        backslash = true;
                        break;
                    }
                    word.push(c);
                    if quote == 0 {
                        break;
                    }
                    i += 1;
                }
            } else {
                loop {
                    let c = at(i);
                    if c == 0 {
                        break 'outer End::Terminate;
                    } else if (c == b'\'' || c == b'"') && flags.any(F::KEEP_QUOTE | F::UNQUOTE) {
                        quote = c;
                        if flags.contains(F::UNQUOTE) {
                            break;
                        }
                    } else if c == b'\\' && !flags.contains(F::RETAIN_ESCAPE) {
                        backslash = true;
                        break;
                    } else if is_sep(c) {
                        if flags.contains(F::DONT_COALESCE_SEPARATORS) {
                            if !flags.contains(F::RETAIN_SEPARATORS) {
                                i += 1;
                            }
                            break 'outer End::Next;
                        }
                        if !flags.contains(F::RETAIN_SEPARATORS) {
                            // Skip coalesced separators.
                            loop {
                                let c = at(i);
                                if c == 0 {
                                    break 'outer End::Terminate;
                                }
                                if !is_sep(c) {
                                    break;
                                }
                                i += 1;
                            }
                        }
                        break 'outer End::Finish;
                    }
                    word.push(c);
                    if quote != 0 {
                        break;
                    }
                    i += 1;
                }
            }
            i += 1;
        }
    };

    match end {
        End::Terminate => {
            *p = None;
            Ok(s)
        }
        End::Finish => {
            *p = if s.is_some() { rest(i) } else { None };
            Ok(s)
        }
        End::Next => {
            *p = rest(i);
            Ok(Some(s.unwrap_or_default()))
        }
    }
}

/// A warning from `extract_first_word_and_warn()`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExtractWarning {
    /// "Ignoring unknown escape sequences": the word was extracted again
    /// with `UNESCAPE_RELAX`, keeping the bad escapes verbatim.
    UnknownEscapes,
}

/// `extract_first_word_and_warn()`: on an invalid escape, retry with
/// `UNESCAPE_RELAX` and report a warning instead of failing. Upstream logs
/// the warning or error; here it is returned.
#[allow(clippy::type_complexity)]
pub fn extract_first_word_and_warn(
    p: &mut Option<&[u8]>,
    separators: Option<&[u8]>,
    flags: ExtractFlags,
) -> Result<(Option<Vec<u8>>, Option<ExtractWarning>), ExtractError> {
    let save = *p;
    match extract_first_word(p, separators, flags) {
        Ok(w) => Ok((w, None)),
        Err(ExtractError::BadFlags) => Err(ExtractError::BadFlags),
        Err(e) if flags.contains(ExtractFlags::UNESCAPE_RELAX) => Err(e),
        Err(_) => {
            *p = save;
            match extract_first_word(p, separators, flags | ExtractFlags::UNESCAPE_RELAX) {
                Ok(w) => Ok((w, Some(ExtractWarning::UnknownEscapes))),
                // Still failing: unbalanced quoting, whatever the first error was.
                Err(_) => Err(ExtractError::UnbalancedQuote),
            }
        }
    }
}

/// `extract_many_words()`: up to `n` words. Returns the words found,
/// fewer than `n` when the input runs out. On error nothing is returned and
/// the cursor stays where the failing call left it.
pub fn extract_many_words(
    p: &mut Option<&[u8]>,
    separators: Option<&[u8]>,
    flags: ExtractFlags,
    n: usize,
) -> Result<Vec<Vec<u8>>, ExtractError> {
    let mut words = Vec::with_capacity(n);
    while words.len() < n {
        match extract_first_word(p, separators, flags)? {
            Some(w) => words.push(w),
            None => break,
        }
    }
    Ok(words)
}

/// All words of `input`, as repeated `extract_first_word()` calls give
/// them. Stops at the first error. With `RETAIN_SEPARATORS` and
/// `DONT_COALESCE_SEPARATORS` together the cursor never moves past a
/// separator, so splitting stops there instead of looping.
pub fn split_words(input: &[u8], separators: Option<&[u8]>, flags: ExtractFlags) -> Result<Vec<Vec<u8>>, ExtractError> {
    let mut p = Some(input);
    let mut words = Vec::new();
    loop {
        let before = p.map(|r| r.len());
        match extract_first_word(&mut p, separators, flags)? {
            Some(w) => words.push(w),
            None => break,
        }
        if p.map(|r| r.len()) == before {
            break;
        }
    }
    Ok(words)
}

#[cfg(test)]
#[allow(clippy::unwrap_used)]
mod tests {
    use super::*;
    use ExtractFlags as F;

    /// One call, as upstream's test_extract_first_word() checks it: the
    /// return value, the word, and the rest of the input (`None` for NULL).
    fn one(input: &str, sep: Option<&str>, flags: ExtractFlags) -> (Result<Option<String>, ()>, Option<String>) {
        let mut p = Some(input.as_bytes());
        let r = extract_first_word(&mut p, sep.map(str::as_bytes), flags)
            .map(|w| w.map(|w| String::from_utf8_lossy(&w).into_owned()))
            .map_err(|_| ());
        (r, p.map(|r| String::from_utf8_lossy(r).into_owned()))
    }

    fn ok(w: &str) -> Result<Option<String>, ()> {
        Ok(Some(w.to_owned()))
    }

    fn rest(r: &str) -> Option<String> {
        Some(r.to_owned())
    }

    #[test]
    fn retain_separators() {
        assert_eq!(one("foo bar", None, F::RETAIN_SEPARATORS), (ok("foo"), rest(" bar")));
        assert_eq!(one("a::b", Some(":"), F::DONT_COALESCE_SEPARATORS | F::RETAIN_SEPARATORS), (ok("a"), rest("::b")));
    }

    #[test]
    fn eight_bit_and_utf8() {
        let mut p = Some(&b"\\xff\\303\\U0001F600"[..]);
        let w = extract_first_word(&mut p, None, F::CUNESCAPE).unwrap().unwrap();
        assert_eq!(w, b"\xff\xc3\xf0\x9f\x98\x80");
        // \U refuses noncharacters, \u allows them.
        assert!(split_words(b"\\U0000FFFE", None, F::CUNESCAPE).is_err());
        assert_eq!(split_words(b"\\uFFFE", None, F::CUNESCAPE).unwrap(), vec![b"\xef\xbf\xbe".to_vec()]);
        assert!(split_words(b"\\uD800", None, F::CUNESCAPE).is_err());
        assert!(split_words(b"\\400", None, F::CUNESCAPE).is_err());
    }

    #[test]
    fn and_warn() {
        let mut p = Some(&b"a\\qb c"[..]);
        let r = extract_first_word_and_warn(&mut p, None, F::CUNESCAPE);
        assert_eq!(r, Ok((Some(b"a\\qb".to_vec()), Some(ExtractWarning::UnknownEscapes))));
        assert_eq!(p, Some(&b"c"[..]));
        let mut p = Some(&b"'a"[..]);
        assert_eq!(extract_first_word_and_warn(&mut p, None, F::UNQUOTE), Err(ExtractError::UnbalancedQuote));
    }

    // The extract_many_words test from src/test/test-extract-word.c at v263.
    #[test]
    fn many_words_upstream() {
        let ws_colon: &[u8] = b": \t\n\r";
        let strs = |v: Vec<Vec<u8>>| v.into_iter().map(|w| String::from_utf8(w).unwrap()).collect::<Vec<_>>();
        let empty = |p: Option<&[u8]>| p.is_none_or(<[u8]>::is_empty);

        let mut p = Some(&b"foobar waldi piep"[..]);
        assert_eq!(strs(extract_many_words(&mut p, None, F::NONE, 3).unwrap()), ["foobar", "waldi", "piep"]);
        assert!(empty(p));

        let mut p = Some(&b"foobar:waldi:piep ba1:ba2"[..]);
        assert_eq!(strs(extract_many_words(&mut p, Some(ws_colon), F::NONE, 3).unwrap()), ["foobar", "waldi", "piep"]);
        assert!(!empty(p));
        assert_eq!(strs(extract_many_words(&mut p, Some(ws_colon), F::NONE, 3).unwrap()), ["ba1", "ba2"]);
        assert!(empty(p));

        let mut p = Some(&b"'foobar' wa\"ld\"i   "[..]);
        assert_eq!(strs(extract_many_words(&mut p, None, F::NONE, 3).unwrap()), ["'foobar'", "wa\"ld\"i"]);
        assert!(empty(p));

        let mut p = Some(&b"'foobar' wa\"ld\"i   "[..]);
        assert_eq!(strs(extract_many_words(&mut p, None, F::UNQUOTE, 3).unwrap()), ["foobar", "waldi"]);
        assert!(empty(p));

        for input in [&b""[..], b"  "] {
            let mut p = Some(input);
            assert!(extract_many_words(&mut p, None, F::NONE, 3).unwrap().is_empty());
            assert!(empty(p));
        }

        let mut p = Some(&b"foobar"[..]);
        assert!(extract_many_words(&mut p, None, F::NONE, 0).unwrap().is_empty());
        assert_eq!(p, Some(&b"foobar"[..]));

        let mut p = Some(&b"foobar waldi"[..]);
        assert_eq!(strs(extract_many_words(&mut p, None, F::NONE, 1).unwrap()), ["foobar"]);
        assert_eq!(p, Some(&b"waldi"[..]));

        let mut p = Some(&b"     foobar    "[..]);
        assert_eq!(strs(extract_many_words(&mut p, None, F::NONE, 1).unwrap()), ["foobar"]);
        assert!(empty(p));

        let input = "gęślą:👊🔪💐 가너도루";
        let mut p = Some(input.as_bytes());
        assert_eq!(strs(extract_many_words(&mut p, Some(ws_colon), F::NONE, 3).unwrap()), ["gęślą", "👊🔪💐", "가너도루"]);
        assert!(empty(p));
    }

    #[test]
    fn split_terminates() {
        let f = F::DONT_COALESCE_SEPARATORS | F::RETAIN_SEPARATORS;
        assert_eq!(split_words(b"a:b", Some(b":"), f).unwrap(), vec![b"a".to_vec(), Vec::new()]);
        assert_eq!(split_words(b"a::b", Some(b":"), F::DONT_COALESCE_SEPARATORS).unwrap().len(), 3);
    }

    #[test]
    fn nul_ends_input() {
        assert_eq!(split_words(b"a b\0c d", None, F::NONE).unwrap(), vec![b"a".to_vec(), b"b".to_vec()]);
    }
}
