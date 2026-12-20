// SPDX-License-Identifier: LGPL-2.1-or-later
//! Unit file lexer.
//!
//! A port of `config_parse()` and `parse_line()` from systemd v263's
//! `src/shared/conf-parser.c`, plus `read_line_full()` from
//! `src/basic/fileio.c`, `utf8_is_valid()` from `src/basic/utf8.c` and
//! `string_is_safe()` from `src/basic/string-util.c`. Where these disagree
//! with the documentation, this follows the code. Comments name the
//! upstream behavior being reproduced.
//!
//! The lexer works on bytes and sits in `verus!`, checked by [Verus]. A
//! plain build erases the specifications and proofs. Verus proves, for all
//! inputs:
//!
//! - nothing in the `verus!` block panics: every index is in bounds, no
//!   arithmetic overflows, every loop ends. This covers the whole of
//!   [`lex_bytes`], which is `config_parse()`;
//! - [`read_line`] returns the bytes up to the first `\n`, `\r` or NUL
//!   (`content_end()`) and skips exactly one end-of-line marker
//!   (`eol_end()`: `\n`, `\r`, or both in either order, then at most one
//!   NUL), refuses a line of `limit` bytes or more, and always moves
//!   forward;
//! - [`strip`] returns exactly `strip_spec()`, which takes off whitespace
//!   and nothing else, and leaves none at either end (`lemma_strip`);
//!   stripping twice is stripping once (`lemma_strip_idempotent`);
//! - [`is_comment`] returns exactly `is_comment_spec()`;
//! - [`ends_escaped`] returns exactly `escaped_spec()`, and a line
//!   continues exactly when it ends in an odd number of backslashes
//!   (`lemma_escaped`);
//! - [`utf8_valid`] returns exactly `utf8_valid_spec()`: well-formed UTF-8
//!   as the Unicode standard's table of byte ranges defines it, without NUL
//!   and without the noncharacters upstream refuses. The code decodes each
//!   character and checks its value the way upstream does; the proof
//!   shows the two descriptions to be the same;
//! - [`string_is_safe`] returns exactly `safe_spec()`;
//! - [`scan`] returns exactly `scan_spec()`: whether a stripped line is a
//!   section header, an assignment split at its first `=` with key and
//!   value stripped, or one of the errors.
//!
//! Not proved, only free of panics: what [`lex_bytes`] makes of these
//! parts. That is the loop of `config_parse()` (line numbers, dropping
//! comment lines, the BOM, joining continued lines, the length limit of a
//! continued line) and the section bookkeeping of `parse_line()` (accepted,
//! unknown and silently ignored sections, assignments outside a section).
//! Not verified at all: the functions after the `verus!` block, which turn
//! the bytes [`lex_bytes`] returns into the `String`s of [`lex`].
//!
//! To check: `tools/verus.sh`.
//!
//! [Verus]: https://github.com/verus-lang/verus
// Verus proves the indexing in bounds and has no specification for
// `RangeInclusive::contains`.
#![allow(clippy::indexing_slicing, clippy::manual_range_contains)]

use crate::resolve::{append, bytes_eq, find_first, to_vec};
use crate::words::unichar_is_valid;
use std::fmt;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// `LONG_LINE_MAX` in `src/basic/fileio.h`.
pub const LONG_LINE_MAX: usize = 1024 * 1024;

// ---------------------------------------------------------------------------
// Specification: lines. `read_line_full()` in `src/basic/fileio.c`.
// ---------------------------------------------------------------------------

/// A byte that ends a line: `\n`, `\r` or NUL.
pub open spec fn eol_spec(c: u8) -> bool {
    c == b'\n' || c == b'\r' || c == 0
}

/// Where the line that starts at `i` ends: at the first end-of-line byte,
/// or at the end of the input.
pub open spec fn content_end(s: Seq<u8>, i: int) -> int
    decreases s.len() - i,
{
    if i >= s.len() || eol_spec(s[i]) {
        i
    } else {
        content_end(s, i + 1)
    }
}

/// Where the end-of-line marker that starts at `i` ends. A marker is `\n`,
/// `\r` or both in either order, each at most once, and then at most one
/// NUL; or a NUL alone. `nl` and `cr` say which of the two were seen.
pub open spec fn eol_end(s: Seq<u8>, i: int, nl: bool, cr: bool) -> int
    decreases s.len() - i,
{
    if i >= s.len() {
        i
    } else if s[i] == 0 {
        i + 1
    } else if s[i] == b'\n' && !nl {
        eol_end(s, i + 1, true, cr)
    } else if s[i] == b'\r' && !cr {
        eol_end(s, i + 1, nl, true)
    } else {
        i
    }
}

proof fn lemma_content_end(s: Seq<u8>, i: int)
    requires
        0 <= i <= s.len(),
    ensures
        i <= content_end(s, i) <= s.len(),
        forall|k: int| i <= k < content_end(s, i) ==> !eol_spec(#[trigger] s[k]),
        content_end(s, i) < s.len() ==> eol_spec(s[content_end(s, i)]),
    decreases s.len() - i,
{
    if i < s.len() && !eol_spec(s[i]) {
        lemma_content_end(s, i + 1);
    }
}

proof fn lemma_eol_end(s: Seq<u8>, i: int, nl: bool, cr: bool)
    requires
        0 <= i <= s.len(),
    ensures
        i <= eol_end(s, i, nl, cr) <= s.len(),
        i < s.len() && eol_spec(s[i]) && !nl && !cr ==> i < eol_end(s, i, nl, cr),
    decreases s.len() - i,
{
    if i < s.len() && s[i] != 0 {
        if s[i] == b'\n' && !nl {
            lemma_eol_end(s, i + 1, true, cr);
        } else if s[i] == b'\r' && !cr {
            lemma_eol_end(s, i + 1, nl, true);
        }
    }
}

// ---------------------------------------------------------------------------
// Specification: whitespace, comments, continuation.
// ---------------------------------------------------------------------------

/// `WHITESPACE` in `src/fundamental/string-util.h`.
pub open spec fn ws_spec(c: u8) -> bool {
    c == b' ' || c == b'\t' || c == b'\n' || c == b'\r'
}

/// `skip_leading_chars(s, WHITESPACE)`.
pub open spec fn skip_ws(s: Seq<u8>) -> Seq<u8>
    decreases s.len(),
{
    if s.len() > 0 && ws_spec(s[0]) {
        skip_ws(s.skip(1))
    } else {
        s
    }
}

/// `delete_trailing_chars(s, WHITESPACE)`.
pub open spec fn drop_ws(s: Seq<u8>) -> Seq<u8>
    decreases s.len(),
{
    if s.len() > 0 && ws_spec(s.last()) {
        drop_ws(s.drop_last())
    } else {
        s
    }
}

/// `strstrip()`.
pub open spec fn strip_spec(s: Seq<u8>) -> Seq<u8> {
    drop_ws(skip_ws(s))
}

/// Stripping twice is stripping once.
pub proof fn lemma_strip_idempotent(s: Seq<u8>)
    ensures
        strip_spec(strip_spec(s)) == strip_spec(s),
{
    lemma_strip(s);
}

/// A stripped string neither starts nor ends with whitespace, and what was
/// taken off is nothing but whitespace.
pub proof fn lemma_strip(s: Seq<u8>)
    ensures
        ({
            let t = strip_spec(s);
            let a = s.len() - skip_ws(s).len();
            &&& 0 <= a <= a + t.len() <= s.len()
            &&& t == s.subrange(a, a + t.len())
            &&& t.len() > 0 ==> !ws_spec(t[0]) && !ws_spec(t.last())
            &&& forall|k: int| 0 <= k < a ==> ws_spec(#[trigger] s[k])
            &&& forall|k: int| a + t.len() <= k < s.len() ==> ws_spec(#[trigger] s[k])
        }),
{
    lemma_skip_ws(s);
    let u = skip_ws(s);
    lemma_drop_ws(u);
    let t = drop_ws(u);
    let a = s.len() - u.len();
    assert(t =~= s.subrange(a, a + t.len()));
    if t.len() > 0 {
        assert(t[0] == u[0]);
    }
    assert forall|k: int| a + t.len() <= k < s.len() implies ws_spec(#[trigger] s[k]) by {
        assert(s[k] == u[k - a]);
    }
}

proof fn lemma_skip_ws(s: Seq<u8>)
    ensures
        skip_ws(s).len() <= s.len(),
        skip_ws(s) == s.subrange(s.len() - skip_ws(s).len(), s.len() as int),
        skip_ws(s).len() > 0 ==> !ws_spec(skip_ws(s)[0]),
        forall|k: int| 0 <= k < s.len() - skip_ws(s).len() ==> ws_spec(#[trigger] s[k]),
    decreases s.len(),
{
    if s.len() > 0 && ws_spec(s[0]) {
        lemma_skip_ws(s.skip(1));
        let t = skip_ws(s);
        assert(t =~= s.subrange(s.len() - t.len(), s.len() as int));
        assert forall|k: int| 0 <= k < s.len() - t.len() implies ws_spec(#[trigger] s[k]) by {
            if k > 0 {
                assert(s[k] == s.skip(1)[k - 1]);
            }
        }
    } else {
        assert(s =~= s.subrange(0, s.len() as int));
    }
}

proof fn lemma_drop_ws(s: Seq<u8>)
    ensures
        drop_ws(s).len() <= s.len(),
        drop_ws(s) == s.subrange(0, drop_ws(s).len() as int),
        drop_ws(s).len() > 0 ==> !ws_spec(drop_ws(s).last()),
        forall|k: int| drop_ws(s).len() <= k < s.len() ==> ws_spec(#[trigger] s[k]),
    decreases s.len(),
{
    if s.len() > 0 && ws_spec(s.last()) {
        lemma_drop_ws(s.drop_last());
        let t = drop_ws(s);
        assert(t =~= s.subrange(0, t.len() as int));
        assert forall|k: int| t.len() <= k < s.len() implies ws_spec(#[trigger] s[k]) by {
            if k < s.len() - 1 {
                assert(s[k] == s.drop_last()[k]);
            }
        }
    } else {
        assert(s =~= s.subrange(0, s.len() as int));
    }
}

/// A comment line: the first byte after leading whitespace is one of
/// `COMMENTS`, `#` or `;`.
pub open spec fn is_comment_spec(s: Seq<u8>) -> bool {
    let t = skip_ws(s);
    t.len() > 0 && (t[0] == b'#' || t[0] == b';')
}

/// The state of `config_parse()`'s scan for a continuation after the first
/// `n` bytes: the last byte was a backslash that is not itself escaped.
pub open spec fn escaped_spec(s: Seq<u8>, n: int) -> bool
    decreases n,
{
    if n <= 0 {
        false
    } else if escaped_spec(s, n - 1) {
        false
    } else {
        s[n - 1] == b'\\'
    }
}

/// How many backslashes the first `n` bytes end in.
pub open spec fn trailing_backslashes(s: Seq<u8>, n: int) -> int
    decreases n,
{
    if n <= 0 || s[n - 1] != b'\\' {
        0
    } else {
        1 + trailing_backslashes(s, n - 1)
    }
}

/// A line continues exactly when it ends in an odd number of backslashes.
pub proof fn lemma_escaped(s: Seq<u8>, n: int)
    requires
        0 <= n <= s.len(),
    ensures
        escaped_spec(s, n) == (trailing_backslashes(s, n) % 2 == 1),
        trailing_backslashes(s, n) >= 0,
    decreases n,
{
    if n > 0 {
        lemma_escaped(s, n - 1);
    }
}

// ---------------------------------------------------------------------------
// Specification: UTF-8. `utf8_is_valid()` in `src/basic/utf8.c` accepts
// well-formed UTF-8 (the Unicode standard's table 3-7: no overlong forms,
// no surrogates, nothing above U+10FFFF) that has no NUL byte and none of
// the noncharacters U+FDD0..U+FDEF, U+xxFFFE and U+xxFFFF.
// ---------------------------------------------------------------------------

/// The byte at `i`, or NUL at and after the end.
pub open spec fn at(s: Seq<u8>, i: int) -> u8 {
    if 0 <= i < s.len() {
        s[i]
    } else {
        0
    }
}

/// A continuation byte.
pub open spec fn cont(b: u8) -> bool {
    0x80 <= b <= 0xbf
}

/// A well-formed three byte sequence.
pub open spec fn three_ok(b0: u8, b1: u8, b2: u8) -> bool {
    &&& cont(b2)
    &&& {
        ||| b0 == 0xe0 && 0xa0 <= b1 <= 0xbf
        ||| 0xe1 <= b0 <= 0xec && cont(b1)
        ||| b0 == 0xed && 0x80 <= b1 <= 0x9f
        ||| 0xee <= b0 <= 0xef && cont(b1)
    }
}

/// U+FDD0..U+FDEF, U+FFFE and U+FFFF, as encoded.
pub open spec fn nonchar3(b0: u8, b1: u8, b2: u8) -> bool {
    b0 == 0xef && ((b1 == 0xb7 && 0x90 <= b2 <= 0xaf) || (b1 == 0xbf && b2 >= 0xbe))
}

/// A well-formed four byte sequence.
pub open spec fn four_ok(b0: u8, b1: u8, b2: u8, b3: u8) -> bool {
    &&& cont(b2)
    &&& cont(b3)
    &&& {
        ||| b0 == 0xf0 && 0x90 <= b1 <= 0xbf
        ||| 0xf1 <= b0 <= 0xf3 && cont(b1)
        ||| b0 == 0xf4 && 0x80 <= b1 <= 0x8f
    }
}

/// U+1FFFE, U+1FFFF, ... U+10FFFE, U+10FFFF, as encoded.
pub open spec fn nonchar4(b1: u8, b2: u8, b3: u8) -> bool {
    b1 & 0x0f == 0x0f && b2 == 0xbf && b3 >= 0xbe
}

/// The length of the character that starts at `i`, or 0 if there is none
/// that `utf8_is_valid()` accepts.
pub open spec fn char_len_spec(s: Seq<u8>, i: int) -> int {
    let b0 = at(s, i);
    let b1 = at(s, i + 1);
    let b2 = at(s, i + 2);
    let b3 = at(s, i + 3);
    if 0x01 <= b0 <= 0x7f {
        1
    } else if 0xc2 <= b0 <= 0xdf && cont(b1) {
        2
    } else if three_ok(b0, b1, b2) && !nonchar3(b0, b1, b2) {
        3
    } else if four_ok(b0, b1, b2, b3) && !nonchar4(b1, b2, b3) {
        4
    } else {
        0
    }
}

/// `utf8_is_valid()` for the bytes from `i` on.
pub open spec fn utf8_valid_spec(s: Seq<u8>, i: int) -> bool
    decreases s.len() - i,
{
    if i >= s.len() {
        true
    } else {
        char_len_spec(s, i) > 0 && utf8_valid_spec(s, i + char_len_spec(s, i))
    }
}

// ---------------------------------------------------------------------------
// Specification: one logical line. `parse_line()` in
// `src/shared/conf-parser.c`, without the bookkeeping of sections.
// ---------------------------------------------------------------------------

/// What `string_is_safe(p, 0)` refuses in a string that is valid UTF-8:
/// control characters, backslash, quotes and glob characters.
pub open spec fn unsafe_byte(b: u8) -> bool {
    b < 0x20 || b == 0x7f || b == b'\\' || b == b'"' || b == b'\'' || b == b'*' || b == b'?' || b == b'['
}

/// `string_is_safe(p, 0)` for a string that is valid UTF-8.
pub open spec fn safe_spec(s: Seq<u8>) -> bool {
    s.len() > 0 && forall|j: int| 0 <= j < s.len() ==> !unsafe_byte(#[trigger] s[j])
}

/// What a logical line is.
pub enum Line {
    /// Nothing but whitespace.
    Blank,
    /// Not valid UTF-8. Fatal.
    InvalidUtf8,
    /// Starts with `[` but does not end with `]`. Fatal.
    BadHeader,
    /// `[name]` with a name that is empty or not safe. Fatal.
    UnsafeHeader,
    /// `[name]`.
    Header { name: Seq<u8> },
    /// No `=`.
    NoEquals,
    /// Nothing before the first `=`.
    NoKey,
    /// `key=value`, split at the first `=` and both stripped.
    Assignment { key: Seq<u8>, value: Seq<u8> },
}

/// A stripped, non-empty line.
pub open spec fn scan_spec(l: Seq<u8>) -> Line {
    let e = crate::resolve::index(l, b'=');
    if !utf8_valid_spec(l, 0) {
        Line::InvalidUtf8
    } else if l[0] == b'[' {
        if l.last() != b']' {
            Line::BadHeader
        } else if !safe_spec(l.subrange(1, l.len() - 1)) {
            Line::UnsafeHeader
        } else {
            Line::Header { name: l.subrange(1, l.len() - 1) }
        }
    } else if e < 0 {
        Line::NoEquals
    } else if e == 0 {
        Line::NoKey
    } else {
        Line::Assignment { key: strip_spec(l.subrange(0, e)), value: strip_spec(l.subrange(e + 1, l.len() as int)) }
    }
}

/// Any logical line.
pub open spec fn line_spec(raw: Seq<u8>) -> Line {
    if strip_spec(raw).len() == 0 {
        Line::Blank
    } else {
        scan_spec(strip_spec(raw))
    }
}

// ---------------------------------------------------------------------------
// The code.
// ---------------------------------------------------------------------------

/// The line too long for `read_line()`.
pub struct TooLong;

/// `read_line_full()`: the line that starts at `pos`, without its
/// end-of-line marker, and where the next line starts. `\n`, `\r` and NUL
/// all end a line, alone or in the combinations `\r\n`, `\n\r`, and any of
/// those followed by one NUL. `None` at the end of the input. A line of
/// `limit` bytes or more is too long.
// port: src/basic/fileio.c read_line_full partial
pub fn read_line(input: &[u8], pos: usize, limit: usize) -> (r: Result<Option<(Vec<u8>, usize)>, TooLong>)
    requires
        pos <= input.len(),
        limit > 0,
    ensures
        match r {
            Ok(None) => pos == input.len(),
            Ok(Some((line, next))) => {
                &&& pos < next <= input.len()
                &&& line@ == input@.subrange(pos as int, content_end(input@, pos as int))
                &&& line.len() < limit
                &&& next == eol_end(input@, content_end(input@, pos as int), false, false)
            },
            Err(_) => pos < input.len() && content_end(input@, pos as int) - pos >= limit,
        },
{
    if pos >= input.len() {
        return Ok(None);
    }
    proof {
        lemma_content_end(input@, pos as int);
    }
    let mut buf: Vec<u8> = Vec::new();
    let mut i = pos;
    assert(buf@ =~= input@.subrange(pos as int, i as int));
    // Checked before each read, so a line of exactly `limit` bytes is
    // already too long.
    while buf.len() < limit && i < input.len() && !(input[i] == b'\n' || input[i] == b'\r' || input[i] == 0)
        invariant
            pos <= i <= input.len(),
            buf@ == input@.subrange(pos as int, i as int),
            content_end(input@, pos as int) == content_end(input@, i as int),
        decreases input.len() - i,
    {
        buf.push(input[i]);
        i += 1;
        assert(buf@ =~= input@.subrange(pos as int, i as int));
    }
    if buf.len() >= limit {
        proof {
            lemma_content_end(input@, i as int);
        }
        return Err(TooLong);
    }
    // The end-of-line marker.
    proof {
        lemma_eol_end(input@, i as int, false, false);
        assert(content_end(input@, i as int) == i);
    }
    let ghost end = i;
    let mut nl = false;
    let mut cr = false;
    loop
        invariant
            pos <= end <= i <= input.len(),
            end == content_end(input@, pos as int),
            buf@ == input@.subrange(pos as int, end as int),
            buf.len() < limit,
            pos < eol_end(input@, end as int, false, false),
            eol_end(input@, end as int, false, false) == eol_end(input@, i as int, nl, cr),
        decreases input.len() - i,
    {
        if i >= input.len() {
            return Ok(Some((buf, i)));
        }
        let c = input[i];
        if c == 0 {
            return Ok(Some((buf, i + 1)));
        } else if c == b'\n' && !nl {
            nl = true;
        } else if c == b'\r' && !cr {
            cr = true;
        } else {
            return Ok(Some((buf, i)));
        }
        i += 1;
    }
}

fn is_ws(c: u8) -> (r: bool)
    ensures
        r == ws_spec(c),
{
    c == b' ' || c == b'\t' || c == b'\n' || c == b'\r'
}

/// `strstrip()`: where `s` without leading and trailing whitespace starts
/// and ends.
// port: src/basic/string-util.c strstrip tested=settings_differential
pub fn strip(s: &[u8]) -> (r: (usize, usize))
    ensures
        r.0 <= r.1 <= s.len(),
        s@.subrange(r.0 as int, r.1 as int) == strip_spec(s@),
        r.0 == s.len() - skip_ws(s@).len(),
{
    let mut start = 0;
    assert(s@.skip(0) =~= s@);
    while start < s.len() && is_ws(s[start])
        invariant
            start <= s.len(),
            skip_ws(s@) == skip_ws(s@.skip(start as int)),
        decreases s.len() - start,
    {
        assert(s@.skip(start as int).skip(1) =~= s@.skip(start + 1));
        start += 1;
    }
    proof {
        lemma_skip_ws(s@);
        lemma_skip_ws(s@.skip(start as int));
    }
    let mut end = s.len();
    assert(s@.skip(start as int) =~= s@.subrange(start as int, end as int));
    while end > start && is_ws(s[end - 1])
        invariant
            start <= end <= s.len(),
            drop_ws(skip_ws(s@)) == drop_ws(s@.subrange(start as int, end as int)),
        decreases end,
    {
        assert(s@.subrange(start as int, end as int).drop_last() =~= s@.subrange(start as int, end - 1));
        end -= 1;
    }
    (start, end)
}

/// Whether `config_parse()` drops the line as a comment.
pub fn is_comment(s: &[u8]) -> (r: bool)
    ensures
        r == is_comment_spec(s@),
{
    let mut i = 0;
    assert(s@.skip(0) =~= s@);
    while i < s.len() && is_ws(s[i])
        invariant
            i <= s.len(),
            skip_ws(s@) == skip_ws(s@.skip(i as int)),
        decreases s.len() - i,
    {
        assert(s@.skip(i as int).skip(1) =~= s@.skip(i + 1));
        i += 1;
    }
    i < s.len() && (s[i] == b'#' || s[i] == b';')
}

/// Whether the line continues on the next: it ends in an unescaped
/// backslash.
pub fn ends_escaped(p: &[u8]) -> (r: bool)
    ensures
        r == escaped_spec(p@, p.len() as int),
        r ==> p.len() > 0 && p[p.len() - 1] == b'\\',
{
    let mut escaped = false;
    let mut i = 0;
    while i < p.len()
        invariant
            i <= p.len(),
            escaped == escaped_spec(p@, i as int),
        decreases p.len() - i,
    {
        if escaped {
            escaped = false;
        } else if p[i] == b'\\' {
            escaped = true;
        }
        i += 1;
    }
    escaped
}

proof fn lemma_lead(b: u8)
    ensures
        (b & 0xe0 == 0xc0) == (0xc0 <= b <= 0xdf),
        (b & 0xf0 == 0xe0) == (0xe0 <= b <= 0xef),
        (b & 0xf8 == 0xf0) == (0xf0 <= b <= 0xf7),
        (b & 0xc0 == 0x80) == (0x80 <= b <= 0xbf),
{
    assert((b & 0xe0 == 0xc0) == (0xc0 <= b <= 0xdf)) by (bit_vector);
    assert((b & 0xf0 == 0xe0) == (0xe0 <= b <= 0xef)) by (bit_vector);
    assert((b & 0xf8 == 0xf0) == (0xf0 <= b <= 0xf7)) by (bit_vector);
    assert((b & 0xc0 == 0x80) == (0x80 <= b <= 0xbf)) by (bit_vector);
}

/// Two bytes: the decoded value needs two bytes exactly when the first
/// byte is not `C0` or `C1`.
proof fn lemma_two(b0: u8, b1: u8)
    requires
        0xc0 <= b0 <= 0xdf,
        0x80 <= b1 <= 0xbf,
    ensures
        ((((b0 & 0x1f) as u32) << 6 | (b1 & 0x3f) as u32) >= 0x80) == (b0 >= 0xc2),
{
    assert(((((b0 & 0x1f) as u32) << 6 | (b1 & 0x3f) as u32) >= 0x80) == (b0 >= 0xc2)) by (bit_vector)
        requires
            0xc0 <= b0 <= 0xdf,
            0x80 <= b1 <= 0xbf,
    ;
}

/// Three bytes: the decoded value needs three bytes and is a valid code
/// point exactly when the bytes are a well-formed sequence that is not a
/// noncharacter.
proof fn lemma_three(b0: u8, b1: u8, b2: u8)
    requires
        0xe0 <= b0 <= 0xef,
        0x80 <= b1 <= 0xbf,
        0x80 <= b2 <= 0xbf,
    ensures
        ({
            let u = ((b0 & 0x0f) as u32) << 12 | ((b1 & 0x3f) as u32) << 6 | (b2 & 0x3f) as u32;
            (u >= 0x800 && crate::words::unichar_valid_spec(u)) == (three_ok(b0, b1, b2) && !nonchar3(b0, b1, b2))
        }),
{
    let u = ((b0 & 0x0f) as u32) << 12 | ((b1 & 0x3f) as u32) << 6 | (b2 & 0x3f) as u32;
    assert((u >= 0x800 && u < 0x11_0000 && (u & 0xffff_f800) != 0xd800 && !(0xfdd0 <= u <= 0xfdef) && (u & 0xfffe)
        != 0xfffe) == (((b0 == 0xe0 && 0xa0 <= b1 <= 0xbf) || (0xe1 <= b0 <= 0xec) || (b0 == 0xed && 0x80 <= b1
        <= 0x9f) || (0xee <= b0 <= 0xef)) && !(b0 == 0xef && ((b1 == 0xb7 && 0x90 <= b2 <= 0xaf) || (b1 == 0xbf
        && b2 >= 0xbe))))) by (bit_vector)
        requires
            0xe0 <= b0 <= 0xef,
            0x80 <= b1 <= 0xbf,
            0x80 <= b2 <= 0xbf,
            u == ((b0 & 0x0f) as u32) << 12 | ((b1 & 0x3f) as u32) << 6 | (b2 & 0x3f) as u32,
    ;
}

/// Four bytes, likewise.
proof fn lemma_four(b0: u8, b1: u8, b2: u8, b3: u8)
    requires
        0xf0 <= b0 <= 0xf7,
        0x80 <= b1 <= 0xbf,
        0x80 <= b2 <= 0xbf,
        0x80 <= b3 <= 0xbf,
    ensures
        ({
            let u = ((b0 & 0x07) as u32) << 18 | ((b1 & 0x3f) as u32) << 12 | ((b2 & 0x3f) as u32) << 6 | (b3
                & 0x3f) as u32;
            (u >= 0x1_0000 && crate::words::unichar_valid_spec(u)) == (four_ok(b0, b1, b2, b3) && !nonchar4(
                b1,
                b2,
                b3,
            ))
        }),
{
    let u = ((b0 & 0x07) as u32) << 18 | ((b1 & 0x3f) as u32) << 12 | ((b2 & 0x3f) as u32) << 6 | (b3 & 0x3f) as u32;
    assert((u >= 0x1_0000 && u < 0x11_0000 && (u & 0xffff_f800) != 0xd800 && !(0xfdd0 <= u <= 0xfdef) && (u
        & 0xfffe) != 0xfffe) == (((b0 == 0xf0 && 0x90 <= b1 <= 0xbf) || (0xf1 <= b0 <= 0xf3) || (b0 == 0xf4 && 0x80
        <= b1 <= 0x8f)) && !(b1 & 0x0f == 0x0f && b2 == 0xbf && b3 >= 0xbe))) by (bit_vector)
        requires
            0xf0 <= b0 <= 0xf7,
            0x80 <= b1 <= 0xbf,
            0x80 <= b2 <= 0xbf,
            0x80 <= b3 <= 0xbf,
            u == ((b0 & 0x07) as u32) << 18 | ((b1 & 0x3f) as u32) << 12 | ((b2 & 0x3f) as u32) << 6 | (b3 & 0x3f) as u32,
    ;
}

/// `utf8_encoded_valid_unichar()`: the length of the character at `s[i]`,
/// or 0 if it is not valid. Like upstream, this decodes the character and
/// then checks that it needed that many bytes and is a valid code point.
// port: src/basic/utf8.h utf8_encoded_valid_unichar
// port: src/basic/utf8.c utf8_encoded_valid_unichar_full
fn char_len(s: &[u8], i: usize) -> (n: usize)
    requires
        i < s.len(),
    ensures
        n == char_len_spec(s@, i as int),
        i + n <= s.len(),
{
    let b0 = s[i];
    let rest = s.len() - i;
    proof {
        lemma_lead(b0);
        lemma_lead(at(s@, i + 1));
        lemma_lead(at(s@, i + 2));
        lemma_lead(at(s@, i + 3));
    }
    // utf8_encoded_expected_len()
    if b0 < 0x80 {
        // An embedded NUL is not valid.
        if b0 == 0 {
            0
        } else {
            1
        }
    } else if b0 & 0xe0 == 0xc0 {
        if rest < 2 || s[i + 1] & 0xc0 != 0x80 {
            return 0;
        }
        let b1 = s[i + 1];
        let u = ((b0 & 0x1f) as u32) << 6 | (b1 & 0x3f) as u32;
        proof {
            lemma_two(b0, b1);
        }
        // Check if the encoded length matches the encoded value. Every
        // value of two bytes is a valid code point.
        if u < 0x80 {
            return 0;
        }
        2
    } else if b0 & 0xf0 == 0xe0 {
        if rest < 3 || s[i + 1] & 0xc0 != 0x80 || s[i + 2] & 0xc0 != 0x80 {
            return 0;
        }
        let b1 = s[i + 1];
        let b2 = s[i + 2];
        let u = ((b0 & 0x0f) as u32) << 12 | ((b1 & 0x3f) as u32) << 6 | (b2 & 0x3f) as u32;
        proof {
            lemma_three(b0, b1, b2);
        }
        if u < 0x800 || !unichar_is_valid(u) {
            return 0;
        }
        3
    } else if b0 & 0xf8 == 0xf0 {
        if rest < 4 || s[i + 1] & 0xc0 != 0x80 || s[i + 2] & 0xc0 != 0x80 || s[i + 3] & 0xc0 != 0x80 {
            return 0;
        }
        let b1 = s[i + 1];
        let b2 = s[i + 2];
        let b3 = s[i + 3];
        let u = ((b0 & 0x07) as u32) << 18 | ((b1 & 0x3f) as u32) << 12 | ((b2 & 0x3f) as u32) << 6 | (b3 & 0x3f) as u32;
        proof {
            lemma_four(b0, b1, b2, b3);
        }
        if u < 0x1_0000 || !unichar_is_valid(u) {
            return 0;
        }
        4
    } else {
        // A continuation byte, FE or FF, which start no character; or the
        // start of a five or six byte form. Upstream decodes those forms
        // and then refuses them all: a value that needs five or six bytes
        // is above U+10FFFF, and a smaller one fails the length check.
        0
    }
}

/// `utf8_is_valid()`.
// port: src/basic/utf8.h utf8_is_valid
// port: src/basic/utf8.c utf8_is_valid_n partial
pub fn utf8_valid(s: &[u8]) -> (r: bool)
    ensures
        r == utf8_valid_spec(s@, 0),
{
    let mut i = 0;
    while i < s.len()
        invariant
            i <= s.len(),
            utf8_valid_spec(s@, 0) == utf8_valid_spec(s@, i as int),
        decreases s.len() - i,
    {
        let n = char_len(s, i);
        if n == 0 {
            return false;
        }
        i += n;
    }
    true
}

/// `string_is_safe(p, 0)` for a string that is valid UTF-8: non-empty, no
/// control characters, no backslash, no quotes, no glob characters.
// port: src/basic/string-util.c string_is_safe partial
pub fn string_is_safe(s: &[u8]) -> (r: bool)
    ensures
        r == safe_spec(s@),
{
    if s.is_empty() {
        return false;
    }
    let mut i = 0;
    while i < s.len()
        invariant
            i <= s.len(),
            forall|j: int| 0 <= j < i ==> !unsafe_byte(#[trigger] s[j]),
        decreases s.len() - i,
    {
        let b = s[i];
        if b < 0x20 || b == 0x7f || b == b'\\' || b == b'"' || b == b'\'' || b == b'*' || b == b'?' || b == b'[' {
            assert(unsafe_byte(s@[i as int]));
            return false;
        }
        i += 1;
    }
    true
}

/// What a logical line is, with the places of its parts in the stripped
/// line. See `Line`.
pub enum Scanned {
    InvalidUtf8,
    BadHeader,
    UnsafeHeader,
    /// The name is `l[1..l.len() - 1]`.
    Header,
    NoEquals,
    NoKey,
    /// The key is `l[key.0..key.1]`, the value `l[value.0..value.1]`.
    Assignment { key: (usize, usize), value: (usize, usize) },
}

impl Scanned {
    pub open spec fn view(self, l: Seq<u8>) -> Line {
        match self {
            Scanned::InvalidUtf8 => Line::InvalidUtf8,
            Scanned::BadHeader => Line::BadHeader,
            Scanned::UnsafeHeader => Line::UnsafeHeader,
            Scanned::Header => Line::Header { name: l.subrange(1, l.len() - 1) },
            Scanned::NoEquals => Line::NoEquals,
            Scanned::NoKey => Line::NoKey,
            Scanned::Assignment { key, value } => Line::Assignment {
                key: l.subrange(key.0 as int, key.1 as int),
                value: l.subrange(value.0 as int, value.1 as int),
            },
        }
    }
}

/// The part of `parse_line()` that does not depend on the section: what
/// the stripped, non-empty line `l` is.
pub fn scan(l: &[u8]) -> (r: Scanned)
    requires
        l.len() > 0,
    ensures
        r.view(l@) == scan_spec(l@),
        r is Header ==> l.len() >= 2,
        r matches Scanned::Assignment { key, value } ==> key.0 <= key.1 <= l.len() && value.0 <= value.1 <= l.len(),
{
    if !utf8_valid(l) {
        return Scanned::InvalidUtf8;
    }
    let k = l.len();
    if l[0] == b'[' {
        if l[k - 1] != b']' {
            return Scanned::BadHeader;
        }
        if !string_is_safe(slice_subrange(l, 1, k - 1)) {
            return Scanned::UnsafeHeader;
        }
        return Scanned::Header;
    }
    assert(l@.subrange(0, k as int) =~= l@);
    let e = match find_first(l, k, b'=') {
        Some(e) => e,
        None => return Scanned::NoEquals,
    };
    if e == 0 {
        return Scanned::NoKey;
    }
    let key = strip(slice_subrange(l, 0, e));
    let value = strip(slice_subrange(l, e + 1, k));
    assert(l@.subrange(0, e as int).subrange(key.0 as int, key.1 as int) =~= l@.subrange(key.0 as int, key.1 as int));
    assert(l@.subrange(e + 1, k as int).subrange(value.0 as int, value.1 as int) =~= l@.subrange(
        e + 1 + value.0,
        e + 1 + value.1,
    ));
    Scanned::Assignment { key, value: (e + 1 + value.0, e + 1 + value.1) }
}

// ---------------------------------------------------------------------------
// `config_parse()`: the loop over the lines of a file. Free of panics, and
// built from the functions above, but without a specification of its own.
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Level {
    Error,
    Warning,
}

/// `Entry`, as bytes.
pub struct RawEntry {
    pub section: Vec<u8>,
    pub key: Vec<u8>,
    pub value: Vec<u8>,
    pub line: u32,
    pub section_line: u32,
}

/// `DiagnosticKind`, as bytes.
pub enum RawKind {
    InvalidUtf8,
    InvalidSectionHeader(Vec<u8>),
    UnsafeSectionName(Vec<u8>),
    UnknownSection(Vec<u8>),
    AssignmentOutsideSection,
    MissingEquals,
    MissingKey,
    LineTooLong,
    ContinuationTooLong,
}

/// `Diagnostic`, as bytes.
pub struct RawDiagnostic {
    pub line: u32,
    pub level: Level,
    pub kind: RawKind,
}

/// `Lexed`, as bytes.
pub struct RawLexed {
    pub entries: Vec<RawEntry>,
    pub diagnostics: Vec<RawDiagnostic>,
    pub fatal: Option<RawDiagnostic>,
}

/// The section the lexer is in.
struct Section {
    name: Option<Vec<u8>>,
    /// Line of its header, 0 if none.
    line: u32,
    /// The last header named a section that is not accepted.
    ignored: bool,
}

/// What one logical line adds to the result.
enum Outcome {
    Nothing,
    Entry(RawEntry),
    Warning(RawDiagnostic),
    Fatal(RawDiagnostic),
}

/// `nulstr_contains()`.
fn listed(list: &[&[u8]], name: &[u8]) -> bool {
    let mut k = 0;
    while k < list.len()
        invariant
            k <= list.len(),
        decreases list.len() - k,
    {
        if bytes_eq(list[k], name) {
            return true;
        }
        k += 1;
    }
    false
}

/// A list item starting with `-` names a section that is ignored without a
/// warning.
fn listed_with_dash(list: &[&[u8]], name: &[u8]) -> bool {
    let mut k = 0;
    while k < list.len()
        invariant
            k <= list.len(),
        decreases list.len() - k,
    {
        let t = list[k];
        if !t.is_empty() && t[0] == b'-' && bytes_eq(slice_subrange(t, 1, t.len()), name) {
            return true;
        }
        k += 1;
    }
    false
}

fn warning(line: u32, kind: RawKind) -> Outcome {
    Outcome::Warning(RawDiagnostic { line, level: Level::Warning, kind })
}

/// `parse_line()`: one logical line. `known` is the list of sections that
/// are accepted, `None` for all.
// port: src/shared/conf-parser.c parse_line partial
fn parse_line(st: Section, known: Option<&[&[u8]]>, line: u32, raw: &[u8]) -> (Section, Outcome) {
    let (a, b) = strip(raw);
    if a == b {
        return (st, Outcome::Nothing);
    }
    let l = slice_subrange(raw, a, b);
    match scan(l) {
        // log_syntax_invalid_utf8() returns -EINVAL, which config_parse()
        // treats as fatal even though the message says "ignoring".
        Scanned::InvalidUtf8 => (
            st,
            Outcome::Fatal(RawDiagnostic { line, level: Level::Warning, kind: RawKind::InvalidUtf8 }),
        ),
        Scanned::BadHeader => (
            st,
            Outcome::Fatal(
                RawDiagnostic { line, level: Level::Error, kind: RawKind::InvalidSectionHeader(to_vec(l)) },
            ),
        ),
        Scanned::UnsafeHeader => (
            st,
            Outcome::Fatal(RawDiagnostic { line, level: Level::Error, kind: RawKind::UnsafeSectionName(to_vec(l)) }),
        ),
        Scanned::Header => {
            let name = slice_subrange(l, 1, l.len() - 1);
            let accepted = match known {
                None => true,
                Some(list) => listed(list, name),
            };
            if accepted {
                (Section { name: Some(to_vec(name)), line, ignored: false }, Outcome::Nothing)
            } else {
                let silent = (name.len() >= 2 && name[0] == b'X' && name[1] == b'-') || match known {
                    None => false,
                    Some(list) => listed_with_dash(list, name),
                };
                let outcome = if silent {
                    Outcome::Nothing
                } else {
                    warning(line, RawKind::UnknownSection(to_vec(name)))
                };
                (Section { name: None, line: 0, ignored: true }, outcome)
            }
        },
        scanned => {
            if known.is_some() && st.name.is_none() {
                let outcome = if st.ignored {
                    Outcome::Nothing
                } else {
                    warning(line, RawKind::AssignmentOutsideSection)
                };
                return (st, outcome);
            }
            let outcome = match scanned {
                Scanned::NoEquals => warning(line, RawKind::MissingEquals),
                Scanned::NoKey => warning(line, RawKind::MissingKey),
                Scanned::Assignment { key, value } => Outcome::Entry(
                    RawEntry {
                        section: match &st.name {
                            Some(n) => to_vec(n.as_slice()),
                            None => Vec::new(),
                        },
                        key: to_vec(slice_subrange(l, key.0, key.1)),
                        value: to_vec(slice_subrange(l, value.0, value.1)),
                        line,
                        section_line: st.line,
                    },
                ),
                _ => Outcome::Nothing,
            };
            (st, outcome)
        },
    }
}

/// `config_parse()`: lex the contents of one unit file or drop-in. `known`
/// is the list of sections that are accepted, `None` for all.
// port: src/shared/conf-parser.c config_parse partial
pub fn lex_bytes(input: &[u8], known: Option<&[&[u8]]>) -> RawLexed {
    let mut entries: Vec<RawEntry> = Vec::new();
    let mut diagnostics: Vec<RawDiagnostic> = Vec::new();
    let mut st = Section { name: None, line: 0, ignored: false };
    let mut pos: usize = 0;
    let mut line: u32 = 0;
    let mut bom_seen = false;
    let mut continuation: Option<Vec<u8>> = None;

    loop
        invariant
            pos <= input.len(),
        decreases input.len() - pos,
    {
        let (buf, next) = match read_line(input, pos, LONG_LINE_MAX) {
            Ok(Some(read)) => read,
            Ok(None) => {
                // File ended inside a continuation. Upstream parses what it
                // has and bumps the line number once more.
                let mut fatal = None;
                if let Some(c) = continuation {
                    let (_, outcome) = parse_line(st, known, line.saturating_add(1), c.as_slice());
                    match outcome {
                        Outcome::Nothing => {},
                        Outcome::Entry(e) => entries.push(e),
                        Outcome::Warning(d) => diagnostics.push(d),
                        Outcome::Fatal(d) => fatal = Some(d),
                    }
                }
                return RawLexed { entries, diagnostics, fatal };
            },
            Err(_) => {
                let fatal = Some(RawDiagnostic { line, level: Level::Error, kind: RawKind::LineTooLong });
                return RawLexed { entries, diagnostics, fatal };
            },
        };
        pos = next;
        line = line.saturating_add(1);

        // A comment line is dropped before anything else looks at it, so
        // it neither ends nor joins a continuation.
        if !is_comment(buf.as_slice()) {
            // The BOM is stripped from the first line that starts with one,
            // which is not necessarily the first line of the file.
            let mut start = 0;
            if !bom_seen && buf.len() >= 3 && buf[0] == 0xef && buf[1] == 0xbb && buf[2] == 0xbf {
                start = 3;
                bom_seen = true;
            }
            let l = slice_subrange(buf.as_slice(), start, buf.len());

            let previous = continuation;
            continuation = None;
            let mut p = match previous {
                Some(mut c) => {
                    if c.len() > LONG_LINE_MAX - l.len() {
                        let fatal = Some(
                            RawDiagnostic { line, level: Level::Error, kind: RawKind::ContinuationTooLong },
                        );
                        return RawLexed { entries, diagnostics, fatal };
                    }
                    append(&mut c, l);
                    c
                },
                None => to_vec(l),
            };

            // A line continues when it ends in an unescaped backslash. The
            // backslash becomes a space; the newline is dropped.
            if ends_escaped(p.as_slice()) {
                let last = p.len() - 1;
                p[last] = b' ';
                continuation = Some(p);
            } else {
                let (section, outcome) = parse_line(st, known, line, p.as_slice());
                st = section;
                match outcome {
                    Outcome::Nothing => {},
                    Outcome::Entry(e) => entries.push(e),
                    Outcome::Warning(d) => diagnostics.push(d),
                    Outcome::Fatal(d) => {
                        return RawLexed { entries, diagnostics, fatal: Some(d) };
                    },
                }
            }
        }
    }
}

} // verus!

// ---------------------------------------------------------------------------
// The interface with strings. Not verified: it turns the bytes the
// verified lexer returns into `String`s, one for one.
// ---------------------------------------------------------------------------

/// Which section names the lexer accepts.
#[derive(Debug, Clone, Copy)]
pub enum Sections<'a> {
    /// Accept every section. Upstream passes `sections == NULL` for this; an
    /// assignment before the first section header is then kept, with an empty
    /// section name.
    Any,
    /// Accept only these sections, as upstream does for unit files. A list
    /// item starting with `-` names a section that is ignored without a
    /// warning.
    Known(&'a [&'a str]),
}

/// One `key=value` assignment.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Entry {
    pub section: String,
    pub key: String,
    pub value: String,
    /// Line upstream reports for this assignment. For a continued line this
    /// is the *last* physical line, not the first.
    pub line: u32,
    /// Line of the section header this assignment belongs to, 0 if none.
    pub section_line: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DiagnosticKind {
    /// A logical line is not valid UTF-8 by upstream's rules. Fatal.
    InvalidUtf8,
    /// Line starts with `[` but does not end with `]`. Fatal.
    InvalidSectionHeader(String),
    /// Section name is empty or has control characters, quotes, backslashes
    /// or glob characters. Fatal.
    UnsafeSectionName(String),
    /// Section is not in the known list. Its assignments are dropped.
    UnknownSection(String),
    AssignmentOutsideSection,
    MissingEquals,
    MissingKey,
    /// A physical line reached `LONG_LINE_MAX`. Fatal.
    LineTooLong,
    /// A continued line grew past `LONG_LINE_MAX`. Fatal.
    ContinuationTooLong,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Diagnostic {
    pub line: u32,
    pub level: Level,
    pub kind: DiagnosticKind,
}

impl fmt::Display for Diagnostic {
    /// Upstream's message text for the same condition.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.kind {
            DiagnosticKind::InvalidUtf8 => {
                write!(f, "String is not UTF-8 clean, ignoring assignment")
            }
            DiagnosticKind::InvalidSectionHeader(l) => write!(f, "Invalid section header '{l}'"),
            DiagnosticKind::UnsafeSectionName(l) => write!(f, "Section header invalid '{l}'"),
            DiagnosticKind::UnknownSection(n) => write!(f, "Unknown section '{n}'. Ignoring."),
            DiagnosticKind::AssignmentOutsideSection => {
                write!(f, "Assignment outside of section. Ignoring.")
            }
            DiagnosticKind::MissingEquals => write!(f, "Missing '=', ignoring line."),
            DiagnosticKind::MissingKey => {
                write!(f, "Missing key name before '=', ignoring line.")
            }
            DiagnosticKind::LineTooLong => write!(f, "Line too long"),
            DiagnosticKind::ContinuationTooLong => write!(f, "Continuation line too long"),
        }
    }
}

/// Result of lexing one file.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Lexed {
    pub entries: Vec<Entry>,
    /// Non-fatal diagnostics, in file order.
    pub diagnostics: Vec<Diagnostic>,
    /// Set when upstream would abort parsing the file. Entries seen before
    /// this point stand, because upstream has already applied them.
    pub fatal: Option<Diagnostic>,
}

/// Every string the lexer returns is cut out of a line that passed
/// `utf8_valid()`, at ASCII characters, so this never has to replace
/// anything.
fn string(bytes: Vec<u8>) -> String {
    String::from_utf8(bytes).unwrap_or_else(|e| String::from_utf8_lossy(e.as_bytes()).into_owned())
}

fn diagnostic(d: RawDiagnostic) -> Diagnostic {
    let kind = match d.kind {
        RawKind::InvalidUtf8 => DiagnosticKind::InvalidUtf8,
        RawKind::InvalidSectionHeader(l) => DiagnosticKind::InvalidSectionHeader(string(l)),
        RawKind::UnsafeSectionName(l) => DiagnosticKind::UnsafeSectionName(string(l)),
        RawKind::UnknownSection(n) => DiagnosticKind::UnknownSection(string(n)),
        RawKind::AssignmentOutsideSection => DiagnosticKind::AssignmentOutsideSection,
        RawKind::MissingEquals => DiagnosticKind::MissingEquals,
        RawKind::MissingKey => DiagnosticKind::MissingKey,
        RawKind::LineTooLong => DiagnosticKind::LineTooLong,
        RawKind::ContinuationTooLong => DiagnosticKind::ContinuationTooLong,
    };
    Diagnostic { line: d.line, level: d.level, kind }
}

/// Lex the contents of one unit file or drop-in.
pub fn lex(input: &[u8], sections: Sections<'_>) -> Lexed {
    let raw = match sections {
        Sections::Any => lex_bytes(input, None),
        Sections::Known(list) => {
            let list: Vec<&[u8]> = list.iter().map(|s| s.as_bytes()).collect();
            lex_bytes(input, Some(&list))
        }
    };
    Lexed {
        entries: raw
            .entries
            .into_iter()
            .map(|e| Entry {
                section: string(e.section),
                key: string(e.key),
                value: string(e.value),
                line: e.line,
                section_line: e.section_line,
            })
            .collect(),
        diagnostics: raw.diagnostics.into_iter().map(diagnostic).collect(),
        fatal: raw.fatal.map(diagnostic),
    }
}

/// `utf8_is_valid()`. Stricter than Rust's `str`: upstream also rejects NUL,
/// the Unicode noncharacters U+FDD0..U+FDEF and every U+xxFFFE / U+xxFFFF.
/// Everything else upstream rejects (surrogates, overlong forms, 5 and 6 byte
/// forms, values past U+10FFFF) is already invalid for `str`.
pub fn utf8_is_valid(s: &[u8]) -> Option<&str> {
    if utf8_valid(s) {
        std::str::from_utf8(s).ok()
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const UNIT: Sections<'static> = Sections::Known(&["Unit", "Service", "Install"]);

    fn kv(l: &Lexed) -> Vec<(&str, &str, &str, u32)> {
        l.entries
            .iter()
            .map(|e| (e.section.as_str(), e.key.as_str(), e.value.as_str(), e.line))
            .collect()
    }

    #[test]
    fn basic() {
        let l = lex(b"[Unit]\nDescription = hello  \n\n[Service]\nExecStart=/bin/true\n", UNIT);
        assert_eq!(
            kv(&l),
            vec![("Unit", "Description", "hello", 2), ("Service", "ExecStart", "/bin/true", 5)]
        );
        assert!(l.diagnostics.is_empty() && l.fatal.is_none());
    }

    #[test]
    fn continuation_reports_last_line_and_joins_with_space() {
        let l = lex(b"[Service]\nExecStart=/bin/a \\\n  b \\\n# comment\n  c\n", UNIT);
        assert_eq!(kv(&l), vec![("Service", "ExecStart", "/bin/a    b    c", 5)]);
    }

    #[test]
    fn blank_line_ends_continuation() {
        let l = lex(b"[Service]\nA=1 \\\n\nB=2\n", UNIT);
        assert_eq!(kv(&l), vec![("Service", "A", "1", 3), ("Service", "B", "2", 4)]);
    }

    #[test]
    fn double_backslash_is_not_a_continuation() {
        let l = lex(b"[Service]\nA=1\\\\\nB=2\n", UNIT);
        assert_eq!(kv(&l), vec![("Service", "A", "1\\\\", 2), ("Service", "B", "2", 3)]);
    }

    #[test]
    fn continuation_at_eof_bumps_line() {
        let l = lex(b"[Service]\nA=1\\", UNIT);
        assert_eq!(kv(&l), vec![("Service", "A", "1", 3)]);
    }

    #[test]
    fn comment_after_value_is_not_a_comment() {
        let l = lex(b"[Unit]\nA=1 # x\n  ; real comment\n", UNIT);
        assert_eq!(kv(&l), vec![("Unit", "A", "1 # x", 2)]);
    }

    #[test]
    fn line_endings() {
        let l = lex(b"[Unit]\r\nA=1\rB=2\0C=3\n\rD=4", UNIT);
        assert_eq!(
            kv(&l),
            vec![("Unit", "A", "1", 2), ("Unit", "B", "2", 3), ("Unit", "C", "3", 4), ("Unit", "D", "4", 5)]
        );
    }

    #[test]
    fn unknown_and_extension_sections() {
        let l = lex(b"A=1\n[Bogus]\nB=2\n[X-Mine]\nC=3\n[Unit]\nD=4\n", UNIT);
        assert_eq!(kv(&l), vec![("Unit", "D", "4", 7)]);
        let kinds: Vec<_> = l.diagnostics.iter().map(|d| (d.line, d.kind.clone())).collect();
        assert_eq!(
            kinds,
            vec![
                (1, DiagnosticKind::AssignmentOutsideSection),
                (2, DiagnosticKind::UnknownSection("Bogus".into())),
            ]
        );
    }

    #[test]
    fn bad_lines() {
        let l = lex(b"[Unit]\nnoequals\n=novalue\nkey with space = v\n", UNIT);
        assert_eq!(kv(&l), vec![("Unit", "key with space", "v", 4)]);
        assert_eq!(l.diagnostics.len(), 2);
    }

    #[test]
    fn fatal_cases_keep_earlier_entries() {
        let l = lex(b"[Unit]\nA=1\n[Unit\nB=2\n", UNIT);
        assert_eq!(kv(&l), vec![("Unit", "A", "1", 2)]);
        assert_eq!(l.fatal.as_ref().map(|d| d.line), Some(3));

        let l = lex(b"[Unit]\nA=\xff\nB=2\n", UNIT);
        assert!(l.entries.is_empty());
        assert_eq!(l.fatal.map(|d| d.kind), Some(DiagnosticKind::InvalidUtf8));

        let l = lex(b"[]\n", UNIT);
        assert!(matches!(l.fatal.map(|d| d.kind), Some(DiagnosticKind::UnsafeSectionName(_))));
    }

    #[test]
    fn bom_on_a_later_line_is_stripped_once() {
        let l = lex(b"[Unit]\n\xef\xbb\xbfA=1\n\xef\xbb\xbfB=2\n", UNIT);
        assert_eq!(kv(&l), vec![("Unit", "A", "1", 2), ("Unit", "\u{feff}B", "2", 3)]);
    }

    /// What `utf8_is_valid()` was before it was written out on bytes:
    /// Rust's check, and upstream's noncharacters on top.
    fn utf8_reference(s: &[u8]) -> bool {
        std::str::from_utf8(s).is_ok_and(|s| {
            !s.chars().any(|c| {
                let c = c as u32;
                c == 0 || (0xFDD0..=0xFDEF).contains(&c) || (c & 0xFFFE) == 0xFFFE
            })
        })
    }

    #[test]
    fn utf8_every_code_point() {
        let mut buf = [0u8; 4];
        for c in (0..=0x10_ffffu32).filter_map(char::from_u32) {
            let s = c.encode_utf8(&mut buf).as_bytes();
            assert_eq!(utf8_valid(s), utf8_reference(s), "U+{:04X}", c as u32);
        }
        // Surrogates, as encoded.
        for c in 0xd800u32..=0xdfff {
            let s = [0xe0 | (c >> 12) as u8, 0x80 | ((c >> 6) & 0x3f) as u8, 0x80 | (c & 0x3f) as u8];
            assert!(!utf8_valid(&s), "U+{c:04X}");
        }
    }

    #[test]
    fn utf8_every_short_sequence() {
        // All one and two byte strings, and all three byte strings that
        // start with a lead byte.
        for a in 0..=255u8 {
            assert_eq!(utf8_valid(&[a]), utf8_reference(&[a]), "{a:02x}");
            for b in 0..=255u8 {
                assert_eq!(utf8_valid(&[a, b]), utf8_reference(&[a, b]), "{a:02x} {b:02x}");
                if a >= 0xc0 {
                    for c in 0..=255u8 {
                        let s = [a, b, c];
                        assert_eq!(utf8_valid(&s), utf8_reference(&s), "{s:02x?}");
                    }
                }
            }
        }
    }

    #[test]
    fn utf8_random_bytes() {
        let interesting = [0x00, 0x41, 0x7f, 0x80, 0x8f, 0x90, 0x9f, 0xa0, 0xaf, 0xb7, 0xbe, 0xbf, 0xc0, 0xc2, 0xdf,
            0xe0, 0xed, 0xef, 0xf0, 0xf3, 0xf4, 0xf5, 0xf8, 0xfc, 0xfe, 0xff];
        let mut state = 0x2545_f491_4f6c_dd1du64;
        let mut next = |n: u64| {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (state >> 33) % n
        };
        for _ in 0..2_000_000 {
            let len = 1 + next(6) as usize;
            let s: Vec<u8> = (0..len)
                .map(|_| if next(4) == 0 { next(256) as u8 } else { interesting[next(interesting.len() as u64) as usize] })
                .collect();
            assert_eq!(utf8_valid(&s), utf8_reference(&s), "{s:02x?}");
        }
    }

    #[test]
    fn stripping_and_continuation() {
        assert_eq!(strip(b" \t a b \r\n"), (3, 6));
        assert_eq!(strip(b" \t "), (3, 3));
        assert_eq!(strip(b""), (0, 0));
        assert!(ends_escaped(b"a\\"));
        assert!(!ends_escaped(b"a\\\\"));
        assert!(ends_escaped(b"a\\\\\\"));
        assert!(!ends_escaped(b""));
        assert!(is_comment(b"  # x") && is_comment(b";") && !is_comment(b"a # x") && !is_comment(b"  "));
    }

    #[test]
    fn line_reading() {
        let read = |input: &[u8], pos| read_line(input, pos, 8).ok().flatten();
        assert_eq!(read(b"ab\r\n\0cd", 0), Some((b"ab".to_vec(), 5)));
        assert_eq!(read(b"ab\n\n", 0), Some((b"ab".to_vec(), 3)));
        assert_eq!(read(b"ab\n\n", 3), Some((Vec::new(), 4)));
        assert_eq!(read(b"ab\n\n", 4), None);
        assert_eq!(read(b"\0\n", 0), Some((Vec::new(), 1)));
        assert_eq!(read(b"\n\r\n", 0), Some((Vec::new(), 2)));
        assert_eq!(read(b"1234567", 0), Some((b"1234567".to_vec(), 7)));
        assert!(read_line(b"12345678", 0, 8).is_err());
        assert!(read_line(b"12345678\n", 0, 8).is_err());
    }

    #[test]
    fn noncharacters_are_invalid() {
        assert!(utf8_is_valid("a\u{fffe}".as_bytes()).is_none());
        assert!(utf8_is_valid("a\u{fdd0}".as_bytes()).is_none());
        assert!(utf8_is_valid("a\u{feff}\u{10fffd}".as_bytes()).is_some());
    }
}
