// SPDX-License-Identifier: LGPL-2.1-or-later
//! Unit name escaping and unescaping, ported from systemd v263's
//! `unit_name_escape()`, `unit_name_unescape()`, `unit_name_path_escape()`
//! and `unit_name_path_unescape()` in `src/basic/unit-name.c`, on byte
//! strings.
//!
//! The code sits in `verus!` and is checked by [Verus]. A plain build erases
//! the specifications and proofs. Verus proves, for all inputs:
//!
//! - nothing here panics: every index is in bounds, no arithmetic
//!   overflows, every loop ends. This includes `path_simplify()` and
//!   `path_is_normalized()` in `path.rs`;
//! - `escape()` returns exactly `escape_spec()`, `unescape()` exactly
//!   `unescape_spec()`, and both path variants their specifications, up to
//!   what `path_simplify()` and `path_is_normalized()` decide (those two
//!   have no specification beyond not panicking);
//! - `unescape(escape(x)) == x` for every `x` without a NUL byte
//!   (`lemma_roundtrip`);
//! - escaped strings consist of `[A-Za-z0-9:_.\\-]` only and never start
//!   with a dot (`lemma_escape_charset`, `lemma_escape_first`); they hold
//!   no `/` (`lemma_escape_no_slash`) and are as long as the input up to
//!   four times as long (`lemma_escape_len`);
//! - path unescaping gives back a path-escaped simplified path with one
//!   leading slash in place of its outer slashes, unless its final
//!   `path_is_normalized()` check refuses (`lemma_path_roundtrip`).
//!
//! To check: `tools/verus.sh`.
//!
//! [Verus]: https://github.com/verus-lang/verus
// Verus proves the indexing in bounds, and has no specification for
// `RangeInclusive::contains`.
#![allow(clippy::indexing_slicing, clippy::manual_range_contains)]

use crate::path;
use vstd::prelude::*;

verus! {

/// Why a string could not be escaped or unescaped.
pub enum EscapeError {
    BadEscape,
    PathNotNormalized,
    Empty,
    SlashAtEdge,
}

// ---------------------------------------------------------------------------
// Specification: what escaping means.
// ---------------------------------------------------------------------------

/// The bytes that escaping copies unchanged: `VALID_CHARS` minus `-` and
/// `\`, which `do_escape()` always escapes.
pub open spec fn passes_through_spec(c: u8) -> bool {
    (b'a' <= c <= b'z') || (b'A' <= c <= b'Z') || (b'0' <= c <= b'9') || c == b':' || c == b'_'
        || c == b'.'
}

/// The only bytes an escaped string is made of: `[A-Za-z0-9:_.\\-]`.
pub open spec fn allowed(c: u8) -> bool {
    passes_through_spec(c) || c == b'-' || c == b'\\'
}

/// The lower-case hex digit for a value below 16.
pub open spec fn hexchar_spec(n: u8) -> u8 {
    if n < 10 {
        (b'0' + n) as u8
    } else {
        (b'a' + n - 10) as u8
    }
}

/// The value of a hex digit of either case.
pub open spec fn unhexchar_spec(c: u8) -> Option<u8> {
    if b'0' <= c <= b'9' {
        Some((c - b'0') as u8)
    } else if b'a' <= c <= b'f' {
        Some((c - b'a' + 10) as u8)
    } else if b'A' <= c <= b'F' {
        Some((c - b'A' + 10) as u8)
    } else {
        None
    }
}

/// How one byte is escaped. `first` says it is the first byte of the string.
pub open spec fn escape_byte(c: u8, first: bool) -> Seq<u8> {
    if c == b'/' {
        seq![b'-']
    } else if passes_through_spec(c) && !(first && c == b'.') {
        seq![c]
    } else {
        seq![b'\\', b'x', hexchar_spec(c >> 4), hexchar_spec(c & 15)]
    }
}

/// Escaping: every byte is escaped on its own, in order.
pub open spec fn escape_spec(s: Seq<u8>, first: bool) -> Seq<u8>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        escape_byte(s[0], first) + escape_spec(s.skip(1), false)
    }
}

/// `c` in front of `r`, when there is an `r`.
pub open spec fn cons(c: u8, r: Option<Seq<u8>>) -> Option<Seq<u8>> {
    match r {
        Some(t) => Some(seq![c] + t),
        None => None,
    }
}

/// Unescaping: `-` is a slash, `\xNN` with two hex digits is the byte `NN`
/// unless that is NUL, every other byte stands for itself. `None` when a
/// backslash starts anything else.
pub open spec fn unescape_spec(e: Seq<u8>) -> Option<Seq<u8>>
    decreases e.len(),
{
    if e.len() == 0 {
        Some(Seq::empty())
    } else if e[0] == b'-' {
        cons(b'/', unescape_spec(e.skip(1)))
    } else if e[0] == b'\\' {
        if e.len() >= 4 && e[1] == b'x' && unhexchar_spec(e[2]) is Some && unhexchar_spec(
            e[3],
        ) is Some && (unhexchar_spec(e[2])->0 << 4) | unhexchar_spec(e[3])->0 != 0 {
            cons((unhexchar_spec(e[2])->0 << 4) | unhexchar_spec(e[3])->0, unescape_spec(e.skip(4)))
        } else {
            None
        }
    } else {
        cons(e[0], unescape_spec(e.skip(1)))
    }
}

/// A C string: no NUL byte. `\x00` is the one escape unescaping refuses.
pub open spec fn no_nul(s: Seq<u8>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> s[i] != 0
}

/// `delete_trailing_chars(p, "/")`.
pub open spec fn trim_end(p: Seq<u8>) -> Seq<u8>
    decreases p.len(),
{
    if p.len() > 0 && p.last() == b'/' {
        trim_end(p.drop_last())
    } else {
        p
    }
}

/// `skip_leading_chars(p, "/")`.
pub open spec fn trim_start(p: Seq<u8>) -> Seq<u8>
    decreases p.len(),
{
    if p.len() > 0 && p[0] == b'/' {
        trim_start(p.skip(1))
    } else {
        p
    }
}

/// Path escaping of an already simplified path: the empty string and the
/// root are `-`, anything else is escaped without its outer slashes.
pub open spec fn path_escape_spec(p: Seq<u8>) -> Seq<u8> {
    if p.len() == 0 || p == seq![b'/'] {
        seq![b'-']
    } else {
        escape_spec(trim_start(trim_end(p)), true)
    }
}

/// Path unescaping, up to its final `path_is_normalized()` check: `-` is the
/// root, anything else is unescaped and gets a slash in front, unless it is
/// empty or would start or end with a slash.
pub open spec fn path_unescape_spec(e: Seq<u8>) -> Option<Seq<u8>> {
    if e.len() == 0 {
        None
    } else if e == seq![b'-'] {
        Some(seq![b'/'])
    } else {
        match unescape_spec(e) {
            None => None,
            Some(w) => if w.len() > 0 && (w[0] == b'/' || w.last() == b'/') {
                None
            } else {
                Some(seq![b'/'] + w)
            },
        }
    }
}

// ---------------------------------------------------------------------------
// Theorems about the specification.
// ---------------------------------------------------------------------------

proof fn lemma_nibbles(c: u8)
    ensures
        c >> 4 < 16,
        c & 15 < 16,
        ((c >> 4) << 4) | (c & 15) == c,
{
    assert(c >> 4 < 16) by (bit_vector);
    assert(c & 15 < 16) by (bit_vector);
    assert(((c >> 4) << 4) | (c & 15) == c) by (bit_vector);
}

/// Unescaping undoes escaping: `unescape(escape(x)) == x` for every string
/// without NUL.
pub proof fn lemma_roundtrip(s: Seq<u8>, first: bool)
    requires
        no_nul(s),
    ensures
        unescape_spec(escape_spec(s, first)) == Some(s),
    decreases s.len(),
{
    if s.len() == 0 {
        assert(unescape_spec(escape_spec(s, first)).unwrap() =~= s);
    } else {
        let c = s[0];
        let b = escape_byte(c, first);
        let rest = escape_spec(s.skip(1), false);
        let e = b + rest;
        assert(e == escape_spec(s, first));
        lemma_roundtrip(s.skip(1), false);
        lemma_nibbles(c);
        assert(seq![c] + s.skip(1) =~= s);
        if c == b'/' || (passes_through_spec(c) && !(first && c == b'.')) {
            assert(e.skip(1) =~= rest);
        } else {
            assert(unhexchar_spec(hexchar_spec(c >> 4)) == Some(c >> 4));
            assert(unhexchar_spec(hexchar_spec(c & 15)) == Some(c & 15));
            assert(e.len() >= 4 && e[0] == b'\\' && e[1] == b'x');
            assert(e[2] == hexchar_spec(c >> 4) && e[3] == hexchar_spec(c & 15));
            assert(e.skip(4) =~= rest);
        }
    }
}

/// Escaped strings only use `[A-Za-z0-9:_.\\-]`.
pub proof fn lemma_escape_charset(s: Seq<u8>, first: bool)
    ensures
        forall|j: int| 0 <= j < escape_spec(s, first).len() ==> allowed(#[trigger] escape_spec(s, first)[j]),
    decreases s.len(),
{
    if s.len() > 0 {
        let c = s[0];
        let b = escape_byte(c, first);
        let rest = escape_spec(s.skip(1), false);
        lemma_escape_charset(s.skip(1), false);
        lemma_nibbles(c);
        assert forall|j: int| 0 <= j < (b + rest).len() implies allowed(#[trigger] (b + rest)[j]) by {
            if j < b.len() {
                assert(allowed(b[j]));
            } else {
                assert((b + rest)[j] == rest[j - b.len()]);
            }
        }
    }
}

/// An escaped string holds no slash, so it is one file name.
pub proof fn lemma_escape_no_slash(s: Seq<u8>, first: bool)
    ensures
        forall|j: int| 0 <= j < escape_spec(s, first).len() ==> #[trigger] escape_spec(s, first)[j] != b'/',
{
    lemma_escape_charset(s, first);
    assert forall|j: int| 0 <= j < escape_spec(s, first).len() implies #[trigger] escape_spec(s, first)[j]
        != b'/' by {
        assert(allowed(escape_spec(s, first)[j]));
    }
}

/// Escaping never shortens a string and makes it at most four times as
/// long.
pub proof fn lemma_escape_len(s: Seq<u8>, first: bool)
    ensures
        s.len() <= escape_spec(s, first).len() <= 4 * s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_escape_len(s.skip(1), false);
    }
}

/// An escaped string never starts with a dot, and starts with `-` only when
/// the input starts with a slash.
pub proof fn lemma_escape_first(s: Seq<u8>)
    requires
        s.len() > 0,
    ensures
        escape_spec(s, true).len() > 0,
        escape_spec(s, true)[0] != b'.',
        escape_spec(s, true)[0] == b'-' <==> s[0] == b'/',
{
    let b = escape_byte(s[0], true);
    assert(escape_spec(s, true)[0] == b[0]);
}

proof fn lemma_trim_end(p: Seq<u8>)
    ensures
        trim_end(p).len() <= p.len(),
        trim_end(p) == p.subrange(0, trim_end(p).len() as int),
        trim_end(p).len() > 0 ==> trim_end(p).last() != b'/',
    decreases p.len(),
{
    if p.len() > 0 && p.last() == b'/' {
        lemma_trim_end(p.drop_last());
        let t = trim_end(p);
        assert(t =~= p.subrange(0, t.len() as int));
    } else {
        assert(p =~= p.subrange(0, p.len() as int));
    }
}

proof fn lemma_trim_start(p: Seq<u8>)
    ensures
        trim_start(p).len() <= p.len(),
        trim_start(p) == p.subrange(p.len() - trim_start(p).len(), p.len() as int),
        trim_start(p).len() > 0 ==> trim_start(p)[0] != b'/',
    decreases p.len(),
{
    if p.len() > 0 && p[0] == b'/' {
        lemma_trim_start(p.skip(1));
        let t = trim_start(p);
        assert(t =~= p.subrange(p.len() - t.len(), p.len() as int));
    } else {
        assert(p =~= p.subrange(0, p.len() as int));
    }
}

/// Path unescaping undoes path escaping of a simplified path, except for
/// the outer slashes, which are dropped and replaced by one leading slash.
/// This is up to `path_unescape()`'s `path_is_normalized()` check, which
/// can still refuse the result (a relative path of `PATH_MAX - 1` bytes
/// grows to `PATH_MAX` with its new leading slash).
pub proof fn lemma_path_roundtrip(p: Seq<u8>)
    requires
        no_nul(p),
    ensures
        path_unescape_spec(path_escape_spec(p)) == if p.len() == 0 || p == seq![b'/'] {
            Some(seq![b'/'])
        } else if trim_start(trim_end(p)).len() == 0 {
            // Only slashes. Not reachable from `path_escape()`: such a path
            // simplifies to the root.
            None
        } else {
            Some(seq![b'/'] + trim_start(trim_end(p)))
        },
{
    if !(p.len() == 0 || p == seq![b'/']) {
        let t0 = trim_end(p);
        let t = trim_start(t0);
        lemma_trim_end(p);
        lemma_trim_start(t0);
        lemma_roundtrip(t, true);
        if t.len() > 0 {
            lemma_escape_first(t);
            assert(t.last() == t0.last());
        }
    }
}

// ---------------------------------------------------------------------------
// The code.
// ---------------------------------------------------------------------------

fn passes_through(c: u8) -> (r: bool)
    ensures
        r == passes_through_spec(c),
{
    (b'a' <= c && c <= b'z') || (b'A' <= c && c <= b'Z') || (b'0' <= c && c <= b'9')
        || c == b':' || c == b'_' || c == b'.'
}

/// `hexchar()` for a value below 16.
// port: src/basic/hexdecoct.c hexchar tested=escape_differential
pub(crate) fn hexchar(n: u8) -> (r: u8)
    requires
        n < 16,
    ensures
        r == hexchar_spec(n),
{
    if n < 10 {
        b'0' + n
    } else {
        b'a' + (n - 10)
    }
}

/// `unhexchar()`.
// port: src/basic/hexdecoct.c unhexchar tested=escape_differential
fn unhexchar(c: u8) -> (r: Option<u8>)
    ensures
        r == unhexchar_spec(c),
{
    if b'0' <= c && c <= b'9' {
        Some(c - b'0')
    } else if b'a' <= c && c <= b'f' {
        Some(c - b'a' + 10)
    } else if b'A' <= c && c <= b'F' {
        Some(c - b'A' + 10)
    } else {
        None
    }
}

/// `unit_name_escape()`: `/` becomes `-`, a leading `.` and everything
/// outside `[A-Za-z0-9:_.]` becomes `\xNN`.
// port: src/basic/unit-name.c unit_name_escape tested=escape_differential
// port: src/basic/unit-name.c do_escape tested=escape_differential
// port: src/basic/unit-name.c do_escape_char tested=escape_differential
pub fn escape(input: &[u8]) -> (out: Vec<u8>)
    ensures
        out@ == escape_spec(input@, true),
        forall|j: int| 0 <= j < out.len() ==> allowed(#[trigger] out[j]),
{
    let mut out = Vec::new();
    let mut i = 0;
    assert(input@.skip(0) =~= input@);
    while i < input.len()
        invariant
            i <= input.len(),
            out@ + escape_spec(input@.skip(i as int), i == 0) == escape_spec(input@, true),
        decreases input.len() - i,
    {
        let c = input[i];
        proof {
            let s = input@.skip(i as int);
            let b = escape_byte(c, i == 0);
            let rest = escape_spec(input@.skip(i + 1), false);
            lemma_nibbles(c);
            assert(s[0] == c);
            assert(s.skip(1) =~= input@.skip(i + 1));
            assert((out@ + b) + rest =~= out@ + (b + rest));
        }
        let ghost before = out@;
        if c == b'/' {
            out.push(b'-');
        } else if passes_through(c) && !(i == 0 && c == b'.') {
            out.push(c);
        } else {
            out.push(b'\\');
            out.push(b'x');
            out.push(hexchar(c >> 4));
            out.push(hexchar(c & 15));
        }
        assert(out@ =~= before + escape_byte(c, i == 0));
        i += 1;
    }
    proof {
        assert(out@ + Seq::<u8>::empty() =~= out@);
        lemma_escape_charset(input@, true);
    }
    out
}

/// `unit_name_unescape()`: `-` becomes `/`, `\xNN` becomes that byte.
// port: src/basic/unit-name.c unit_name_unescape tested=escape_differential
pub fn unescape(input: &[u8]) -> (r: Result<Vec<u8>, EscapeError>)
    ensures
        match r {
            Ok(v) => unescape_spec(input@) == Some(v@),
            Err(e) => unescape_spec(input@) is None && e is BadEscape,
        },
{
    let mut out: Vec<u8> = Vec::new();
    let mut i = 0;
    assert(input@.skip(0) =~= input@);
    assert(forall|t: Seq<u8>| Seq::<u8>::empty() + t =~= t);
    while i < input.len()
        invariant
            i <= input.len(),
            unescape_spec(input@) == match unescape_spec(input@.skip(i as int)) {
                Some(t) => Some(out@ + t),
                None => None,
            },
        decreases input.len() - i,
    {
        let c = input[i];
        let ghost before = out@;
        proof {
            let s = input@.skip(i as int);
            assert(s[0] == c);
            assert(s.skip(1) =~= input@.skip(i + 1));
            if s.len() >= 4 {
                assert(s[1] == input[i + 1] && s[2] == input[i + 2] && s[3] == input[i + 3]);
                assert(s.skip(4) =~= input@.skip(i + 4));
            }
            assert(forall|x: u8, t: Seq<u8>| #![auto] before + (seq![x] + t) =~= before.push(x) + t);
        }
        if c == b'-' {
            out.push(b'/');
            i += 1;
        } else if c == b'\\' {
            if input.len() - i < 4 || input[i + 1] != b'x' {
                return Err(EscapeError::BadEscape);
            }
            let a = match unhexchar(input[i + 2]) {
                Some(a) => a,
                None => return Err(EscapeError::BadEscape),
            };
            let b = match unhexchar(input[i + 3]) {
                Some(b) => b,
                None => return Err(EscapeError::BadEscape),
            };
            let byte = (a << 4) | b;
            if byte == 0 {
                return Err(EscapeError::BadEscape);
            }
            out.push(byte);
            i += 4;
        } else {
            out.push(c);
            i += 1;
        }
    }
    assert(out@ + Seq::<u8>::empty() =~= out@);
    Ok(out)
}

/// `unit_name_path_escape()`: simplify the path, then escape it without its
/// leading and trailing slashes. The root directory and the empty string
/// both become `-`.
// port: src/basic/unit-name.c unit_name_path_escape tested=escape_differential
pub fn path_escape(input: &[u8]) -> (r: Result<Vec<u8>, EscapeError>)
    ensures
        match r {
            Ok(e) => forall|j: int| 0 <= j < e.len() ==> allowed(#[trigger] e[j]),
            Err(e) => e is PathNotNormalized,
        },
{
    let p = path::simplify(input);
    path_escape_simplified(p.as_slice())
}

/// The part of `unit_name_path_escape()` after `path_simplify()`.
pub fn path_escape_simplified(p: &[u8]) -> (r: Result<Vec<u8>, EscapeError>)
    ensures
        match r {
            Ok(e) => {
                &&& e@ == path_escape_spec(p@)
                &&& forall|j: int| 0 <= j < e.len() ==> allowed(#[trigger] e[j])
            },
            Err(e) => e is PathNotNormalized,
        },
{
    if p.is_empty() || (p.len() == 1 && p[0] == b'/') {
        let out = vec![b'-'];
        assert(p.len() == 1 ==> p@ =~= seq![b'/']);
        assert(out@ =~= seq![b'-']);
        return Ok(out);
    }
    assert(p@ != seq![b'/']) by {
        if p@ == seq![b'/'] {
            assert(p@.len() == 1 && p@[0] == b'/');
        }
    }
    if !path::is_normalized(p) {
        return Err(EscapeError::PathNotNormalized);
    }
    // Truncate trailing slashes and skip leading slashes
    let mut end = p.len();
    assert(p@.subrange(0, end as int) =~= p@);
    while end > 0 && p[end - 1] == b'/'
        invariant
            end <= p.len(),
            trim_end(p@) == trim_end(p@.subrange(0, end as int)),
        decreases end,
    {
        assert(p@.subrange(0, end as int).drop_last() =~= p@.subrange(0, end - 1));
        end -= 1;
    }
    let mut start = 0;
    while start < end && p[start] == b'/'
        invariant
            start <= end <= p.len(),
            trim_start(p@.subrange(0, end as int)) == trim_start(p@.subrange(start as int, end as int)),
        decreases end - start,
    {
        assert(p@.subrange(start as int, end as int).skip(1) =~= p@.subrange(start + 1, end as int));
        start += 1;
    }
    Ok(escape(vstd::slice::slice_subrange(p, start, end)))
}

/// `unit_name_path_unescape()`. The result always starts with `/`.
// port: src/basic/unit-name.c unit_name_path_unescape tested=escape_differential
pub fn path_unescape(input: &[u8]) -> (r: Result<Vec<u8>, EscapeError>)
    ensures
        match r {
            Ok(q) => path_unescape_spec(input@) == Some(q@),
            Err(e) => e is PathNotNormalized || path_unescape_spec(input@) is None,
        },
{
    if input.is_empty() {
        return Err(EscapeError::Empty);
    }
    if input.len() == 1 && input[0] == b'-' {
        let out = vec![b'/'];
        assert(input@ =~= seq![b'-']);
        assert(out@ =~= seq![b'/']);
        return Ok(out);
    }
    assert(input@ != seq![b'-']) by {
        if input@ == seq![b'-'] {
            assert(input@.len() == 1 && input@[0] == b'-');
        }
    }
    let w = unescape(input)?;
    // Don't accept trailing or leading slashes
    if !w.is_empty() && (w[0] == b'/' || w[w.len() - 1] == b'/') {
        return Err(EscapeError::SlashAtEdge);
    }
    // Prefix a slash again
    let mut s = vec![b'/'];
    assert(s@ =~= seq![b'/'] + w@.subrange(0, 0));
    let mut i = 0;
    while i < w.len()
        invariant
            i <= w.len(),
            s@ == seq![b'/'] + w@.subrange(0, i as int),
        decreases w.len() - i,
    {
        s.push(w[i]);
        i += 1;
        assert(s@ =~= seq![b'/'] + w@.subrange(0, i as int));
    }
    assert(w@.subrange(0, i as int) =~= w@);
    if !path::is_normalized(s.as_slice()) {
        return Err(EscapeError::PathNotNormalized);
    }
    Ok(s)
}

} // verus!
