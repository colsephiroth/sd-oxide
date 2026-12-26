// SPDX-License-Identifier: LGPL-2.1-or-later
//! JSON text: the tokenizer, the parser and the formatter of systemd
//! v263's `src/libsystemd/sd-json/sd-json.c`, on a value type of its own
//! ([`Variant`]). This is the text layer of sd-json only: no
//! `sd_json_variant` object, no reference counts, no source positions kept
//! in the values, no sensitive marking, and no entry point of
//! `libsystemd.so.0` yet.
//!
//! All of it sits in `verus!` and is checked by [Verus]. Verus proves,
//! for all inputs:
//!
//! - nothing here panics: every index is in bounds, no arithmetic
//!   overflows, every loop ends. The parser and the formatter keep their
//!   own stacks and do not call themselves for what is nested;
//! - a string, a number or a token that is accepted ends after where it
//!   started and within the input, so the parser's loop moves forward;
//! - a value that [`parse`] returns is `valid()`: every string in it is
//!   UTF-8 without a NUL, every object is pairs of a string and a value
//!   with no key twice, and every real lies between the largest `double`
//!   and its negative, so it is no NaN and not infinite;
//! - no more than [`DEPTH_MAX`] arrays and objects are nested in it, and
//!   it is an object or an array where the flags ask for one;
//! - the errors of [`parse`] are `EINVAL`, `ELNRNG`, `ENODATA`,
//!   `ENOTUNIQ` and `EUCLEAN`, `ENODATA` exactly for an empty text;
//!   [`Variant::new_object`] returns `ENOTUNIQ` exactly for keys that
//!   are strings and not all different;
//! - [`format_string`] writes no byte below 0x20 and leaves what was
//!   written before alone, so a string is one line of text without a raw
//!   control character but DEL, which upstream writes raw too; and
//!   [`format`] without `FORMAT_PRETTY` and `FORMAT_SEQ` writes one line;
//! - an integer that [`scan_number`] returns was accumulated without
//!   overflow; where upstream's check finds one, the number is a real.
//!
//! Floating point is inside too, but Verus only knows that it does not
//! panic. It has no value for a sum or a product, so nothing is proved
//! about what [`real_value`] returns; a comparison it takes at its word,
//! which is what "between" above rests on. The digits of a real come from
//! `format!`, of whose text Verus knows nothing, so "one line" above is
//! proved for a value without a real in it.
//!
//! Not proved: that [`format`] writes text that [`parse`] reads back as
//! the same value, which is not true of upstream: a DEL in a string is
//! written raw and refused when read, and a real can come back a few
//! units in the last place off (`docs/upstream-issues.md`, entries 40 and
//! 41). Nor how much stack it takes to drop a value, a call for each
//! level; a test below drops the deepest one. All of it is compared with
//! v263 by `crates/libsystemd/tests/json_differential.rs`.
//!
//! The input is bytes without a NUL, as a C string has them; [`parse`]
//! stops at the first NUL like the C code it follows.
//!
//! To check: `tools/verus.sh`.
//!
//! [Verus]: https://github.com/verus-lang/verus
#![allow(
    clippy::indexing_slicing,
    clippy::byte_char_slices,
    clippy::len_zero,
    clippy::redundant_as_str,
    clippy::manual_range_contains,
    clippy::collapsible_else_if,
    clippy::collapsible_if,
    clippy::needless_return,
    clippy::manual_is_ascii_check,
    clippy::assign_op_pattern,
    clippy::question_mark
)]

use crate::ascii::{is_ws, starts_with};
use crate::byte_order::all_distinct;
use crate::byte_order::compare;
#[cfg(verus_keep_ghost)]
use crate::byte_order::{contents, distinct};
use crate::bytes::bytes_eq;
use crate::bytes::to_vec;
use crate::hex::hexmem;
use crate::hex::{hexchar, unhexchar};
use crate::id128;
use core::cmp::Ordering;
#[cfg(verus_keep_ghost)]
use crate::utf8::{lemma_utf8_no_nul, utf8_valid_spec};
use crate::utf8::{char_len, push_utf8, utf8_valid};
use vstd::prelude::*;
use vstd::slice::slice_subrange;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::cmp::le_ensures;

verus! {

/// `EINVAL`
pub const EINVAL: i32 = 22;

/// `ENOEXEC`: formatting is switched off.
pub const ENOEXEC: i32 = 8;

/// `ELNRNG`: nested too deeply.
pub const ELNRNG: i32 = 48;

/// `ENODATA`: no input at all.
pub const ENODATA: i32 = 61;

/// `ENOTUNIQ`: an object has a key twice.
pub const ENOTUNIQ: i32 = 76;

/// `EUCLEAN`: a string is not valid UTF-8.
pub const EUCLEAN: i32 = 117;

/// `DEPTH_MAX`
pub const DEPTH_MAX: usize = 2048;

/// The byte at `i`, and 0 after the end: what C code reads from a string.
pub open spec fn at_spec(s: Seq<u8>, i: int) -> u8 {
    if 0 <= i < s.len() {
        s[i]
    } else {
        0
    }
}

pub fn byte_at(s: &[u8], i: usize) -> (b: u8)
    ensures
        b == at_spec(s@, i as int),
        b != 0 ==> i < s.len(),
{
    if i < s.len() {
        s[i]
    } else {
        0
    }
}

pub fn is_digit(c: u8) -> (r: bool)
    ensures
        r == (b'0' <= c <= b'9'),
        r ==> c != 0,
{
    b'0' <= c && c <= b'9'
}

/// `unhex_ucs2()`: four hex digits at `i`, as a number that is not 0.
// port: src/libsystemd/sd-json/sd-json.c unhex_ucs2 tested=json_differential
pub fn unhex_ucs2(s: &[u8], i: usize) -> (r: Option<u16>)
    requires
        i <= s.len(),
    ensures
        r.is_some() ==> i + 4 <= s.len(),
        r.is_some() ==> r.unwrap() != 0,
{
    let a = match unhexchar(byte_at(s, i)) {
        Some(a) => a,
        None => return None,
    };
    let b = match unhexchar(byte_at(s, i + 1)) {
        Some(b) => b,
        None => return None,
    };
    let c = match unhexchar(byte_at(s, i + 2)) {
        Some(c) => c,
        None => return None,
    };
    let d = match unhexchar(byte_at(s, i + 3)) {
        Some(d) => d,
        None => return None,
    };
    let x: u16 = (a as u16) * 4096 + (b as u16) * 256 + (c as u16) * 16 + (d as u16);
    if x == 0 {
        None
    } else {
        Some(x)
    }
}

/// `json_parse_string()`: the string that starts with the quote at
/// `start`, unescaped, and where it ends. Raw characters must be valid
/// UTF-8 one by one; an escaped surrogate needs its partner.
// port: src/libsystemd/sd-json/sd-json.c json_parse_string tested=json_differential
pub fn parse_string(s: &[u8], start: usize) -> (r: Result<(Vec<u8>, usize), i32>)
    requires
        start <= s.len(),
    ensures
        match r {
            Ok((_, end)) => start < end <= s.len(),
            Err(e) => e == EINVAL,
        },
{
    if byte_at(s, start) != b'"' {
        return Err(EINVAL);
    }
    let mut out: Vec<u8> = Vec::new();
    let mut c = start + 1;
    loop
        invariant
            start < c <= s.len(),
        decreases s.len() - c,
    {
        let b = byte_at(s, c);
        // The end, a control character, or DEL.
        if b < 0x20 || b == 0x7f {
            return Err(EINVAL);
        }
        if b == b'"' {
            return Ok((out, c + 1));
        }
        if b == b'\\' {
            c = c + 1;
            let e = byte_at(s, c);
            if e == b'u' {
                let x = match unhex_ucs2(s, c + 1) {
                    Some(x) => x,
                    None => return Err(EINVAL),
                };
                c = c + 5;
                if !(0xd800 <= x && x <= 0xdfff) {
                    push_utf8(&mut out, x as u32);
                } else if x >= 0xdc00 {
                    // A trailing surrogate first.
                    return Err(EINVAL);
                } else {
                    if byte_at(s, c) != b'\\' {
                        return Err(EINVAL);
                    }
                    if byte_at(s, c + 1) != b'u' {
                        return Err(EINVAL);
                    }
                    let y = match unhex_ucs2(s, c + 2) {
                        Some(y) => y,
                        None => return Err(EINVAL),
                    };
                    c = c + 6;
                    if !(0xdc00 <= y && y <= 0xdfff) {
                        return Err(EINVAL);
                    }
                    // utf16_surrogate_pair_to_unichar()
                    let g: u32 = 0x10000 + ((x - 0xd800) as u32) * 0x400 + ((y - 0xdc00) as u32);
                    push_utf8(&mut out, g);
                }
                continue;
            }
            let ch: u8 = if e == b'"' || e == b'\\' || e == b'/' {
                e
            } else if e == b'b' {
                0x08
            } else if e == b'f' {
                0x0c
            } else if e == b'n' {
                b'\n'
            } else if e == b'r' {
                b'\r'
            } else if e == b't' {
                b'\t'
            } else {
                return Err(EINVAL);
            };
            out.push(ch);
            c = c + 1;
            continue;
        }
        let len = char_len(s, c);
        if len == 0 {
            return Err(EINVAL);
        }
        let mut k = 0;
        while k < len
            invariant
                k <= len,
                c + len <= s.len(),
            decreases len - k,
        {
            out.push(s[c + k]);
            k += 1;
        }
        c = c + len;
    }
}

/// `json_format_string()` without colors: `q` between quotes, with the
/// quote, the backslash and everything below 0x20 escaped.
// port: src/libsystemd/sd-json/sd-json.c json_format_string partial
pub fn format_string(out: &mut Vec<u8>, q: &[u8])
    ensures
        final(out).len() >= old(out).len() + q.len() + 2,
        forall|k: int| 0 <= k < old(out).len() ==> #[trigger] final(out)[k] == old(out)[k],
        forall|k: int| old(out).len() <= k < final(out).len() ==> #[trigger] final(out)[k] >= 0x20,
{
    let ghost before = out@;
    out.push(b'"');
    let mut i = 0;
    while i < q.len()
        invariant
            i <= q.len(),
            out.len() >= before.len() + i + 1,
            forall|k: int| 0 <= k < before.len() ==> #[trigger] out[k] == before[k],
            forall|k: int| before.len() <= k < out.len() ==> #[trigger] out[k] >= 0x20,
        decreases q.len() - i,
    {
        let c = q[i];
        if c == b'"' {
            out.push(b'\\');
            out.push(b'"');
        } else if c == b'\\' {
            out.push(b'\\');
            out.push(b'\\');
        } else if c == 0x08 {
            out.push(b'\\');
            out.push(b'b');
        } else if c == 0x0c {
            out.push(b'\\');
            out.push(b'f');
        } else if c == b'\n' {
            out.push(b'\\');
            out.push(b'n');
        } else if c == b'\r' {
            out.push(b'\\');
            out.push(b'r');
        } else if c == b'\t' {
            out.push(b'\\');
            out.push(b't');
        } else if c < 0x20 {
            // "\u%04x"
            out.push(b'\\');
            out.push(b'u');
            out.push(b'0');
            out.push(b'0');
            out.push(hexchar(c / 16));
            out.push(hexchar(c % 16));
        } else {
            out.push(c);
        }
        i += 1;
    }
    out.push(b'"');
}

/// What kind of number [`scan_number`] found. A real carries no value
/// here: [`real_value`] computes it from the same bytes.
pub enum Number {
    Integer(i64),
    Unsigned(u64),
    Real,
}

/// `json_parse_number()`, but for the value of a real: the number at
/// `start` and where it ends. An integer too large for its type is a
/// real, as upstream has it.
// port: src/libsystemd/sd-json/sd-json.c json_parse_number tested=json_differential
pub fn scan_number(s: &[u8], start: usize) -> (r: Result<(Number, usize), i32>)
    requires
        start <= s.len(),
    ensures
        match r {
            Ok((_, end)) => start < end <= s.len(),
            Err(e) => e == EINVAL,
        },
{
    let mut c = start;
    let mut negative = false;
    let mut is_real = false;
    let mut i: i64 = 0;
    let mut u: u64 = 0;
    if byte_at(s, c) == b'-' {
        negative = true;
        c = c + 1;
    }
    if byte_at(s, c) == b'0' {
        c = c + 1;
    } else {
        let first = byte_at(s, c);
        if !(b'1' <= first && first <= b'9') {
            return Err(EINVAL);
        }
        while is_digit(byte_at(s, c))
            invariant
                start <= c <= s.len(),
                c > start || b'1' <= at_spec(s@, c as int) <= b'9',
                i <= 0,
            decreases s.len() - c,
        {
            let d = byte_at(s, c) - b'0';
            if !is_real {
                if negative {
                    // INT64_MIN / 10
                    if i < -922337203685477580 {
                        is_real = true;
                    } else {
                        let t: i64 = 10 * i;
                        if t < i64::MIN + (d as i64) {
                            is_real = true;
                        } else {
                            i = t - (d as i64);
                        }
                    }
                } else {
                    // UINT64_MAX / 10
                    if u > 1844674407370955161 {
                        is_real = true;
                    } else {
                        let t: u64 = 10 * u;
                        if t > u64::MAX - (d as u64) {
                            is_real = true;
                        } else {
                            u = t + (d as u64);
                        }
                    }
                }
            }
            c = c + 1;
        }
    }
    if byte_at(s, c) == b'.' {
        is_real = true;
        c = c + 1;
        if !is_digit(byte_at(s, c)) {
            return Err(EINVAL);
        }
        while is_digit(byte_at(s, c))
            invariant
                start < c <= s.len(),
            decreases s.len() - c,
        {
            c = c + 1;
        }
    }
    let e = byte_at(s, c);
    if e == b'e' || e == b'E' {
        is_real = true;
        c = c + 1;
        let sign = byte_at(s, c);
        if sign == b'-' || sign == b'+' {
            c = c + 1;
        }
        if !is_digit(byte_at(s, c)) {
            return Err(EINVAL);
        }
        while is_digit(byte_at(s, c))
            invariant
                start < c <= s.len(),
            decreases s.len() - c,
        {
            c = c + 1;
        }
    }
    if is_real {
        Ok((Number::Real, c))
    } else if negative {
        Ok((Number::Integer(i), c))
    } else {
        Ok((Number::Unsigned(u), c))
    }
}

/// An unsigned counter of C: one more, and 0 after the largest.
pub fn wrap_inc(x: u32) -> (r: u32) {
    if x == u32::MAX {
        0
    } else {
        x + 1
    }
}

/// Where the tokenizer is: a byte offset, upstream's two states, and the
/// line and column after the last token, both counted from 1. A column is
/// a character, not a byte.
pub struct Lexer {
    pub pos: usize,
    /// `STATE_VALUE_POST`: a value has just ended.
    pub post: bool,
    pub line: u32,
    pub column: u32,
}

/// `inc_lines_columns()` over `s[from..to]`. A byte that is not the start
/// of a valid character counts as one.
// port: src/libsystemd/sd-json/sd-json.c inc_lines_columns tested=json_differential
pub fn inc_lines_columns(lx: &mut Lexer, s: &[u8], from: usize, to: usize)
    requires
        from <= to <= s.len(),
    ensures
        final(lx).pos == old(lx).pos,
        final(lx).post == old(lx).post,
{
    let mut i = from;
    while i < to
        invariant
            from <= i <= to <= s.len(),
            lx.pos == old(lx).pos,
            lx.post == old(lx).post,
        decreases to - i,
    {
        let b = s[i];
        if b == b'\n' {
            lx.line = wrap_inc(lx.line);
            lx.column = 1;
            i += 1;
        } else if b < 127 {
            lx.column = wrap_inc(lx.column);
            i += 1;
        } else {
            let mut w = char_len(s, i);
            if w == 0 {
                w = 1;
            } else if w > to - i {
                w = to - i;
            }
            lx.column = wrap_inc(lx.column);
            i += w;
        }
    }
}

/// What [`tokenize`] found. A real is the range of its bytes.
pub enum Token {
    End,
    ObjectOpen,
    ObjectClose,
    ArrayOpen,
    ArrayClose,
    Colon,
    Comma,
    String(Vec<u8>),
    Real(usize, usize),
    Integer(i64),
    Unsigned(u64),
    Boolean(bool),
    Null,
}

/// `json_tokenize()`: the next token, and the line and column it starts
/// at. On an error the position is the one after the white space before
/// what could not be read.
// port: src/libsystemd/sd-json/sd-json.c json_tokenize tested=json_differential
pub fn tokenize(s: &[u8], lx: &mut Lexer) -> (r: Result<(Token, u32, u32), i32>)
    requires
        old(lx).pos <= s.len(),
    ensures
        old(lx).pos <= final(lx).pos <= s.len(),
        match r {
            Ok((Token::End, _, _)) => true,
            Ok((Token::Real(a, b), _, _)) => a < b <= s.len() && old(lx).pos < final(lx).pos,
            Ok(_) => old(lx).pos < final(lx).pos,
            Err(e) => e == EINVAL,
        },
{
    // Skip over the whitespace.
    let mut c = lx.pos;
    while c < s.len() && is_ws(s[c])
        invariant
            lx.pos <= c <= s.len(),
        decreases s.len() - c,
    {
        c += 1;
    }
    let begin = lx.pos;
    inc_lines_columns(lx, s, begin, c);
    lx.pos = c;
    let start = c;
    let (line, column) = (lx.line, lx.column);
    let b = byte_at(s, c);
    if b == 0 {
        return Ok((Token::End, line, column));
    }
    let token: Token;
    let end: usize;
    let post: bool;
    if !lx.post {
        if b == b'{' {
            token = Token::ObjectOpen;
            end = c + 1;
            post = false;
        } else if b == b'}' {
            token = Token::ObjectClose;
            end = c + 1;
            post = true;
        } else if b == b'[' {
            token = Token::ArrayOpen;
            end = c + 1;
            post = false;
        } else if b == b']' {
            token = Token::ArrayClose;
            end = c + 1;
            post = true;
        } else if b == b'"' {
            match parse_string(s, c) {
                Ok((string, e)) => {
                    token = Token::String(string);
                    end = e;
                    post = true;
                },
                Err(e) => return Err(e),
            }
        } else if b == b'-' || is_digit(b) {
            match scan_number(s, c) {
                Ok((n, e)) => {
                    token = match n {
                        Number::Integer(i) => Token::Integer(i),
                        Number::Unsigned(u) => Token::Unsigned(u),
                        Number::Real => Token::Real(c, e),
                    };
                    end = e;
                    post = true;
                },
                Err(e) => return Err(e),
            }
        } else if starts_with(s, c, b"true".as_slice()) {
            token = Token::Boolean(true);
            end = c + 4;
            post = true;
        } else if starts_with(s, c, b"false".as_slice()) {
            token = Token::Boolean(false);
            end = c + 5;
            post = true;
        } else if starts_with(s, c, b"null".as_slice()) {
            token = Token::Null;
            end = c + 4;
            post = true;
        } else {
            return Err(EINVAL);
        }
    } else {
        if b == b':' {
            token = Token::Colon;
            end = c + 1;
            post = false;
        } else if b == b',' {
            token = Token::Comma;
            end = c + 1;
            post = false;
        } else if b == b'}' {
            token = Token::ObjectClose;
            end = c + 1;
            post = true;
        } else if b == b']' {
            token = Token::ArrayClose;
            end = c + 1;
            post = true;
        } else {
            return Err(EINVAL);
        }
    }
    inc_lines_columns(lx, s, start, end);
    lx.pos = end;
    lx.post = post;
    Ok((token, line, column))
}

/// A JSON value. An object is its keys and values in turn, in the order
/// of the text. What a value that [`parse`] returns holds is said by
/// `valid()`.
#[verifier::external_derive]
#[derive(Clone, Debug, PartialEq)]
pub enum Variant {
    Null,
    Boolean(bool),
    Integer(i64),
    Unsigned(u64),
    Real(f64),
    String(Vec<u8>),
    Array(Vec<Variant>),
    Object(Vec<Variant>),
}

/// `d` lies between the largest `double` and its negative, as the
/// comparisons of the machine say. No NaN does, since every comparison
/// with one is false, and no infinity.
pub open spec fn finite(d: f64) -> bool {
    &&& le_ensures::<f64>(-1.7976931348623157e308f64, d, true)
    &&& le_ensures::<f64>(d, 1.7976931348623157e308f64, true)
}

pub open spec fn has_no_nul(s: Seq<u8>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] != 0
}

/// The bytes of a string, and nothing for another value.
pub open spec fn text(v: Variant) -> Seq<u8> {
    match v {
        Variant::String(s) => s@,
        _ => Seq::empty(),
    }
}

/// Every other element, from the first on: the keys of an object.
pub open spec fn keys(e: Seq<Variant>) -> Seq<Variant> {
    Seq::new(e.len() / 2, |i: int| e[2 * i])
}

pub open spec fn all_strings(e: Seq<Variant>) -> bool {
    forall|i: int| 0 <= i < e.len() ==> #[trigger] e[i] is String
}

pub open spec fn texts(e: Seq<Variant>) -> Seq<Seq<u8>> {
    Seq::new(e.len(), |i: int| text(e[i]))
}

/// The elements of an object: as many values as keys, and the keys are
/// strings and all different.
pub open spec fn pairs_ok(e: Seq<Variant>) -> bool {
    &&& e.len() % 2 == 0
    &&& all_strings(keys(e))
    &&& distinct(texts(keys(e)))
}

/// What holds of a value and of everything in it: a real is finite, a
/// string is UTF-8 without a NUL, and an object has pairs of a string and
/// a value, with no key twice.
pub open spec fn valid(v: Variant) -> bool
    decreases v,
{
    match v {
        Variant::Real(d) => finite(d),
        Variant::String(s) => utf8_valid_spec(s@, 0) && has_no_nul(s@),
        Variant::Array(e) => forall|i: int| 0 <= i < e.len() ==> valid(#[trigger] e[i]),
        Variant::Object(e) => pairs_ok(e@) && forall|i: int| 0 <= i < e.len() ==> valid(#[trigger] e[i]),
        _ => true,
    }
}

/// No more than `n` arrays and objects in one another.
pub open spec fn nested_within(v: Variant, n: int) -> bool
    decreases v,
{
    match v {
        Variant::Array(e) => n > 0 && forall|i: int| 0 <= i < e.len() ==> nested_within(#[trigger] e[i], n - 1),
        Variant::Object(e) => n > 0 && forall|i: int| 0 <= i < e.len() ==> nested_within(#[trigger] e[i], n - 1),
        _ => true,
    }
}

/// Values that may stand in a container with room for `n` more levels.
pub open spec fn all_ok(e: Seq<Variant>, n: int) -> bool {
    forall|i: int| 0 <= i < e.len() ==> valid(#[trigger] e[i]) && nested_within(e[i], n)
}

impl Variant {
    /// `sd_json_variant_new_real()`: NaN and the infinities become null,
    /// and both zeros the positive one.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_new_real partial
    pub fn new_real(d: f64) -> (r: Variant)
        ensures
            valid(r),
            r is Real || r is Null,
    {
        let d = if d == 0.0 {
            0.0
        } else {
            d
        };
        // Not NaN and not infinite: `f64::is_finite()`, which Verus does
        // not know.
        if -1.7976931348623157e308f64 <= d && d <= 1.7976931348623157e308f64 {
            Variant::Real(d)
        } else {
            Variant::Null
        }
    }

    /// `sd_json_variant_new_stringn()` for bytes without a NUL: they must
    /// be valid UTF-8.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_new_stringn partial
    pub fn new_string(s: Vec<u8>) -> (r: Result<Variant, i32>)
        ensures
            match r {
                Ok(v) => v == Variant::String(s) && valid(v),
                Err(e) => !utf8_valid_spec(s@, 0) && e == if has_no_nul(s@) {
                    EUCLEAN
                } else {
                    EINVAL
                },
            },
    {
        if utf8_valid(s.as_slice()) {
            proof {
                lemma_utf8_no_nul(s@, 0);
            }
            return Ok(Variant::String(s));
        }
        // Not valid: because of a NUL, or for another reason.
        let mut i = 0;
        while i < s.len()
            invariant
                i <= s.len(),
                !utf8_valid_spec(s@, 0),
                forall|k: int| 0 <= k < i ==> #[trigger] s[k] != 0,
            decreases s.len() - i,
        {
            if s[i] == 0 {
                assert(!has_no_nul(s@)) by {
                    assert(s[i as int] == 0);
                }
                return Err(EINVAL);
            }
            i += 1;
        }
        Err(EUCLEAN)
    }

    /// `sd_json_variant_new_object()`: keys and values in turn. Every key
    /// must be a string and different from the others. How deep the values
    /// are nested is not looked at here; [`parse`] has the limit.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_new_object partial
    // port: src/libsystemd/sd-json/sd-json.c json_object_keys_unique tested=json_differential
    pub fn new_object(elements: Vec<Variant>) -> (r: Result<Variant, i32>)
        ensures
            match r {
                Ok(v) => v == Variant::Object(elements) && pairs_ok(elements@),
                Err(e) => {
                    ||| e == EINVAL && !(elements.len() % 2 == 0 && all_strings(keys(elements@)))
                    ||| e == ENOTUNIQ && elements.len() % 2 == 0 && all_strings(keys(elements@)) && !distinct(
                        texts(keys(elements@)),
                    )
                },
            },
    {
        if elements.len() % 2 != 0 {
            return Err(EINVAL);
        }
        let n = elements.len() / 2;
        let mut names: Vec<&[u8]> = Vec::with_capacity(n);
        let mut i = 0;
        while i < n
            invariant
                i <= n,
                n == elements.len() / 2,
                elements.len() % 2 == 0,
                names.len() == i,
                forall|k: int| 0 <= k < i ==> #[trigger] keys(elements@)[k] is String,
                forall|k: int| 0 <= k < i ==> (#[trigger] names[k])@ == text(keys(elements@)[k]),
            decreases n - i,
        {
            assert(keys(elements@)[i as int] == elements[2 * i]);
            match &elements[2 * i] {
                Variant::String(name) => names.push(name.as_slice()),
                _ => return Err(EINVAL),
            }
            i += 1;
        }
        assert(contents(names@) =~= texts(keys(elements@)));
        if !all_distinct(names.as_slice()) {
            return Err(ENOTUNIQ);
        }
        Ok(Variant::Object(elements))
    }
}

/// `xexp10i()`: ten to the power of `k`, or of `-k`, by repeated
/// multiplication from a table that ends at 1e22, 0 or infinity beyond
/// 308. The sign is apart, so that there is nothing to negate.
// port: src/basic/math-util.c xexp10i tested=json_differential
fn xexp10i(negative: bool, k: u32) -> f64 {
    let table: [f64; 23] = [
        1e0, 1e1, 1e2, 1e3, 1e4, 1e5, 1e6, 1e7, 1e8, 1e9, 1e10, 1e11, 1e12, 1e13, 1e14, 1e15, 1e16, 1e17, 1e18, 1e19, 1e20, 1e21, 1e22,
    ];
    if k > 308 {
        return if negative {
            0.0
        } else {
            // Infinity, a constant Verus does not know.
            1.0 / 0.0
        };
    }
    let mut i = if k > 22 {
        22
    } else {
        k
    };
    let mut r = table[i as usize];
    while i < k
        invariant
            i <= k,
        decreases k - i,
    {
        r = r * 10.0;
        i += 1;
    }
    if negative {
        1.0 / r
    } else {
        r
    }
}

/// The digits at `i` as a `double`, summed up from `x` on; the power of
/// ten they stand for, times `shift`; and where they end.
fn sum_digits(s: &[u8], i: usize) -> (r: (f64, f64, usize))
    requires
        i <= s.len(),
    ensures
        i <= r.2 <= s.len(),
{
    let mut x: f64 = 0.0;
    let mut shift: f64 = 1.0;
    let mut c = i;
    while is_digit(byte_at(s, c))
        invariant
            i <= c <= s.len(),
        decreases s.len() - c,
    {
        x = 10.0 * x + (s[c] - b'0') as f64;
        shift = shift * 10.0;
        c += 1;
    }
    (x, shift, c)
}

/// The value `json_parse_number()` gives the real number in `token`, which
/// [`scan_number`] has accepted: the digits before the point, the digits
/// after it and the exponent are each summed up in a `double`, and then
/// combined, in upstream's order of operations. This is not the nearest
/// `double` to the decimal number.
// port: src/libsystemd/sd-json/sd-json.c json_parse_number tested=json_differential
pub fn real_value(token: &[u8]) -> f64 {
    let negative = byte_at(token, 0) == b'-';
    let start = if negative {
        1
    } else {
        0
    };
    let (x, _, mut c) = sum_digits(token, start);
    let mut y: f64 = 0.0;
    let mut shift: f64 = 1.0;
    if byte_at(token, c) == b'.' {
        let r = sum_digits(token, c + 1);
        y = r.0;
        shift = r.1;
        c = r.2;
    }
    let mut exponent: f64 = 0.0;
    let mut exponent_negative = false;
    let e = byte_at(token, c);
    if e == b'e' || e == b'E' {
        c += 1;
        let sign = byte_at(token, c);
        if sign == b'-' || sign == b'+' {
            exponent_negative = sign == b'-';
            c += 1;
        }
        exponent = sum_digits(token, c).0;
    }
    // Clamped before the conversion, as upstream does.
    let k: u32 = if exponent > 2147483647.0 {
        2147483647
    } else {
        exponent as u32
    };
    let sign: f64 = if negative {
        -1.0
    } else {
        1.0
    };
    (sign * (x + (y / shift))) * xexp10i(exponent_negative, k)
}

/// `SD_JSON_PARSE_MUST_BE_OBJECT`
pub const PARSE_MUST_BE_OBJECT: u32 = 1 << 1;

/// `SD_JSON_PARSE_MUST_BE_ARRAY`
pub const PARSE_MUST_BE_ARRAY: u32 = 1 << 2;

/// `JsonExpect`, as far as parsing uses it.
#[derive(Clone, Copy)]
enum Expect {
    Toplevel,
    End,
    ObjectFirstKey,
    ObjectNextKey,
    ObjectColon,
    ObjectValue,
    ObjectComma,
    ArrayFirstElement,
    ArrayNextElement,
    ArrayComma,
}

/// The state is one inside an object.
spec fn in_object(e: Expect) -> bool {
    e is ObjectFirstKey || e is ObjectNextKey || e is ObjectColon || e is ObjectValue || e is ObjectComma
}

/// The state is one inside an array.
spec fn in_array(e: Expect) -> bool {
    e is ArrayFirstElement || e is ArrayNextElement || e is ArrayComma
}

impl Expect {
    fn takes_value(self) -> (r: bool)
        ensures
            r == (self is Toplevel || self is ObjectValue || self is ArrayFirstElement || self is ArrayNextElement),
    {
        matches!(self, Expect::Toplevel | Expect::ObjectValue | Expect::ArrayFirstElement | Expect::ArrayNextElement)
    }

    fn takes_key(self) -> (r: bool)
        ensures
            r == (self is ObjectFirstKey || self is ObjectNextKey),
    {
        matches!(self, Expect::ObjectFirstKey | Expect::ObjectNextKey)
    }

    /// What follows a value, or a key, read in this state.
    fn after_value(self) -> (r: Expect)
        requires
            self is Toplevel || self is ObjectFirstKey || self is ObjectNextKey || self is ObjectValue || self
                is ArrayFirstElement || self is ArrayNextElement,
        ensures
            self is Toplevel ==> r is End,
            in_object(self) ==> in_object(r),
            in_array(self) ==> in_array(r),
    {
        match self {
            Expect::Toplevel => Expect::End,
            Expect::ObjectFirstKey | Expect::ObjectNextKey => Expect::ObjectColon,
            Expect::ObjectValue => Expect::ObjectComma,
            _ => Expect::ArrayComma,
        }
    }
}

/// `JsonStack`: what is read at one level, and the values read there so
/// far.
struct Frame {
    expect: Expect,
    elements: Vec<Variant>,
}

/// The kind of value the flags ask for: any without a flag, and with both
/// an object or an array.
pub open spec fn kind_ok(v: Variant, must_be_object: bool, must_be_array: bool) -> bool {
    must_be_object || must_be_array ==> (must_be_object && v is Object) || (must_be_array && v is Array)
}

/// The levels of the parser: `outer` around the innermost, `inner`.
/// Nothing is read at the top level before or after the one value; the
/// values at each level leave room for the levels around them; and the
/// container at the top is of the kind the flags ask for.
spec fn levels_ok(outer: Seq<Frame>, inner: Frame, must_be_object: bool, must_be_array: bool) -> bool {
    let levels = outer.push(inner);
    &&& outer.len() <= DEPTH_MAX
    &&& forall|k: int| 0 <= k < levels.len() ==> all_ok((#[trigger] levels[k]).elements@, DEPTH_MAX - k)
    &&& forall|k: int|
        1 <= k < levels.len() ==> in_object((#[trigger] levels[k]).expect) || in_array(levels[k].expect)
    &&& if outer.len() == 0 {
        ||| inner.expect is Toplevel && inner.elements.len() == 0
        ||| inner.expect is End && inner.elements.len() == 1 && kind_ok(inner.elements[0], must_be_object, must_be_array)
    } else {
        &&& levels[0].expect is End
        &&& levels[0].elements.len() == 0
        &&& in_object(levels[1].expect) ==> must_be_object || !must_be_array
        &&& in_array(levels[1].expect) ==> must_be_array || !must_be_object
    }
}

/// A value added to the innermost level.
proof fn lemma_add_value(outer: Seq<Frame>, a: Frame, b: Frame, v: Variant, must_be_object: bool, must_be_array: bool)
    requires
        levels_ok(outer, a, must_be_object, must_be_array),
        valid(v),
        nested_within(v, DEPTH_MAX - outer.len()),
        b.elements@ == a.elements@.push(v),
        a.expect is Toplevel ==> b.expect is End && kind_ok(v, must_be_object, must_be_array),
        !(a.expect is End),
        in_object(a.expect) ==> in_object(b.expect),
        in_array(a.expect) ==> in_array(b.expect),
    ensures
        levels_ok(outer, b, must_be_object, must_be_array),
{
    let old_levels = outer.push(a);
    let levels = outer.push(b);
    assert forall|k: int| 0 <= k < levels.len() implies all_ok((#[trigger] levels[k]).elements@, DEPTH_MAX - k) by {
        assert(all_ok(old_levels[k].elements@, DEPTH_MAX - k));
        if k == outer.len() {
            assert forall|i: int| 0 <= i < b.elements.len() implies valid(#[trigger] b.elements[i]) && nested_within(
                b.elements[i],
                DEPTH_MAX - k,
            ) by {
                assert(b.elements[i] == a.elements@.push(v)[i]);
                if i < a.elements.len() {
                    assert(b.elements[i] == a.elements[i]);
                }
            }
        }
    }
    assert forall|k: int| 1 <= k < levels.len() implies in_object((#[trigger] levels[k]).expect) || in_array(
        levels[k].expect,
    ) by {
        assert(in_object(old_levels[k].expect) || in_array(old_levels[k].expect));
    }
    if outer.len() == 0 {
        assert(b.elements[0] == a.elements@.push(v)[0]);
    } else {
        assert(old_levels[0] == levels[0]);
        assert(old_levels[1].expect == levels[1].expect || outer.len() == 1);
    }
}

/// A new state at the innermost level, still in the same container.
proof fn lemma_new_state(outer: Seq<Frame>, a: Frame, b: Frame, must_be_object: bool, must_be_array: bool)
    requires
        levels_ok(outer, a, must_be_object, must_be_array),
        b.elements == a.elements,
        in_object(a.expect) && in_object(b.expect) || in_array(a.expect) && in_array(b.expect),
    ensures
        levels_ok(outer, b, must_be_object, must_be_array),
{
    let old_levels = outer.push(a);
    let levels = outer.push(b);
    assert(forall|k: int| 0 <= k < levels.len() ==> (#[trigger] levels[k]).elements == old_levels[k].elements);
    assert(forall|k: int| 0 <= k < outer.len() ==> #[trigger] levels[k] == old_levels[k]);
    assert(levels[outer.len() as int] == b && old_levels[outer.len() as int] == a);
}

/// A container is opened: the level around it waits for what comes after.
proof fn lemma_open(outer: Seq<Frame>, a: Frame, waiting: Frame, b: Frame, must_be_object: bool, must_be_array: bool)
    requires
        levels_ok(outer, a, must_be_object, must_be_array),
        outer.len() < DEPTH_MAX,
        waiting.elements == a.elements,
        a.expect is Toplevel ==> waiting.expect is End,
        !(a.expect is End),
        in_object(a.expect) ==> in_object(waiting.expect),
        in_array(a.expect) ==> in_array(waiting.expect),
        b.elements.len() == 0,
        in_object(b.expect) || in_array(b.expect),
        a.expect is Toplevel && in_object(b.expect) ==> must_be_object || !must_be_array,
        a.expect is Toplevel && in_array(b.expect) ==> must_be_array || !must_be_object,
    ensures
        levels_ok(outer.push(waiting), b, must_be_object, must_be_array),
{
    let old_levels = outer.push(a);
    let levels = outer.push(waiting).push(b);
    let n = outer.len() as int;
    assert(levels[n] == waiting && levels[n + 1] == b && old_levels[n] == a);
    assert(forall|k: int| 0 <= k < n ==> #[trigger] levels[k] == old_levels[k]);
    assert forall|k: int| 0 <= k < levels.len() implies all_ok((#[trigger] levels[k]).elements@, DEPTH_MAX - k) by {
        if k <= n {
            assert(all_ok(old_levels[k].elements@, DEPTH_MAX - k));
        }
    }
    assert forall|k: int| 1 <= k < levels.len() implies in_object((#[trigger] levels[k]).expect) || in_array(
        levels[k].expect,
    ) by {
        if k <= n {
            assert(in_object(old_levels[k].expect) || in_array(old_levels[k].expect));
        }
    }
}

/// A container is closed: it becomes a value of the level around it.
proof fn lemma_close(outer: Seq<Frame>, a: Frame, v: Variant, b: Frame, must_be_object: bool, must_be_array: bool)
    requires
        levels_ok(outer, a, must_be_object, must_be_array),
        outer.len() > 0,
        match v {
            Variant::Object(e) => e == a.elements && in_object(a.expect) && pairs_ok(e@),
            Variant::Array(e) => e == a.elements && in_array(a.expect),
            _ => false,
        },
        b.expect == outer.last().expect,
        b.elements@ == outer.last().elements@.push(v),
    ensures
        levels_ok(outer.drop_last(), b, must_be_object, must_be_array),
{
    let levels = outer.push(a);
    let n = outer.len() as int;
    assert(levels[n] == a);
    assert(all_ok(levels[n].elements@, DEPTH_MAX - n));
    assert(valid(v) && nested_within(v, DEPTH_MAX - (n - 1)));
    let rest = outer.drop_last();
    let around = outer.last();
    assert(levels[n - 1] == around);
    if n > 1 {
        let inner_levels = rest.push(around);
        assert(inner_levels =~= outer);
        assert(forall|k: int| 0 <= k < n ==> #[trigger] inner_levels[k] == levels[k]);
        assert(levels_ok(rest, around, must_be_object, must_be_array));
        assert(in_object(levels[n - 1].expect) || in_array(levels[n - 1].expect));
        lemma_add_value(rest, around, b, v, must_be_object, must_be_array);
    } else {
        assert(levels[0] == around && levels[1] == a);
        assert(b.elements@ =~= seq![v]);
        assert(rest.push(b) =~= seq![b]);
        assert(b.elements[0] == b.elements@[0]);
    }
}

/// What [`parse`] returns.
#[verifier::external_derive]
#[derive(Debug, PartialEq)]
pub struct Parsed {
    /// The value, or the errno upstream returns, as a positive number.
    pub result: Result<Variant, i32>,
    /// Line and column where reading stopped (`reterr_line` and
    /// `reterr_column`, which upstream sets on success too): after the
    /// last token read, or, if a token could not be read, where it
    /// starts. `None` where upstream leaves them alone.
    pub position: Option<(u32, u32)>,
}

pub open spec fn has_flag(flags: u32, flag: u32) -> bool {
    flags & flag != 0
}

/// `sd_json_parse()`: the value `input` holds, up to its first NUL.
/// `flags` are `PARSE_MUST_BE_OBJECT` and `PARSE_MUST_BE_ARRAY`.
// port: src/libsystemd/sd-json/sd-json.c sd_json_parse partial
// port: src/libsystemd/sd-json/sd-json.c sd_json_parse_with_source partial
// port: src/libsystemd/sd-json/sd-json.c json_parse_internal partial
pub fn parse(input: &[u8], flags: u32) -> (r: Parsed)
    ensures
        match r.result {
            Ok(v) => {
                &&& valid(v)
                &&& nested_within(v, DEPTH_MAX as int)
                &&& kind_ok(v, has_flag(flags, PARSE_MUST_BE_OBJECT), has_flag(flags, PARSE_MUST_BE_ARRAY))
            },
            Err(e) => e == EINVAL || e == ELNRNG || e == ENODATA || e == ENOTUNIQ || e == EUCLEAN,
        },
        (r.result matches Err(e) && e == ENODATA) == (input.len() == 0 || input[0] == 0),
        r.position is None == (input.len() == 0 || input[0] == 0),
{
    let mut n = 0;
    while n < input.len() && input[n] != 0
        invariant
            n <= input.len(),
            n > 0 ==> input[0] != 0,
        decreases input.len() - n,
    {
        n += 1;
    }
    if n == 0 {
        return Parsed { result: Err(ENODATA), position: None };
    }
    let mut lx = Lexer { pos: 0, post: false, line: 1, column: 1 };
    let result = parse_internal(slice_subrange(input, 0, n), flags, &mut lx);
    Parsed { result, position: Some((lx.line, lx.column)) }
}

fn parse_internal(s: &[u8], flags: u32, lx: &mut Lexer) -> (r: Result<Variant, i32>)
    requires
        old(lx).pos <= s.len(),
    ensures
        match r {
            Ok(v) => {
                &&& valid(v)
                &&& nested_within(v, DEPTH_MAX as int)
                &&& kind_ok(v, has_flag(flags, PARSE_MUST_BE_OBJECT), has_flag(flags, PARSE_MUST_BE_ARRAY))
            },
            Err(e) => e == EINVAL || e == ELNRNG || e == ENOTUNIQ || e == EUCLEAN,
        },
{
    let must_be_object = flags & PARSE_MUST_BE_OBJECT != 0;
    let must_be_array = flags & PARSE_MUST_BE_ARRAY != 0;
    // The innermost level, and those around it: upstream's stack.
    let mut outer: Vec<Frame> = Vec::new();
    let mut inner = Frame { expect: Expect::Toplevel, elements: Vec::new() };
    loop
        invariant
            lx.pos <= s.len(),
            levels_ok(outer@, inner, must_be_object, must_be_array),
            must_be_object == has_flag(flags, PARSE_MUST_BE_OBJECT),
            must_be_array == has_flag(flags, PARSE_MUST_BE_ARRAY),
        decreases s.len() - lx.pos,
    {
        let token = match tokenize(s, lx) {
            Ok((token, _, _)) => token,
            Err(e) => return Err(e),
        };
        let toplevel = outer.len() == 0;
        let expect = inner.expect;
        let ghost before = inner;
        proof {
            let levels = outer@.push(inner);
            assert(levels[outer.len() as int] == inner);
            assert(all_ok(inner.elements@, DEPTH_MAX - outer.len()));
            assert(!toplevel ==> in_object(expect) || in_array(expect));
        }
        let scalar: Variant = match token {
            Token::End => {
                if !matches!(expect, Expect::End) {
                    return Err(EINVAL);
                }
                // There is one value at the top level in this state.
                return match inner.elements.pop() {
                    Some(v) => Ok(v),
                    None => Err(EINVAL),
                };
            },
            Token::Colon => {
                if !matches!(expect, Expect::ObjectColon) {
                    return Err(EINVAL);
                }
                inner.expect = Expect::ObjectValue;
                proof {
                    lemma_new_state(outer@, before, inner, must_be_object, must_be_array);
                }
                continue;
            },
            Token::Comma => {
                inner.expect = match expect {
                    Expect::ObjectComma => Expect::ObjectNextKey,
                    Expect::ArrayComma => Expect::ArrayNextElement,
                    _ => return Err(EINVAL),
                };
                proof {
                    lemma_new_state(outer@, before, inner, must_be_object, must_be_array);
                }
                continue;
            },
            Token::ObjectOpen | Token::ArrayOpen => {
                let object = matches!(token, Token::ObjectOpen);
                if !expect.takes_value() {
                    return Err(EINVAL);
                }
                if toplevel && if object {
                    must_be_array && !must_be_object
                } else {
                    must_be_object && !must_be_array
                } {
                    return Err(EINVAL);
                }
                // The levels around this one and this one, which is
                // upstream's n_stack less one.
                if outer.len() >= DEPTH_MAX {
                    return Err(ELNRNG);
                }
                inner.expect = expect.after_value();
                let ghost waiting = inner;
                let ghost around = outer@;
                outer.push(inner);
                inner = Frame {
                    expect: if object {
                        Expect::ObjectFirstKey
                    } else {
                        Expect::ArrayFirstElement
                    },
                    elements: Vec::new(),
                };
                proof {
                    lemma_open(around, before, waiting, inner, must_be_object, must_be_array);
                }
                continue;
            },
            Token::ObjectClose | Token::ArrayClose => {
                let object = matches!(token, Token::ObjectClose);
                if object && !matches!(expect, Expect::ObjectFirstKey | Expect::ObjectComma) || !object && !matches!(
                    expect,
                    Expect::ArrayFirstElement | Expect::ArrayComma
                ) {
                    return Err(EINVAL);
                }
                let ghost levels = outer@;
                // Never none: the top level is not in these states.
                let mut around = match outer.pop() {
                    Some(around) => around,
                    None => return Err(EINVAL),
                };
                assert(outer@ =~= levels.drop_last());
                let v = if object {
                    match Variant::new_object(inner.elements) {
                        Ok(v) => v,
                        Err(e) => return Err(e),
                    }
                } else {
                    Variant::Array(inner.elements)
                };
                around.elements.push(v);
                inner = around;
                proof {
                    lemma_close(levels, before, v, inner, must_be_object, must_be_array);
                }
                continue;
            },
            Token::String(string) => {
                if !(expect.takes_key() || expect.takes_value()) || toplevel && (must_be_object || must_be_array) {
                    return Err(EINVAL);
                }
                match Variant::new_string(string) {
                    Ok(v) => v,
                    Err(e) => return Err(e),
                }
            },
            Token::Real(..) | Token::Integer(_) | Token::Unsigned(_) | Token::Boolean(_) | Token::Null => {
                if !expect.takes_value() || toplevel && (must_be_object || must_be_array) {
                    return Err(EINVAL);
                }
                match token {
                    Token::Real(from, to) => Variant::new_real(real_value(slice_subrange(s, from, to))),
                    Token::Integer(i) => Variant::Integer(i),
                    Token::Unsigned(u) => Variant::Unsigned(u),
                    Token::Boolean(b) => Variant::Boolean(b),
                    _ => Variant::Null,
                }
            },
        };
        inner.expect = expect.after_value();
        inner.elements.push(scalar);
        proof {
            lemma_add_value(outer@, before, inner, scalar, must_be_object, must_be_array);
        }
    }
}

/// `SD_JSON_FORMAT_OFF`: formatting fails with `ENOEXEC`.
pub const FORMAT_OFF: u32 = 1 << 0;

/// `SD_JSON_FORMAT_NEWLINE`
pub const FORMAT_NEWLINE: u32 = 1 << 1;

/// `SD_JSON_FORMAT_PRETTY`
pub const FORMAT_PRETTY: u32 = 1 << 2;

/// `SD_JSON_FORMAT_SSE`
pub const FORMAT_SSE: u32 = 1 << 7;

/// `SD_JSON_FORMAT_SEQ`
pub const FORMAT_SEQ: u32 = 1 << 8;

/// `DECIMAL_DIG` of the C library: the digits that tell any two `long
/// double` apart, which upstream prints of every real. 21 where a `long
/// double` is the 80-bit type of x86, 36 where it is the 128-bit one, and
/// 17 where it is a `double`.
pub const DECIMAL_DIG: usize = if cfg!(any(target_arch = "x86_64", target_arch = "x86")) {
    21
} else if cfg!(any(target_arch = "aarch64", target_arch = "riscv64", target_arch = "s390x", target_arch = "loongarch64")) {
    36
} else {
    17
};

/// There is no real in `v`, whose digits the standard library writes.
pub open spec fn no_real(v: Variant) -> bool
    decreases v,
{
    match v {
        Variant::Real(_) => false,
        Variant::Array(e) => forall|i: int| 0 <= i < e.len() ==> no_real(#[trigger] e[i]),
        Variant::Object(e) => forall|i: int| 0 <= i < e.len() ==> no_real(#[trigger] e[i]),
        _ => true,
    }
}

/// Not a control character below 0x20, but for the line breaks and tabs
/// of the pretty form.
pub open spec fn plain(c: u8, pretty: bool) -> bool {
    c >= 0x20 || pretty && (c == b'\n' || c == b'\t')
}

/// `b` is `a` with something after it, which is plain if `known`.
pub open spec fn extends(a: Seq<u8>, b: Seq<u8>, known: bool, pretty: bool) -> bool {
    &&& a.len() <= b.len()
    &&& forall|k: int| 0 <= k < a.len() ==> #[trigger] b[k] == a[k]
    &&& known ==> forall|k: int| a.len() <= k < b.len() ==> plain(#[trigger] b[k], pretty)
}

/// Appends a piece of text that has no control character in it.
fn push_text(out: &mut Vec<u8>, t: &[u8])
    requires
        forall|k: int| 0 <= k < t.len() ==> #[trigger] t[k] >= 0x20,
    ensures
        extends(old(out)@, final(out)@, true, false),
        final(out).len() == old(out).len() + t.len(),
{
    out.extend_from_slice(t);
    assert(forall|k: int| 0 <= k < t.len() ==> #[trigger] out[old(out).len() + k] == t[k]);
    assert forall|k: int| old(out).len() <= k < out.len() implies plain(#[trigger] out[k], false) by {
        assert(out[old(out).len() + (k - old(out).len())] == t[k - old(out).len()]);
    }
}

fn push_tabs(out: &mut Vec<u8>, n: usize)
    ensures
        extends(old(out)@, final(out)@, true, true),
{
    let mut i = 0;
    while i < n
        invariant
            i <= n,
            extends(old(out)@, out@, true, true),
        decreases n - i,
    {
        out.push(b'\t');
        i += 1;
    }
}

/// `printf("%" PRIu64, n)`
fn push_unsigned(out: &mut Vec<u8>, n: u64)
    ensures
        extends(old(out)@, final(out)@, true, false),
        final(out).len() > old(out).len(),
    decreases n,
{
    if n >= 10 {
        push_unsigned(out, n / 10);
    }
    out.push(b'0' + (n % 10) as u8);
}

/// `printf("%" PRIi64, i)`
fn push_integer(out: &mut Vec<u8>, i: i64)
    ensures
        extends(old(out)@, final(out)@, true, false),
{
    if i < 0 {
        out.push(b'-');
        push_unsigned(out, (-(i + 1)) as u64 + 1);
    } else {
        push_unsigned(out, i as u64);
    }
}

/// `printf("%.*e", DECIMAL_DIG, d)` in the C locale: the exact decimal
/// value of `d`, rounded to that many digits after the first. The digits
/// are those of the standard library.
fn format_real(out: &mut Vec<u8>, d: f64)
    ensures
        extends(old(out)@, final(out)@, false, false),
{
    let written: String = format!("{:.*e}", DECIMAL_DIG, d);
    let t = written.as_str().as_bytes();
    // Rust writes the exponent as it is; C with a sign and two digits.
    let mut i = 0;
    while i < t.len() && t[i] != b'e'
        invariant
            i <= t.len(),
            extends(old(out)@, out@, false, false),
        decreases t.len() - i,
    {
        out.push(t[i]);
        i += 1;
    }
    i = if i < t.len() {
        i + 1
    } else {
        i
    };
    out.push(b'e');
    if i < t.len() && t[i] == b'-' {
        out.push(b'-');
        i += 1;
    } else {
        out.push(b'+');
    }
    if t.len() - i < 2 {
        out.push(b'0');
    }
    while i < t.len()
        invariant
            i <= t.len(),
            extends(old(out)@, out@, false, false),
        decreases t.len() - i,
    {
        out.push(t[i]);
        i += 1;
    }
}

/// An array or object whose text has been begun: its elements, and the
/// next one to write.
struct Open<'a> {
    elements: &'a Vec<Variant>,
    object: bool,
    next: usize,
}

/// The steps it takes to write a value.
spec fn steps(v: Variant) -> nat
    decreases v, 0nat,
{
    match v {
        Variant::Array(e) => 2 + steps_from(e, 0),
        Variant::Object(e) => 2 + steps_from(e, 0),
        _ => 1,
    }
}

/// The steps it takes to write the elements from `i` on.
spec fn steps_from(e: Vec<Variant>, i: int) -> nat
    decreases e, e.len() - i,
{
    if 0 <= i < e.len() {
        steps(e[i]) + steps_from(e, i + 1)
    } else {
        0
    }
}

/// The steps left for all that has been begun.
spec fn steps_left(stack: Seq<Open>) -> nat
    decreases stack.len(),
{
    if stack.len() == 0 {
        0
    } else {
        steps_left(stack.drop_last()) + 1 + steps_from(*stack.last().elements, stack.last().next as int)
    }
}

spec fn none_real(o: Open) -> bool {
    forall|i: int| 0 <= i < o.elements.len() ==> no_real(#[trigger] o.elements[i])
}

/// Writes a value, or the beginning of one that has elements, which is
/// returned.
fn begin_value<'a>(out: &mut Vec<u8>, v: &'a Variant, pretty: bool) -> (r: Option<Open<'a>>)
    ensures
        extends(old(out)@, final(out)@, no_real(*v), pretty),
        r matches Some(o) ==> o.next == 0 && steps(*v) == 2 + steps_from(*o.elements, 0) && (no_real(*v) ==> none_real(o)),
{
    let (elements, object) = match v {
        Variant::Null => {
            push_text(out, [b'n', b'u', b'l', b'l'].as_slice());
            return None;
        },
        Variant::Boolean(b) => {
            if *b {
                push_text(out, [b't', b'r', b'u', b'e'].as_slice());
            } else {
                push_text(out, [b'f', b'a', b'l', b's', b'e'].as_slice());
            }
            return None;
        },
        Variant::Integer(i) => {
            push_integer(out, *i);
            return None;
        },
        Variant::Unsigned(u) => {
            push_unsigned(out, *u);
            return None;
        },
        Variant::Real(d) => {
            format_real(out, *d);
            return None;
        },
        Variant::String(s) => {
            format_string(out, s.as_slice());
            return None;
        },
        Variant::Array(e) => (e, false),
        Variant::Object(e) => (e, true),
    };
    out.push(
        if object {
            b'{'
        } else {
            b'['
        },
    );
    if elements.len() == 0 {
        out.push(
            if object {
                b'}'
            } else {
                b']'
            },
        );
        return None;
    }
    if pretty {
        out.push(b'\n');
    }
    Some(Open { elements, object, next: 0 })
}

/// `json_format()` without colors, sources and censoring. It keeps its
/// own stack, so that a deep value costs memory and no call depth.
// port: src/libsystemd/sd-json/sd-json.c json_format partial
fn format_into(out: &mut Vec<u8>, root: &Variant, pretty: bool)
    ensures
        extends(old(out)@, final(out)@, no_real(*root), pretty),
{
    let mut stack: Vec<Open> = Vec::new();
    if let Some(o) = begin_value(out, root, pretty) {
        stack.push(o);
    }
    loop
        invariant
            extends(old(out)@, out@, no_real(*root), pretty),
            no_real(*root) ==> forall|k: int| 0 <= k < stack.len() ==> none_real(#[trigger] stack[k]),
        decreases steps_left(stack@),
    {
        let ghost before = stack@;
        let mut top = match stack.pop() {
            Some(top) => top,
            None => return,
        };
        assert(stack@ =~= before.drop_last());
        assert(top == before.last());
        // The levels around this one.
        let depth = stack.len();
        if top.next >= top.elements.len() {
            // The end of this one.
            if pretty {
                out.push(b'\n');
                push_tabs(out, depth);
            }
            out.push(
                if top.object {
                    b'}'
                } else {
                    b']'
                },
            );
            continue;
        }
        if top.object && top.next % 2 == 1 {
            if pretty {
                out.push(b' ');
                out.push(b':');
                out.push(b' ');
            } else {
                out.push(b':');
            }
        } else {
            if top.next > 0 {
                out.push(b',');
                if pretty {
                    out.push(b'\n');
                }
            }
            if pretty {
                push_tabs(out, depth);
                out.push(b'\t');
            }
        }
        let element = &top.elements[top.next];
        top.next += 1;
        let ghost around = stack@;
        stack.push(top);
        let ghost here = stack@;
        proof {
            assert(here.drop_last() =~= around);
            assert(here.last() == top);
            assert(steps_left(before) == steps_left(around) + 1 + steps_from(*top.elements, top.next - 1));
            assert(steps_left(here) == steps_left(around) + 1 + steps_from(*top.elements, top.next as int));
            assert(steps_left(here) + steps(*element) == steps_left(before));
            assert(no_real(*root) ==> none_real(before.last()));
        }
        if let Some(o) = begin_value(out, element, pretty) {
            stack.push(o);
            proof {
                assert(stack@.drop_last() =~= here);
                assert(stack@.last() == o);
                assert(steps_left(stack@) == steps_left(here) + 1 + steps_from(*o.elements, 0));
            }
        }
    }
}

/// How many line breaks end a text that is neither pretty nor a record:
/// two after an event, else one if it is asked for.
pub open spec fn line_breaks(flags: u32) -> int {
    if has_flag(flags, FORMAT_SSE) {
        2
    } else if has_flag(flags, FORMAT_NEWLINE) {
        1
    } else {
        0
    }
}

/// `sd_json_variant_format()`: the text of `v`. `flags` are the
/// `FORMAT_*` above; the automatic ones, colors, sources and censoring are
/// not there.
// port: src/libsystemd/sd-json/sd-json.c sd_json_variant_format partial
// port: src/libsystemd/sd-json/sd-json.c sd_json_variant_dump partial
pub fn format(v: &Variant, flags: u32) -> (r: Result<Vec<u8>, i32>)
    ensures
        match r {
            // One line without a control character, but for the line
            // breaks that may be asked for at the end.
            Ok(t) => no_real(*v) && !has_flag(flags, FORMAT_PRETTY) && !has_flag(flags, FORMAT_SEQ) ==> {
                let text = t.len() - line_breaks(flags);
                &&& 0 <= text
                &&& forall|k: int| 0 <= k < text ==> #[trigger] t[k] >= 0x20
                &&& forall|k: int| text <= k < t.len() ==> #[trigger] t[k] == b'\n'
            },
            Err(e) => e == ENOEXEC && has_flag(flags, FORMAT_OFF),
        },
{
    if flags & FORMAT_OFF != 0 {
        return Err(ENOEXEC);
    }
    let pretty = flags & FORMAT_PRETTY != 0;
    let sse = flags & FORMAT_SSE != 0;
    let seq = flags & FORMAT_SEQ != 0;
    let newline = flags & FORMAT_NEWLINE != 0;
    let mut out: Vec<u8> = Vec::new();
    if sse {
        push_text(&mut out, [b'd', b'a', b't', b'a', b':', b' '].as_slice());
    }
    if seq {
        // ASCII Record Separator
        out.push(0x1e);
    }
    format_into(&mut out, v, pretty);
    if pretty || seq || sse || newline {
        out.push(b'\n');
    }
    if sse {
        out.push(b'\n');
    }
    Ok(out)
}

/// `sd_json_variant_type_t`: the type of a value. `Number` is the
/// pseudo-type [`Variant::has_type`] accepts for any of `Integer`,
/// `Unsigned` and `Real`; [`Variant::vtype`] never returns it, as a stored
/// value always has one of the concrete types.
#[verifier::external_derive]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum JsonType {
    String,
    Integer,
    Unsigned,
    Real,
    Number,
    Boolean,
    Array,
    Object,
    Null,
}

/// `(int64_t) d` as the x86-64 `cvttsd2si` instruction computes it, which
/// is what upstream's casts compile to: the truncation toward zero when
/// `d` lies in `[-2^63, 2^63)`, and the "integer indefinite" `INT64_MIN`
/// for anything out of range (including the infinities and NaN, which the
/// enum never holds). Rust's own `as` saturates instead, which would turn
/// `2^63` into `i64::MAX` and so differ from upstream right at the edge.
fn real_as_i64(d: f64) -> (r: i64) {
    if -9223372036854775808.0f64 <= d && d < 9223372036854775808.0f64 {
        d as i64
    } else {
        i64::MIN
    }
}

/// `(uint64_t) d` for a `d` in range `[0, 2^64)`; out of range the only
/// thing that matters is that the value does not round-trip to `d`, so `0`
/// stands in for upstream's implementation-defined result there.
fn real_as_u64(d: f64) -> (r: u64) {
    if 0.0f64 <= d && d < 18446744073709551616.0f64 {
        d as u64
    } else {
        0
    }
}

impl Variant {
    /// `sd_json_variant_new_null()`.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_new_null tested=json_differential
    pub fn new_null() -> (r: Variant)
        ensures
            r == Variant::Null,
    {
        Variant::Null
    }

    /// `sd_json_variant_new_boolean()`.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_new_boolean tested=json_differential
    pub fn new_boolean(b: bool) -> (r: Variant)
        ensures
            r == Variant::Boolean(b),
    {
        Variant::Boolean(b)
    }

    /// `sd_json_variant_new_integer()`.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_new_integer tested=json_differential
    pub fn new_integer(i: i64) -> (r: Variant)
        ensures
            r == Variant::Integer(i),
    {
        Variant::Integer(i)
    }

    /// `sd_json_variant_new_unsigned()`.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_new_unsigned tested=json_differential
    pub fn new_unsigned(u: u64) -> (r: Variant)
        ensures
            r == Variant::Unsigned(u),
    {
        Variant::Unsigned(u)
    }

    /// `sd_json_variant_new_hex()`: the bytes of `p` as a string of two
    /// lower-case hex digits each, which is always valid UTF-8.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_new_hex tested=json_differential
    pub fn new_hex(p: &[u8]) -> (r: Variant)
        ensures
            r is String,
    {
        Variant::String(hexmem(p))
    }

    /// `sd_json_variant_new_id128()`: the 32 lower-case hex digits of the
    /// 128-bit ID as a string.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_new_id128 tested=json_differential
    pub fn new_id128(id: &[u8; 16]) -> (r: Variant)
        ensures
            r is String,
    {
        let a = id128::to_string(id);
        let mut s: Vec<u8> = Vec::new();
        let mut k = 0;
        while k < 32
            invariant
                k <= 32,
            decreases 32 - k,
        {
            s.push(a[k]);
            k += 1;
        }
        Variant::String(s)
    }

    /// `sd_json_variant_new_uuid()`: the ID as the 36 characters of a UUID
    /// string.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_new_uuid tested=json_differential
    pub fn new_uuid(id: &[u8; 16]) -> (r: Variant)
        ensures
            r is String,
    {
        let a = id128::to_uuid_string(id);
        let mut s: Vec<u8> = Vec::new();
        let mut k = 0;
        while k < 36
            invariant
                k <= 36,
            decreases 36 - k,
        {
            s.push(a[k]);
            k += 1;
        }
        Variant::String(s)
    }

    /// `sd_json_variant_new_array_bytes()`: an array with one unsigned
    /// element for each byte of `p`.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_new_array_bytes tested=json_differential
    pub fn new_array_bytes(p: &[u8]) -> (r: Variant)
        ensures
            r is Array,
    {
        let mut e: Vec<Variant> = Vec::new();
        let mut i = 0;
        while i < p.len()
            invariant
                i <= p.len(),
            decreases p.len() - i,
        {
            e.push(Variant::Unsigned(p[i] as u64));
            i += 1;
        }
        Variant::Array(e)
    }

    /// `sd_json_variant_new_array_strv()`: an array of string elements, one
    /// for each byte string in `l`. Each must be valid UTF-8, as JSON
    /// strings are, or the result is `EUCLEAN`. (Upstream reads C strings,
    /// which cannot hold an embedded NUL; `l` is expected to be free of
    /// one.)
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_new_array_strv tested=json_differential
    pub fn new_array_strv(l: &[Vec<u8>]) -> (r: Result<Variant, i32>)
        ensures
            match r {
                Ok(v) => v is Array,
                Err(e) => e == EUCLEAN,
            },
    {
        let mut e: Vec<Variant> = Vec::new();
        let mut i = 0;
        while i < l.len()
            invariant
                i <= l.len(),
            decreases l.len() - i,
        {
            let item: &[u8] = l[i].as_slice();
            if !utf8_valid(item) {
                return Err(EUCLEAN);
            }
            e.push(Variant::String(to_vec(item)));
            i += 1;
        }
        Ok(Variant::Array(e))
    }

    /// `sd_json_variant_type()`: the type of this value. Never `Number`.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_type tested=json_differential
    pub fn vtype(&self) -> (r: JsonType)
        ensures
            r != JsonType::Number,
    {
        match self {
            Variant::Null => JsonType::Null,
            Variant::Boolean(_) => JsonType::Boolean,
            Variant::Integer(_) => JsonType::Integer,
            Variant::Unsigned(_) => JsonType::Unsigned,
            Variant::Real(_) => JsonType::Real,
            Variant::String(_) => JsonType::String,
            Variant::Array(_) => JsonType::Array,
            Variant::Object(_) => JsonType::Object,
        }
    }

    /// `sd_json_variant_has_type()`: whether this value is of `t`, allowing
    /// the conversions upstream allows — the three number types to one
    /// another where the value survives the round trip, any of them to the
    /// pseudo-type `Number`.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_has_type tested=json_differential
    pub fn has_type(&self, t: JsonType) -> bool {
        let rt = self.vtype();
        if rt == t {
            return true;
        }
        if t == JsonType::Number {
            return rt == JsonType::Integer || rt == JsonType::Unsigned || rt == JsonType::Real;
        }
        match self {
            Variant::Integer(i) =>
                match t {
                    JsonType::Unsigned => *i >= 0,
                    JsonType::Real => real_as_i64(*i as f64) == *i,
                    _ => false,
                },
            Variant::Unsigned(u) =>
                match t {
                    JsonType::Integer => *u <= i64::MAX as u64,
                    JsonType::Real => real_as_u64(*u as f64) == *u,
                    _ => false,
                },
            Variant::Real(d) =>
                match t {
                    JsonType::Integer => (real_as_i64(*d) as f64) == *d,
                    JsonType::Unsigned => (real_as_u64(*d) as f64) == *d,
                    _ => false,
                },
            _ => false,
        }
    }

    /// `sd_json_variant_is_string()`.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_is_string tested=json_differential
    pub fn is_string(&self) -> bool {
        self.has_type(JsonType::String)
    }

    /// `sd_json_variant_is_integer()`.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_is_integer tested=json_differential
    pub fn is_integer(&self) -> bool {
        self.has_type(JsonType::Integer)
    }

    /// `sd_json_variant_is_unsigned()`.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_is_unsigned tested=json_differential
    pub fn is_unsigned(&self) -> bool {
        self.has_type(JsonType::Unsigned)
    }

    /// `sd_json_variant_is_real()`.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_is_real tested=json_differential
    pub fn is_real(&self) -> bool {
        self.has_type(JsonType::Real)
    }

    /// `sd_json_variant_is_number()`.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_is_number tested=json_differential
    pub fn is_number(&self) -> bool {
        self.has_type(JsonType::Number)
    }

    /// `sd_json_variant_is_boolean()`.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_is_boolean tested=json_differential
    pub fn is_boolean(&self) -> bool {
        self.has_type(JsonType::Boolean)
    }

    /// `sd_json_variant_is_array()`.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_is_array tested=json_differential
    pub fn is_array(&self) -> bool {
        self.has_type(JsonType::Array)
    }

    /// `sd_json_variant_is_object()`.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_is_object tested=json_differential
    pub fn is_object(&self) -> bool {
        self.has_type(JsonType::Object)
    }

    /// `sd_json_variant_is_null()`.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_is_null tested=json_differential
    pub fn is_null(&self) -> bool {
        self.has_type(JsonType::Null)
    }

    /// `sd_json_variant_is_negative()`: a real or signed integer below
    /// zero. An unsigned is never negative, and anything else answers
    /// false too.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_is_negative tested=json_differential
    pub fn is_negative(&self) -> bool {
        match self {
            Variant::Real(d) => *d < 0.0f64,
            Variant::Integer(i) => *i < 0,
            _ => false,
        }
    }

    /// `sd_json_variant_is_blank_object()`: null, or an object with no
    /// elements.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_is_blank_object tested=json_differential
    pub fn is_blank_object(&self) -> bool {
        self.is_null() || (self.is_object() && self.elements() == 0)
    }

    /// `sd_json_variant_is_blank_array()`: null, or an array with no
    /// elements.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_is_blank_array tested=json_differential
    pub fn is_blank_array(&self) -> bool {
        self.is_null() || (self.is_array() && self.elements() == 0)
    }

    /// `sd_json_variant_elements()`: how many elements an array or object
    /// has (for an object, keys and values both), and zero for anything
    /// else.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_elements tested=json_differential
    pub fn elements(&self) -> usize {
        match self {
            Variant::Array(e) => e.len(),
            Variant::Object(e) => e.len(),
            _ => 0,
        }
    }

    /// `sd_json_variant_by_index()`: the element at `index` of an array or
    /// object, or `None` when there is none or this is neither.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_by_index tested=json_differential
    pub fn by_index(&self, index: usize) -> (r: Option<&Variant>) {
        match self {
            Variant::Array(e) =>
                if index < e.len() {
                    Some(&e[index])
                } else {
                    None
                },
            Variant::Object(e) =>
                if index < e.len() {
                    Some(&e[index])
                } else {
                    None
                },
            _ => None,
        }
    }

    /// `sd_json_variant_by_key_full()`: the key and value of an object
    /// whose key string is `key`, searched linearly. `None` when this is
    /// not an object or has no such key.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_by_key_full tested=json_differential
    pub fn by_key_full(&self, key: &[u8]) -> (r: Option<(&Variant, &Variant)>) {
        match self {
            Variant::Object(e) => {
                let n = e.len();
                let pairs = n / 2;
                let mut p = 0;
                while p < pairs
                    invariant
                        p <= pairs,
                        pairs == n / 2,
                        n == e.len(),
                    decreases pairs - p,
                {
                    let ki = 2 * p;
                    assert(ki + 1 < n);
                    let is_match = match &e[ki] {
                        Variant::String(s) => bytes_eq(s.as_slice(), key),
                        _ => false,
                    };
                    if is_match {
                        return Some((&e[ki], &e[ki + 1]));
                    }
                    p += 1;
                }
                None
            }
            _ => None,
        }
    }

    /// `sd_json_variant_by_key()`: the value of an object at key `key`, or
    /// `None`.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_by_key tested=json_differential
    pub fn by_key(&self, key: &[u8]) -> (r: Option<&Variant>) {
        match self.by_key_full(key) {
            Some((_, v)) => Some(v),
            None => None,
        }
    }

    /// `sd_json_variant_string()`: the bytes of a string value, or `None`
    /// for anything else.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_string tested=json_differential
    pub fn string(&self) -> (r: Option<&[u8]>) {
        match self {
            Variant::String(s) => Some(s.as_slice()),
            _ => None,
        }
    }

    /// `sd_json_variant_boolean()`: the value of a boolean, and false for
    /// anything else.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_boolean tested=json_differential
    pub fn boolean(&self) -> bool {
        match self {
            Variant::Boolean(b) => *b,
            _ => false,
        }
    }

    /// `sd_json_variant_integer()`: the value of a number as a signed
    /// integer, when it fits and survives the conversion, and zero
    /// otherwise.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_integer tested=json_differential
    pub fn integer(&self) -> i64 {
        match self {
            Variant::Integer(i) => *i,
            Variant::Unsigned(u) =>
                if *u <= i64::MAX as u64 {
                    *u as i64
                } else {
                    0
                },
            Variant::Real(d) => {
                let converted = real_as_i64(*d);
                if (converted as f64) == *d {
                    converted
                } else {
                    0
                }
            }
            _ => 0,
        }
    }

    /// `sd_json_variant_unsigned()`: the value of a number as an unsigned
    /// integer, when it fits and survives the conversion, and zero
    /// otherwise.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_unsigned tested=json_differential
    pub fn unsigned(&self) -> u64 {
        match self {
            Variant::Integer(i) =>
                if *i >= 0 {
                    *i as u64
                } else {
                    0
                },
            Variant::Unsigned(u) => *u,
            Variant::Real(d) => {
                let converted = real_as_u64(*d);
                if (converted as f64) == *d {
                    converted
                } else {
                    0
                }
            }
            _ => 0,
        }
    }

    /// `sd_json_variant_real()`: the value of a number as a real, when it
    /// survives the conversion, and zero otherwise.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_real tested=json_differential
    pub fn real(&self) -> f64 {
        match self {
            Variant::Real(d) => *d,
            Variant::Integer(i) => {
                let converted = *i as f64;
                if real_as_i64(converted) == *i {
                    converted
                } else {
                    0.0f64
                }
            }
            Variant::Unsigned(u) => {
                let converted = *u as f64;
                if real_as_u64(converted) == *u {
                    converted
                } else {
                    0.0f64
                }
            }
            _ => 0.0f64,
        }
    }

    /// `sd_json_variant_is_sorted()`: true unless this is an object with
    /// more than one key whose keys are not in strictly ascending `strcmp`
    /// order. Only the top level is looked at.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_is_sorted tested=json_differential
    pub fn is_sorted(&self) -> bool {
        match self {
            Variant::Object(e) => {
                let n = e.len();
                let pairs = n / 2;
                let mut p = 1;
                while p < pairs
                    invariant
                        1 <= p,
                        pairs == n / 2,
                        n == e.len(),
                    decreases pairs - p,
                {
                    assert(2 * p < n);
                    let prev: &[u8] = match &e[2 * p - 2] {
                        Variant::String(s) => s.as_slice(),
                        _ => [].as_slice(),
                    };
                    let cur: &[u8] = match &e[2 * p] {
                        Variant::String(s) => s.as_slice(),
                        _ => [].as_slice(),
                    };
                    if compare(prev, cur) != Ordering::Less {
                        return false;
                    }
                    p += 1;
                }
                true
            }
            _ => true,
        }
    }

    /// `sd_json_variant_strv()`: the strings of an array of strings. An
    /// array with a non-string element gives `EINVAL`; so does a value
    /// that is neither null nor an array. Null, like `NULL`, gives the
    /// empty list.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_strv tested=json_differential
    pub fn strv(&self) -> (r: Result<Vec<Vec<u8>>, i32>) {
        if self.is_null() {
            return Ok(Vec::new());
        }
        match self {
            Variant::Array(e) => {
                let n = e.len();
                let mut out: Vec<Vec<u8>> = Vec::new();
                let mut i = 0;
                while i < n
                    invariant
                        i <= n,
                        n == e.len(),
                    decreases n - i,
                {
                    match &e[i] {
                        Variant::String(s) => out.push(to_vec(s.as_slice())),
                        _ => return Err(EINVAL),
                    }
                    i += 1;
                }
                Ok(out)
            }
            _ => Err(EINVAL),
        }
    }
}

} // verus!

#[cfg(test)]
mod tests {
    #![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
    use super::*;

    fn roundtrip(text: &str) -> String {
        let p = parse(text.as_bytes(), 0);
        String::from_utf8(format(&p.result.unwrap(), 0).unwrap()).unwrap()
    }

    #[test]
    fn values() {
        assert_eq!(roundtrip(" [1, -2 ,\"a\\u00e9\\n\", true,null,{ \"k\" : [] }] "), "[1,-2,\"aé\\n\",true,null,{\"k\":[]}]");
        assert_eq!(roundtrip("18446744073709551615"), "18446744073709551615");
        assert_eq!(roundtrip("-9223372036854775808"), "-9223372036854775808");
        assert_eq!(roundtrip("\"\\ud83d\\ude00\""), "\"\u{1f600}\"");
        assert_eq!(roundtrip("1e999"), "null");
    }

    #[test]
    fn errors() {
        assert_eq!(parse(b"", 0), Parsed { result: Err(ENODATA), position: None });
        assert_eq!(parse(b"[1,]", 0).result, Err(EINVAL));
        assert_eq!(parse(b"{\"a\":1,\"a\":2}", 0).result, Err(ENOTUNIQ));
        assert_eq!(parse(b"\"\\uffff\"", 0).result, Err(EUCLEAN));
        assert_eq!(parse(b"[]", PARSE_MUST_BE_OBJECT).result, Err(EINVAL));
        assert_eq!(parse(b"\n\n  x", 0).position, Some((3, 3)));
        assert_eq!(format(&Variant::Null, FORMAT_OFF), Err(ENOEXEC));
    }

    #[test]
    fn pretty() {
        let v = parse(b"{\"a\":[1,{}],\"b\":\"x\"}", 0).result.unwrap();
        assert_eq!(
            String::from_utf8(format(&v, FORMAT_PRETTY).unwrap()).unwrap(),
            "{\n\t\"a\" : [\n\t\t1,\n\t\t{}\n\t],\n\t\"b\" : \"x\"\n}\n"
        );
    }

    fn nested(open: &str, close: &str, n: usize) -> Vec<u8> {
        (open.repeat(n) + "0" + &close.repeat(n)).into_bytes()
    }

    /// A value is dropped by a call for each level. Verus says nothing
    /// about the stack that takes; the limit on the levels has to keep it
    /// small. Half a megabyte is a quarter of what Rust gives a thread and
    /// a 16th of the usual main stack; with optimization less than 192 KiB
    /// do. Copying and comparing take more, but fit a thread.
    #[test]
    fn deepest_value_needs_little_stack() {
        for (open, close) in [("[", "]"), ("{\"a\":", "}")] {
            let text = nested(open, close, DEPTH_MAX);
            let run = move || {
                let v = parse(&text, 0).result.unwrap();
                assert_eq!(format(&v, 0).unwrap(), text);
                drop(v);
            };
            std::thread::Builder::new().stack_size(512 * 1024).spawn(run).unwrap().join().unwrap();
            assert_eq!(parse(&nested(open, close, DEPTH_MAX + 1), 0).result, Err(ELNRNG));
            let copy = || {
                let v = parse(&nested(open, close, DEPTH_MAX), 0).result.unwrap();
                assert!(v.clone() == v);
            };
            std::thread::scope(|s| s.spawn(copy).join().unwrap());
        }
        // Refused with the deepest value in hand.
        let mut text = nested("[", "]", DEPTH_MAX);
        text.push(b'x');
        let run = move || assert_eq!(parse(&text, 0).result, Err(EINVAL));
        std::thread::Builder::new().stack_size(512 * 1024).spawn(run).unwrap().join().unwrap();
    }
}
