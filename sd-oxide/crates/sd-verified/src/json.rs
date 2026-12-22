// SPDX-License-Identifier: LGPL-2.1-or-later
//! JSON text: the tokenizer, the parser and the formatter of systemd
//! v263's `src/libsystemd/sd-json/sd-json.c`, on a value type of its own
//! ([`Variant`]). This is the text layer of sd-json only: no
//! `sd_json_variant` object, no reference counts, no source positions kept
//! in the values, no sensitive marking, and no entry point of
//! `libsystemd.so.0` yet.
//!
//! The first half sits in `verus!` and is checked by [Verus]: the string
//! and number scanners, the position counter and the tokenizer. Verus
//! proves, for all inputs:
//!
//! - nothing there panics: every index is in bounds, no arithmetic
//!   overflows, every loop ends;
//! - a string, a number or a token that is accepted ends after where it
//!   started and within the input, so the parser's loop moves forward;
//! - [`format_string`] writes no byte below 0x20 and leaves what was
//!   written before alone, so a string is one line of text without a raw
//!   control character but DEL, which upstream writes raw too;
//! - an integer that [`scan_number`] returns was accumulated without
//!   overflow; where upstream's check finds one, the number is a real.
//!
//! Not proved, and plain Rust below the `verus!` block: the value of a
//! real number ([`real_value`], floating point arithmetic in upstream's
//! order of operations), the parser's state machine ([`parse`]), and the
//! formatter ([`format`]). That [`format`] writes text that [`parse`]
//! reads back as the same value is not proved either, and is not true of
//! upstream: a DEL in a string is written raw and refused when read, and
//! a real can come back a few units in the last place off
//! (`docs/upstream-issues.md`, entries 32 and 33). All of it is
//! compared with v263 by `crates/libsystemd/tests/json_differential.rs`.
//!
//! The input is bytes without a NUL, as a C string has them; [`parse`]
//! stops at the first NUL like the C code it follows.
//!
//! To check: `tools/verus.sh`.
//!
//! [Verus]: https://github.com/verus-lang/verus
#![allow(
    clippy::indexing_slicing,
    clippy::manual_range_contains,
    clippy::collapsible_else_if,
    clippy::collapsible_if,
    clippy::needless_return,
    clippy::manual_is_ascii_check,
    clippy::assign_op_pattern,
    clippy::question_mark
)]

use crate::ascii::{is_ws, starts_with};
use crate::hex::{hexchar, unhexchar};
use crate::utf8::{char_len, push_utf8, utf8_valid};
use vstd::prelude::*;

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

verus! {

/// `EINVAL`
pub const EINVAL: i32 = 22;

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

} // verus!

/// A JSON value. An object is its keys and values in turn, in the order
/// of the text; every key is a [`Variant::String`], and no key is there
/// twice. A real is never NaN or infinite.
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

impl Variant {
    /// `sd_json_variant_new_real()`: NaN and the infinities become null,
    /// and both zeros the positive one.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_new_real partial
    pub fn real(d: f64) -> Variant {
        if d.is_nan() || d.is_infinite() {
            Variant::Null
        } else if d == 0.0 {
            Variant::Real(0.0)
        } else {
            Variant::Real(d)
        }
    }

    /// `sd_json_variant_new_stringn()` for bytes without a NUL: they must
    /// be valid UTF-8.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_new_stringn partial
    pub fn string(s: Vec<u8>) -> Result<Variant, i32> {
        if s.contains(&0) {
            return Err(EINVAL);
        }
        if !s.is_empty() && !utf8_valid(&s) {
            return Err(EUCLEAN);
        }
        Ok(Variant::String(s))
    }

    /// `sd_json_variant_new_object()`: keys and values in turn. Every key
    /// must be a string and different from the others.
    // port: src/libsystemd/sd-json/sd-json.c sd_json_variant_new_object partial
    // port: src/libsystemd/sd-json/sd-json.c json_object_keys_unique tested=json_differential
    pub fn object(elements: Vec<Variant>) -> Result<Variant, i32> {
        if elements.len() % 2 != 0 {
            return Err(EINVAL);
        }
        let mut keys: Vec<&[u8]> = Vec::with_capacity(elements.len() / 2);
        let mut sorted = true;
        for pair in elements.chunks(2) {
            let Some(Variant::String(k)) = pair.first() else {
                return Err(EINVAL);
            };
            if keys.last().is_some_and(|prev| k.as_slice() <= *prev) {
                sorted = false;
            }
            keys.push(k);
        }
        // Keys in strictly rising order are all different; only the
        // others are looked at again.
        if !sorted {
            keys.sort_unstable();
            if keys.windows(2).any(|w| w.first() == w.get(1)) {
                return Err(ENOTUNIQ);
            }
        }
        Ok(Variant::Object(elements))
    }
}

/// `xexp10i()`: ten to the power of `n`, by repeated multiplication from a
/// table that ends at 1e22, 0 or infinity beyond 308.
// port: src/basic/math-util.c xexp10i tested=json_differential
fn xexp10i(n: i32) -> f64 {
    const TABLE: [f64; 23] = [
        1e0, 1e1, 1e2, 1e3, 1e4, 1e5, 1e6, 1e7, 1e8, 1e9, 1e10, 1e11, 1e12, 1e13, 1e14, 1e15, 1e16, 1e17, 1e18, 1e19, 1e20, 1e21, 1e22,
    ];
    let negative = n < 0;
    let k = n.unsigned_abs();
    if k > 308 {
        return if negative { 0.0 } else { f64::INFINITY };
    }
    let mut r = TABLE.get(k as usize).copied().unwrap_or(1e22);
    let mut i = 22;
    while i < k {
        r *= 10.0;
        i += 1;
    }
    if negative {
        1.0 / r
    } else {
        r
    }
}

/// The value `json_parse_number()` gives the real number in `token`, which
/// [`scan_number`] has accepted: the digits before the point, the digits
/// after it and the exponent are each summed up in a `double`, and then
/// combined, in upstream's order of operations. This is not the nearest
/// `double` to the decimal number.
// port: src/libsystemd/sd-json/sd-json.c json_parse_number tested=json_differential
pub fn real_value(token: &[u8]) -> f64 {
    let mut bytes = token.iter().copied().peekable();
    let negative = bytes.next_if_eq(&b'-').is_some();
    let (mut x, mut y, mut shift, mut exponent) = (0.0f64, 0.0f64, 1.0f64, 0.0f64);
    while let Some(d) = bytes.next_if(u8::is_ascii_digit) {
        x = 10.0 * x + f64::from(d - b'0');
    }
    if bytes.next_if_eq(&b'.').is_some() {
        while let Some(d) = bytes.next_if(u8::is_ascii_digit) {
            y = 10.0 * y + f64::from(d - b'0');
            shift *= 10.0;
        }
    }
    let mut exponent_negative = false;
    if bytes.next_if(|b| matches!(b, b'e' | b'E')).is_some() {
        if bytes.next_if_eq(&b'-').is_some() {
            exponent_negative = true;
        } else {
            let _ = bytes.next_if_eq(&b'+');
        }
        while let Some(d) = bytes.next_if(u8::is_ascii_digit) {
            exponent = 10.0 * exponent + f64::from(d - b'0');
        }
    }
    // Clamped before the conversion, as upstream does.
    let e: i32 = if exponent > f64::from(i32::MAX) { i32::MAX } else { exponent as i32 };
    ((if negative { -1.0 } else { 1.0 }) * (x + (y / shift))) * xexp10i(if exponent_negative { -e } else { e })
}

/// `SD_JSON_PARSE_MUST_BE_OBJECT`
pub const PARSE_MUST_BE_OBJECT: u32 = 1 << 1;
/// `SD_JSON_PARSE_MUST_BE_ARRAY`
pub const PARSE_MUST_BE_ARRAY: u32 = 1 << 2;

/// `JsonExpect`, as far as parsing uses it.
#[derive(Clone, Copy, PartialEq, Eq)]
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

impl Expect {
    fn takes_value(self) -> bool {
        matches!(self, Expect::Toplevel | Expect::ObjectValue | Expect::ArrayFirstElement | Expect::ArrayNextElement)
    }

    /// What follows a value read in this state.
    fn after_value(self) -> Expect {
        match self {
            Expect::Toplevel => Expect::End,
            Expect::ObjectFirstKey | Expect::ObjectNextKey => Expect::ObjectColon,
            Expect::ObjectValue => Expect::ObjectComma,
            _ => Expect::ArrayComma,
        }
    }
}

/// `JsonStack`
struct Frame {
    expect: Expect,
    elements: Vec<Variant>,
}

/// What [`parse`] returns.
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

/// `sd_json_parse()`: the value `input` holds, up to its first NUL.
/// `flags` are `PARSE_MUST_BE_OBJECT` and `PARSE_MUST_BE_ARRAY`.
// port: src/libsystemd/sd-json/sd-json.c sd_json_parse partial
// port: src/libsystemd/sd-json/sd-json.c sd_json_parse_with_source partial
// port: src/libsystemd/sd-json/sd-json.c json_parse_internal partial
pub fn parse(input: &[u8], flags: u32) -> Parsed {
    let s = input.split(|&b| b == 0).next().unwrap_or_default();
    if s.is_empty() {
        return Parsed { result: Err(ENODATA), position: None };
    }
    let mut lx = Lexer { pos: 0, post: false, line: 1, column: 1 };
    let result = parse_internal(s, flags, &mut lx);
    Parsed { result, position: Some((lx.line, lx.column)) }
}

fn parse_internal(s: &[u8], flags: u32, lx: &mut Lexer) -> Result<Variant, i32> {
    let must_be_object = flags & PARSE_MUST_BE_OBJECT != 0;
    let must_be_array = flags & PARSE_MUST_BE_ARRAY != 0;
    let mut stack: Vec<Frame> = vec![Frame { expect: Expect::Toplevel, elements: Vec::new() }];
    loop {
        let (token, _, _) = tokenize(s, lx)?;
        let n_stack = stack.len();
        let Some(current) = stack.last_mut() else {
            return Err(EINVAL);
        };
        let scalar_allowed = current.expect.takes_value() && !(n_stack == 1 && (must_be_object || must_be_array));
        let add = match token {
            Token::End => {
                if current.expect != Expect::End {
                    return Err(EINVAL);
                }
                return current.elements.pop().ok_or(EINVAL);
            }
            Token::Colon => {
                if current.expect != Expect::ObjectColon {
                    return Err(EINVAL);
                }
                current.expect = Expect::ObjectValue;
                None
            }
            Token::Comma => {
                current.expect = match current.expect {
                    Expect::ObjectComma => Expect::ObjectNextKey,
                    Expect::ArrayComma => Expect::ArrayNextElement,
                    _ => return Err(EINVAL),
                };
                None
            }
            Token::ObjectOpen | Token::ArrayOpen => {
                let object = matches!(token, Token::ObjectOpen);
                if !current.expect.takes_value() {
                    return Err(EINVAL);
                }
                if n_stack == 1 && (if object { must_be_array && !must_be_object } else { must_be_object && !must_be_array }) {
                    return Err(EINVAL);
                }
                // n_stack includes the top level entry.
                if n_stack > DEPTH_MAX {
                    return Err(ELNRNG);
                }
                current.expect = current.expect.after_value();
                stack.push(Frame {
                    expect: if object { Expect::ObjectFirstKey } else { Expect::ArrayFirstElement },
                    elements: Vec::new(),
                });
                None
            }
            Token::ObjectClose => {
                if !matches!(current.expect, Expect::ObjectFirstKey | Expect::ObjectComma) {
                    return Err(EINVAL);
                }
                let frame = stack.pop().ok_or(EINVAL)?;
                Some(Variant::object(frame.elements)?)
            }
            Token::ArrayClose => {
                if !matches!(current.expect, Expect::ArrayFirstElement | Expect::ArrayComma) {
                    return Err(EINVAL);
                }
                let frame = stack.pop().ok_or(EINVAL)?;
                Some(Variant::Array(frame.elements))
            }
            Token::String(string) => {
                let key = matches!(current.expect, Expect::ObjectFirstKey | Expect::ObjectNextKey);
                if !(key || current.expect.takes_value()) || (n_stack == 1 && (must_be_object || must_be_array)) {
                    return Err(EINVAL);
                }
                let v = Variant::string(string)?;
                current.expect = current.expect.after_value();
                Some(v)
            }
            Token::Real(from, to) => {
                if !scalar_allowed {
                    return Err(EINVAL);
                }
                current.expect = current.expect.after_value();
                Some(Variant::real(real_value(s.get(from..to).unwrap_or_default())))
            }
            Token::Integer(i) => {
                if !scalar_allowed {
                    return Err(EINVAL);
                }
                current.expect = current.expect.after_value();
                Some(Variant::Integer(i))
            }
            Token::Unsigned(u) => {
                if !scalar_allowed {
                    return Err(EINVAL);
                }
                current.expect = current.expect.after_value();
                Some(Variant::Unsigned(u))
            }
            Token::Boolean(b) => {
                if !scalar_allowed {
                    return Err(EINVAL);
                }
                current.expect = current.expect.after_value();
                Some(Variant::Boolean(b))
            }
            Token::Null => {
                if !scalar_allowed {
                    return Err(EINVAL);
                }
                current.expect = current.expect.after_value();
                Some(Variant::Null)
            }
        };
        if let Some(v) = add {
            match stack.last_mut() {
                Some(frame) => frame.elements.push(v),
                None => return Err(EINVAL),
            }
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

/// `printf("%.*e", DECIMAL_DIG, d)` in the C locale: the exact decimal
/// value of `d`, rounded to that many digits after the first.
fn format_real(out: &mut Vec<u8>, d: f64) {
    let text = format!("{:.*e}", DECIMAL_DIG, d);
    // Rust writes the exponent as it is; C with a sign and two digits.
    let (mantissa, exponent) = text.split_once('e').unwrap_or((text.as_str(), "0"));
    let (sign, digits) = match exponent.strip_prefix('-') {
        Some(rest) => ('-', rest),
        None => ('+', exponent),
    };
    out.extend_from_slice(mantissa.as_bytes());
    out.push(b'e');
    out.push(sign as u8);
    if digits.len() < 2 {
        out.push(b'0');
    }
    out.extend_from_slice(digits.as_bytes());
}

/// `json_format()` without colors, sources and censoring. It keeps its
/// own stack, so that a deep value costs memory and no call depth.
// port: src/libsystemd/sd-json/sd-json.c json_format partial
fn format_into(out: &mut Vec<u8>, root: &Variant, pretty: bool) {
    let mut stack: Vec<(&Variant, usize)> = Vec::new();
    let mut next = Some(root);
    loop {
        if let Some(v) = next.take() {
            match v {
                Variant::Null => out.extend_from_slice(b"null"),
                Variant::Boolean(true) => out.extend_from_slice(b"true"),
                Variant::Boolean(false) => out.extend_from_slice(b"false"),
                Variant::Integer(i) => out.extend_from_slice(i.to_string().as_bytes()),
                Variant::Unsigned(u) => out.extend_from_slice(u.to_string().as_bytes()),
                Variant::Real(d) => format_real(out, *d),
                Variant::String(s) => format_string(out, s),
                Variant::Array(e) if e.is_empty() => out.extend_from_slice(b"[]"),
                Variant::Object(e) if e.is_empty() => out.extend_from_slice(b"{}"),
                Variant::Array(_) | Variant::Object(_) => {
                    out.push(if matches!(v, Variant::Array(_)) { b'[' } else { b'{' });
                    if pretty {
                        out.push(b'\n');
                    }
                    stack.push((v, 0));
                }
            }
        }
        let depth = stack.len();
        let Some((container, index)) = stack.last_mut() else {
            return;
        };
        let (elements, object) = match container {
            Variant::Object(e) => (e, true),
            Variant::Array(e) => (e, false),
            _ => return,
        };
        let Some(element) = elements.get(*index) else {
            // The end of this one.
            stack.pop();
            if pretty {
                out.push(b'\n');
                out.resize(out.len() + depth - 1, b'\t');
            }
            out.push(if object { b'}' } else { b']' });
            continue;
        };
        if object && *index % 2 == 1 {
            out.extend_from_slice(if pretty { b" : " } else { b":" });
        } else {
            if *index > 0 {
                out.push(b',');
                if pretty {
                    out.push(b'\n');
                }
            }
            if pretty {
                out.resize(out.len() + depth, b'\t');
            }
        }
        *index += 1;
        next = Some(element);
    }
}

/// `sd_json_variant_format()`: the text of `v`. `flags` are the
/// `FORMAT_*` above; the automatic ones, colors, sources and censoring are
/// not there.
// port: src/libsystemd/sd-json/sd-json.c sd_json_variant_format partial
// port: src/libsystemd/sd-json/sd-json.c sd_json_variant_dump partial
pub fn format(v: &Variant, flags: u32) -> Result<Vec<u8>, i32> {
    if flags & FORMAT_OFF != 0 {
        return Err(ENOEXEC);
    }
    let mut out = Vec::new();
    if flags & FORMAT_SSE != 0 {
        out.extend_from_slice(b"data: ");
    }
    if flags & FORMAT_SEQ != 0 {
        // ASCII Record Separator
        out.push(0x1e);
    }
    format_into(&mut out, v, flags & FORMAT_PRETTY != 0);
    if flags & (FORMAT_PRETTY | FORMAT_SEQ | FORMAT_SSE | FORMAT_NEWLINE) != 0 {
        out.push(b'\n');
    }
    if flags & FORMAT_SSE != 0 {
        out.push(b'\n');
    }
    Ok(out)
}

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
}
