// SPDX-License-Identifier: LGPL-2.1-or-later
//! Hexadecimal digits, ported from systemd v263's `hexchar()` and
//! `unhexchar()` in `src/basic/hexdecoct.c`.
//!
//! The code sits in `verus!` and is checked by [Verus]. Verus proves, for
//! all inputs:
//!
//! - nothing here panics;
//! - [`hexchar`] returns `hexchar_spec()` and [`unhexchar`]
//!   `unhexchar_spec()`;
//! - a digit written is a lower-case hex digit and reads back as its value
//!   (`lemma_hex_roundtrip`); the two halves of a byte are below 16 and
//!   make up the byte (`lemma_nibbles`);
//! - [`hexmem`] writes two digits for each byte, the higher half first.
//!
//! To check: `tools/verus.sh`.
//!
//! [Verus]: https://github.com/verus-lang/verus
// Verus proves the indexing in bounds, has no specification for
// `RangeInclusive::contains`, and the code is spelled the way the proofs
// follow it.
#![allow(
    clippy::indexing_slicing,
    clippy::manual_range_contains,
    clippy::byte_char_slices,
    clippy::collapsible_else_if,
    clippy::collapsible_if,
    clippy::if_same_then_else,
    clippy::len_zero,
    clippy::manual_is_ascii_check,
    clippy::needless_bool,
    clippy::needless_return,
    clippy::nonminimal_bool,
    clippy::question_mark
)]

use vstd::prelude::*;

verus! {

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

pub proof fn lemma_nibbles(c: u8)
    ensures
        c >> 4 < 16,
        c & 15 < 16,
        ((c >> 4) << 4) | (c & 15) == c,
{
    assert(c >> 4 < 16) by (bit_vector);
    assert(c & 15 < 16) by (bit_vector);
    assert(((c >> 4) << 4) | (c & 15) == c) by (bit_vector);
}

/// `hexchar()` for a value below 16.
// port: src/basic/hexdecoct.c hexchar tested=escape_differential
pub fn hexchar(n: u8) -> (r: u8)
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
pub fn unhexchar(c: u8) -> (r: Option<u8>)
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

/// A value below 16 is written as one of `0-9a-f` and reads back as itself.
pub proof fn lemma_hex_roundtrip(n: u8)
    requires
        n < 16,
    ensures
        unhexchar_spec(hexchar_spec(n)) == Some(n),
        (b'0' <= hexchar_spec(n) <= b'9') || (b'a' <= hexchar_spec(n) <= b'f'),
{
}

/// Bytes in hexadecimal, two digits each: `hexmem()`.
// port: src/basic/hexdecoct.c hexmem tested=settings_differential
pub fn hexmem(p: &[u8]) -> (r: Vec<u8>)
    ensures
        r.len() == 2 * p.len(),
        forall|i: int|
            0 <= i < p.len() ==> r[2 * i] == hexchar_spec((#[trigger] p[i]) >> 4) && r[2 * i + 1] == hexchar_spec(p[i] & 15),
{
    let mut out: Vec<u8> = Vec::new();
    let mut i = 0;
    while i < p.len()
        invariant
            i <= p.len(),
            out.len() == 2 * i,
            forall|k: int|
                0 <= k < i ==> out[2 * k] == hexchar_spec((#[trigger] p[k]) >> 4) && out[2 * k + 1] == hexchar_spec(
                    p[k] & 15,
                ),
        decreases p.len() - i,
    {
        proof {
            lemma_nibbles(p[i as int]);
        }
        out.push(hexchar(p[i] >> 4));
        out.push(hexchar(p[i] & 15));
        i += 1;
    }
    out
}

} // verus!
