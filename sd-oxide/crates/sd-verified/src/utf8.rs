// SPDX-License-Identifier: LGPL-2.1-or-later
//! UTF-8: `utf8_is_valid()`, `utf8_encoded_valid_unichar()`,
//! `unichar_is_valid()` and `utf8_encode_unichar()` of systemd v263's
//! `src/basic/utf8.c`.
//!
//! The code sits in `verus!` and is checked by [Verus]. Verus proves, for
//! all inputs:
//!
//! - nothing here panics: every index is in bounds, no arithmetic
//!   overflows, every loop ends;
//! - [`utf8_valid`] returns exactly `utf8_valid_spec()`: well-formed UTF-8
//!   as the Unicode standard's table of byte ranges defines it (table 3-7:
//!   no overlong forms, no surrogates, nothing above U+10FFFF), without
//!   NUL and without the noncharacters upstream refuses (U+FDD0..U+FDEF,
//!   U+xxFFFE, U+xxFFFF). The code decodes each character and checks its
//!   value the way upstream does; `lemma_two`, `lemma_three` and
//!   `lemma_four` show the two descriptions to be the same;
//! - [`unichar_is_valid`] returns `unichar_valid_spec()`;
//! - [`push_utf8`] appends exactly `utf8_spec()` of the code point, which
//!   is one to four bytes for everything below 0x200000 and nothing above
//!   (`lemma_utf8_len`);
//! - what [`utf8_valid`] accepts has no NUL (`lemma_utf8_no_nul`);
//! - what [`push_utf8`] writes for a valid, non-NUL code point is accepted
//!   by [`utf8_valid`] as one character and decodes (`decode_spec`) to that
//!   code point again (`lemma_utf8_round_trip`).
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

pub proof fn lemma_lead(b: u8)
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
pub proof fn lemma_two(b0: u8, b1: u8)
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
pub proof fn lemma_three(b0: u8, b1: u8, b2: u8)
    requires
        0xe0 <= b0 <= 0xef,
        0x80 <= b1 <= 0xbf,
        0x80 <= b2 <= 0xbf,
    ensures
        ({
            let u = ((b0 & 0x0f) as u32) << 12 | ((b1 & 0x3f) as u32) << 6 | (b2 & 0x3f) as u32;
            (u >= 0x800 && unichar_valid_spec(u)) == (three_ok(b0, b1, b2) && !nonchar3(b0, b1, b2))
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
pub proof fn lemma_four(b0: u8, b1: u8, b2: u8, b3: u8)
    requires
        0xf0 <= b0 <= 0xf7,
        0x80 <= b1 <= 0xbf,
        0x80 <= b2 <= 0xbf,
        0x80 <= b3 <= 0xbf,
    ensures
        ({
            let u = ((b0 & 0x07) as u32) << 18 | ((b1 & 0x3f) as u32) << 12 | ((b2 & 0x3f) as u32) << 6 | (b3
                & 0x3f) as u32;
            (u >= 0x1_0000 && unichar_valid_spec(u)) == (four_ok(b0, b1, b2, b3) && !nonchar4(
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
pub fn char_len(s: &[u8], i: usize) -> (n: usize)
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

/// Valid UTF-8 as this module takes it has no NUL.
pub proof fn lemma_utf8_no_nul(s: Seq<u8>, i: int)
    requires
        0 <= i,
        utf8_valid_spec(s, i),
    ensures
        forall|k: int| i <= k < s.len() ==> #[trigger] s[k] != 0,
    decreases s.len() - i,
{
    if i < s.len() {
        let n = char_len_spec(s, i);
        lemma_utf8_no_nul(s, i + n);
        assert forall|k: int| i <= k < s.len() implies #[trigger] s[k] != 0 by {
            assert(k < i + n ==> k == i || k == i + 1 || k == i + 2 || k == i + 3);
        }
    }
}

/// `unichar_is_valid()`.
pub open spec fn unichar_valid_spec(ch: u32) -> bool {
    ch < 0x11_0000 && (ch & 0xffff_f800) != 0xd800 && !(0xfdd0 <= ch <= 0xfdef) && (ch & 0xfffe) != 0xfffe
}

/// `utf8_encode_unichar()`.
pub open spec fn utf8_spec(g: u32) -> Seq<u8> {
    if g < 0x80 {
        seq![(g & 0x7f) as u8]
    } else if g < 0x800 {
        seq![(0xc0 | ((g >> 6) & 0x1f)) as u8, (0x80 | (g & 0x3f)) as u8]
    } else if g < 0x1_0000 {
        seq![(0xe0 | ((g >> 12) & 0x0f)) as u8, (0x80 | ((g >> 6) & 0x3f)) as u8, (0x80 | (g & 0x3f)) as u8]
    } else if g < 0x20_0000 {
        seq![
            (0xf0 | ((g >> 18) & 0x07)) as u8,
            (0x80 | ((g >> 12) & 0x3f)) as u8,
            (0x80 | ((g >> 6) & 0x3f)) as u8,
            (0x80 | (g & 0x3f)) as u8,
        ]
    } else {
        Seq::empty()
    }
}

/// `unichar_is_valid()`.
// port: src/basic/utf8.c unichar_is_valid tested=words_differential
pub fn unichar_is_valid(ch: u32) -> (r: bool)
    ensures
        r == unichar_valid_spec(ch),
{
    ch < 0x11_0000 && (ch & 0xffff_f800) != 0xd800 && !(0xfdd0 <= ch && ch <= 0xfdef) && (ch & 0xfffe) != 0xfffe
}

/// `utf8_encode_unichar()`.
// port: src/basic/utf8.c utf8_encode_unichar tested=words_differential
pub fn push_utf8(out: &mut Vec<u8>, g: u32)
    ensures
        final(out)@ == old(out)@ + utf8_spec(g),
{
    // The casts keep the low bits, as upstream's char assignments do.
    if g < 0x80 {
        out.push((g & 0x7f) as u8);
        assert(out@ =~= old(out)@ + utf8_spec(g));
    } else if g < 0x800 {
        out.push((0xc0 | ((g >> 6) & 0x1f)) as u8);
        out.push((0x80 | (g & 0x3f)) as u8);
        assert(out@ =~= old(out)@ + utf8_spec(g));
    } else if g < 0x1_0000 {
        out.push((0xe0 | ((g >> 12) & 0x0f)) as u8);
        out.push((0x80 | ((g >> 6) & 0x3f)) as u8);
        out.push((0x80 | (g & 0x3f)) as u8);
        assert(out@ =~= old(out)@ + utf8_spec(g));
    } else if g < 0x20_0000 {
        out.push((0xf0 | ((g >> 18) & 0x07)) as u8);
        out.push((0x80 | ((g >> 12) & 0x3f)) as u8);
        out.push((0x80 | ((g >> 6) & 0x3f)) as u8);
        out.push((0x80 | (g & 0x3f)) as u8);
        assert(out@ =~= old(out)@ + utf8_spec(g));
    } else {
        assert(out@ =~= old(out)@ + utf8_spec(g));
    }
}

/// A code point is written as one to four bytes, by its size; above
/// 0x1FFFFF nothing is written.
pub proof fn lemma_utf8_len(g: u32)
    ensures
        g < 0x80 ==> utf8_spec(g).len() == 1,
        0x80 <= g < 0x800 ==> utf8_spec(g).len() == 2,
        0x800 <= g < 0x1_0000 ==> utf8_spec(g).len() == 3,
        0x1_0000 <= g < 0x20_0000 ==> utf8_spec(g).len() == 4,
        g >= 0x20_0000 ==> utf8_spec(g).len() == 0,
{
}

/// The value of the character that starts at `s[i]`, decoded the way
/// `char_len_spec()` splits it: the inverse of [`utf8_spec`]. The branches
/// mirror [`char_len_spec`], but this reads the code point out of the bytes
/// rather than its length. For a sequence that is not a well-formed
/// character it is 0.
pub open spec fn decode_spec(s: Seq<u8>, i: int) -> u32 {
    let b0 = at(s, i);
    let b1 = at(s, i + 1);
    let b2 = at(s, i + 2);
    let b3 = at(s, i + 3);
    if 0x01 <= b0 <= 0x7f {
        b0 as u32
    } else if 0xc2 <= b0 <= 0xdf && cont(b1) {
        ((b0 & 0x1f) as u32) << 6 | (b1 & 0x3f) as u32
    } else if three_ok(b0, b1, b2) && !nonchar3(b0, b1, b2) {
        ((b0 & 0x0f) as u32) << 12 | ((b1 & 0x3f) as u32) << 6 | (b2 & 0x3f) as u32
    } else if four_ok(b0, b1, b2, b3) && !nonchar4(b1, b2, b3) {
        ((b0 & 0x07) as u32) << 18 | ((b1 & 0x3f) as u32) << 12 | ((b2 & 0x3f) as u32) << 6 | (b3 & 0x3f) as u32
    } else {
        0
    }
}

/// What [`push_utf8`] writes for a valid, non-NUL code point is accepted by
/// [`utf8_valid`] as one character and decodes to the same code point again:
/// `utf8_encode_unichar()` and `utf8_encoded_valid_unichar()` are inverse on
/// the code points `unichar_is_valid()` accepts.
pub proof fn lemma_utf8_round_trip(g: u32)
    requires
        g != 0,
        unichar_valid_spec(g),
    ensures
        char_len_spec(utf8_spec(g), 0) == utf8_spec(g).len(),
        utf8_valid_spec(utf8_spec(g), 0),
        decode_spec(utf8_spec(g), 0) == g,
{
    let s = utf8_spec(g);
    assert(g < 0x11_0000);
    if g < 0x80 {
        // One byte: b0 == g, in 0x01..=0x7f.
        assert(s.len() == 1);
        let b0 = s[0];
        assert(b0 == (g & 0x7f) as u8);
        assert(0x01 <= b0 <= 0x7f && b0 as u32 == g) by (bit_vector)
            requires
                0 < g < 0x80,
                b0 == (g & 0x7f) as u8,
        ;
        assert(at(s, 0) == b0);
    } else if g < 0x800 {
        // Two bytes.
        assert(s.len() == 2);
        let b0 = (0xc0 | ((g >> 6) & 0x1f)) as u8;
        let b1 = (0x80 | (g & 0x3f)) as u8;
        assert(s[0] == b0 && s[1] == b1);
        assert(0xc2 <= b0 <= 0xdf) by (bit_vector)
            requires
                0x80 <= g < 0x800,
                b0 == (0xc0 | ((g >> 6) & 0x1f)) as u8,
        ;
        assert(0x80 <= b1 <= 0xbf) by (bit_vector)
            requires
                b1 == (0x80 | (g & 0x3f)) as u8,
        ;
        assert(((b0 & 0x1f) as u32) << 6 | (b1 & 0x3f) as u32 == g) by (bit_vector)
            requires
                0x80 <= g < 0x800,
                b0 == (0xc0 | ((g >> 6) & 0x1f)) as u8,
                b1 == (0x80 | (g & 0x3f)) as u8,
        ;
        assert(at(s, 0) == b0 && at(s, 1) == b1);
    } else if g < 0x1_0000 {
        // Three bytes.
        assert(s.len() == 3);
        let b0 = (0xe0 | ((g >> 12) & 0x0f)) as u8;
        let b1 = (0x80 | ((g >> 6) & 0x3f)) as u8;
        let b2 = (0x80 | (g & 0x3f)) as u8;
        assert(s[0] == b0 && s[1] == b1 && s[2] == b2);
        assert(0xe0 <= b0 <= 0xef) by (bit_vector)
            requires
                0x800 <= g < 0x1_0000,
                b0 == (0xe0 | ((g >> 12) & 0x0f)) as u8,
        ;
        assert(0x80 <= b1 <= 0xbf) by (bit_vector)
            requires
                b1 == (0x80 | ((g >> 6) & 0x3f)) as u8,
        ;
        assert(0x80 <= b2 <= 0xbf) by (bit_vector)
            requires
                b2 == (0x80 | (g & 0x3f)) as u8,
        ;
        let u = ((b0 & 0x0f) as u32) << 12 | ((b1 & 0x3f) as u32) << 6 | (b2 & 0x3f) as u32;
        assert(u == g) by (bit_vector)
            requires
                0x800 <= g < 0x1_0000,
                b0 == (0xe0 | ((g >> 12) & 0x0f)) as u8,
                b1 == (0x80 | ((g >> 6) & 0x3f)) as u8,
                b2 == (0x80 | (g & 0x3f)) as u8,
                u == ((b0 & 0x0f) as u32) << 12 | ((b1 & 0x3f) as u32) << 6 | (b2 & 0x3f) as u32,
        ;
        // Round the value back through the validity equivalence: u == g is a
        // valid three-byte code point, so the byte pattern is well formed.
        lemma_three(b0, b1, b2);
        assert(at(s, 0) == b0 && at(s, 1) == b1 && at(s, 2) == b2);
        assert(three_ok(b0, b1, b2) && !nonchar3(b0, b1, b2));
    } else {
        // Four bytes.
        assert(0x1_0000 <= g < 0x11_0000);
        assert(s.len() == 4);
        let b0 = (0xf0 | ((g >> 18) & 0x07)) as u8;
        let b1 = (0x80 | ((g >> 12) & 0x3f)) as u8;
        let b2 = (0x80 | ((g >> 6) & 0x3f)) as u8;
        let b3 = (0x80 | (g & 0x3f)) as u8;
        assert(s[0] == b0 && s[1] == b1 && s[2] == b2 && s[3] == b3);
        assert(0xf0 <= b0 <= 0xf7) by (bit_vector)
            requires
                0x1_0000 <= g < 0x11_0000,
                b0 == (0xf0 | ((g >> 18) & 0x07)) as u8,
        ;
        assert(0x80 <= b1 <= 0xbf) by (bit_vector)
            requires
                b1 == (0x80 | ((g >> 12) & 0x3f)) as u8,
        ;
        assert(0x80 <= b2 <= 0xbf) by (bit_vector)
            requires
                b2 == (0x80 | ((g >> 6) & 0x3f)) as u8,
        ;
        assert(0x80 <= b3 <= 0xbf) by (bit_vector)
            requires
                b3 == (0x80 | (g & 0x3f)) as u8,
        ;
        let u = ((b0 & 0x07) as u32) << 18 | ((b1 & 0x3f) as u32) << 12 | ((b2 & 0x3f) as u32) << 6 | (b3
            & 0x3f) as u32;
        assert(u == g) by (bit_vector)
            requires
                0x1_0000 <= g < 0x11_0000,
                b0 == (0xf0 | ((g >> 18) & 0x07)) as u8,
                b1 == (0x80 | ((g >> 12) & 0x3f)) as u8,
                b2 == (0x80 | ((g >> 6) & 0x3f)) as u8,
                b3 == (0x80 | (g & 0x3f)) as u8,
                u == ((b0 & 0x07) as u32) << 18 | ((b1 & 0x3f) as u32) << 12 | ((b2 & 0x3f) as u32) << 6 | (b3
                    & 0x3f) as u32,
        ;
        lemma_four(b0, b1, b2, b3);
        assert(at(s, 0) == b0 && at(s, 1) == b1 && at(s, 2) == b2 && at(s, 3) == b3);
        assert(four_ok(b0, b1, b2, b3) && !nonchar4(b1, b2, b3));
        // b0 is above the three-byte lead range, so the earlier branches of
        // char_len_spec and decode_spec do not fire.
        assert(!three_ok(b0, b1, b2));
    }
    // The tail after the single character is empty, hence valid.
    let n = char_len_spec(s, 0);
    assert(utf8_valid_spec(s, n));
}

} // verus!
