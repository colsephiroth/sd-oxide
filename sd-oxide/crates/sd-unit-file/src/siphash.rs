// SPDX-License-Identifier: LGPL-2.1-or-later
//! SipHash-2-4 with a 64-bit result, as in systemd v263's
//! `src/basic/siphash24.c` (itself the CC0 reference implementation).
//! Unit names use it to shorten over-long names, see
//! `unit_name_hash_long()`.
//!
//! The code sits in `verus!`. Verus proves that it does not panic: every
//! index is in bounds, every shift is by less than 64 bits, every loop
//! ends. There is no specification of the hash value; the test below checks
//! the reference vectors.
#![allow(clippy::indexing_slicing)]

use vstd::prelude::*;

verus! {

struct State {
    v0: u64,
    v1: u64,
    v2: u64,
    v3: u64,
}

/// Wrapping 64-bit addition, as C's `+=` on `uint64_t`.
closed spec fn wadd(a: u64, b: u64) -> u64 {
    (a + b) as u64
}

/// Left rotation by `b` bits, `0 < b < 64`, as `rotate_left`.
closed spec fn rotl(x: u64, b: u32) -> u64 {
    (x << b) | (x >> ((64 - b) as u32))
}

/// `wrapping_add` computes [`wadd`].
proof fn lemma_wadd(a: u64, b: u64)
    ensures
        a.wrapping_add(b) == wadd(a, b),
{
    assert(a.wrapping_add(b) == (add(a, b) as u64)) by (bit_vector);
}

/// `rotate_left` by `b` in `0 < b < 64` computes [`rotl`].
proof fn lemma_rotl(x: u64, b: u32)
    requires
        0 < b < 64,
    ensures
        x.rotate_left(b) == rotl(x, b),
{
    assert(0 < b < 64 ==> x.rotate_left(b) == ((x << b) | (x >> ((64 - b) as u32)))) by (bit_vector);
}

/// One `sipround` on the four state words, as the reference defines it.
closed spec fn spec_round(s: State) -> State {
    let v0 = wadd(s.v0, s.v1);
    let v1 = rotl(s.v1, 13);
    let v1 = v1 ^ v0;
    let v0 = rotl(v0, 32);
    let v2 = wadd(s.v2, s.v3);
    let v3 = rotl(s.v3, 16);
    let v3 = v3 ^ v2;
    let v0 = wadd(v0, v3);
    let v3 = rotl(v3, 21);
    let v3 = v3 ^ v0;
    let v2 = wadd(v2, v1);
    let v1 = rotl(v1, 17);
    let v1 = v1 ^ v2;
    let v2 = rotl(v2, 32);
    State { v0, v1, v2, v3 }
}

// port: src/basic/siphash24.c sipround tested=name_differential
// port: src/basic/siphash24.c rotate_left tested=name_differential
fn round(s: State) -> (r: State)
    ensures
        r == spec_round(s),
{
    proof {
        lemma_wadd(s.v0, s.v1);
        lemma_rotl(s.v1, 13);
    }
    let v0 = s.v0.wrapping_add(s.v1);
    let v1 = s.v1;
    let v2 = s.v2;
    let v3 = s.v3;
    let v1 = v1.rotate_left(13);
    let v1 = v1 ^ v0;
    proof {
        lemma_rotl(v0, 32);
        lemma_wadd(v2, v3);
    }
    let v0 = v0.rotate_left(32);
    let v2 = v2.wrapping_add(v3);
    proof {
        lemma_rotl(v3, 16);
    }
    let v3 = v3.rotate_left(16);
    let v3 = v3 ^ v2;
    proof {
        lemma_wadd(v0, v3);
    }
    let v0 = v0.wrapping_add(v3);
    proof {
        lemma_rotl(v3, 21);
    }
    let v3 = v3.rotate_left(21);
    let v3 = v3 ^ v0;
    proof {
        lemma_wadd(v2, v1);
    }
    let v2 = v2.wrapping_add(v1);
    proof {
        lemma_rotl(v1, 17);
    }
    let v1 = v1.rotate_left(17);
    let v1 = v1 ^ v2;
    proof {
        lemma_rotl(v2, 32);
    }
    let v2 = v2.rotate_left(32);
    State { v0, v1, v2, v3 }
}

/// One `m` block mixed into the state: two rounds around `v3 ^= m` and
/// `v0 ^= m`, as `siphash24_compress_inline` does for a full block.
closed spec fn spec_compress(s: State, m: u64) -> State {
    let s = State { v0: s.v0, v1: s.v1, v2: s.v2, v3: s.v3 ^ m };
    let s = spec_round(spec_round(s));
    State { v0: s.v0 ^ m, v1: s.v1, v2: s.v2, v3: s.v3 }
}

fn compress(s: State, m: u64) -> (r: State)
    ensures
        r == spec_compress(s, m),
{
    let s = State { v0: s.v0, v1: s.v1, v2: s.v2, v3: s.v3 ^ m };
    let s = round(round(s));
    State { v0: s.v0 ^ m, v1: s.v1, v2: s.v2, v3: s.v3 }
}

/// The first `n` bytes at `b[from..]`, at most eight, read little-endian:
/// the OR of `b[from + j] << (8 * j)` for `j` in `0..n`.
closed spec fn spec_le64(b: Seq<u8>, from: int, n: int) -> u64
    decreases n,
{
    if n <= 0 {
        0
    } else {
        spec_le64(b, from, n - 1) | ((b[from + n - 1] as u64) << ((8 * (n - 1)) as u64))
    }
}

/// The `n` bytes at `b[from..]`, at most eight, as a little-endian number.
fn le64(b: &[u8], from: usize, n: usize) -> (r: u64)
    requires
        n <= 8,
        from + n <= b.len(),
    ensures
        r == spec_le64(b@, from as int, n as int),
{
    let mut v: u64 = 0;
    let mut k: usize = 0;
    while k < n
        invariant
            k <= n <= 8,
            from + n <= b.len(),
            v == spec_le64(b@, from as int, k as int),
        decreases n - k,
    {
        assert(8 * (k as u64) == (8 * (k as int)) as u64);
        v |= (b[from + k] as u64) << (8 * k as u64);
        k += 1;
    }
    v
}

/// Reading `n <= 8` bytes little-endian depends only on those bytes: when
/// the `n` bytes at `b1[from1..]` match the `n` at `b2[from2..]`, the two
/// reads are equal.
proof fn lemma_le64_agree(b1: Seq<u8>, from1: int, b2: Seq<u8>, from2: int, n: int)
    requires
        0 <= n,
        0 <= from1,
        0 <= from2,
        from1 + n <= b1.len(),
        from2 + n <= b2.len(),
        forall|j: int| #![trigger b1[from1 + j]] #![trigger b2[from2 + j]]
            0 <= j < n ==> b1[from1 + j] == b2[from2 + j],
    ensures
        spec_le64(b1, from1, n) == spec_le64(b2, from2, n),
    decreases n,
{
    if n > 0 {
        lemma_le64_agree(b1, from1, b2, from2, n - 1);
        assert(b1[from1 + n - 1] == b2[from2 + n - 1]);
    }
}

/// The initial state of the reference: the four 64-bit constants
/// ("somepseudorandomlygeneratedbytes") X[O]Red with the two halves of the
/// key read little-endian, `siphash24_init_inline`.
closed spec fn spec_init(key: Seq<u8>) -> State {
    let k0 = spec_le64(key, 0, 8);
    let k1 = spec_le64(key, 8, 8);
    State {
        v0: 0x736f_6d65_7073_6575 ^ k0,
        v1: 0x646f_7261_6e64_6f6d ^ k1,
        v2: 0x6c79_6765_6e65_7261 ^ k0,
        v3: 0x7465_6462_7974_6573 ^ k1,
    }
}

/// The first `n` full 8-byte little-endian blocks of `data` mixed into `s`,
/// each by [`spec_compress`]: the compression loop of the reference.
closed spec fn spec_blocks(s: State, data: Seq<u8>, n: int) -> State
    decreases n,
{
    if n <= 0 {
        s
    } else {
        spec_compress(spec_blocks(s, data, n - 1), spec_le64(data, 8 * (n - 1), 8))
    }
}

/// `siphash24_finalize_inline`: `v2 ^= 0xff`, four rounds, XOR the words.
closed spec fn spec_finalize(s: State) -> u64 {
    let s = State { v0: s.v0, v1: s.v1, v2: s.v2 ^ 0xff, v3: s.v3 };
    let s = spec_round(spec_round(spec_round(spec_round(s))));
    s.v0 ^ s.v1 ^ s.v2 ^ s.v3
}

/// SipHash-2-4 of `data` under `key`, as the reference defines it: start
/// from [`spec_init`], compress every full 8-byte block, then compress a
/// final block holding the `data.len() % 8` leftover bytes with the low
/// byte of the length in its top byte, and [`spec_finalize`]. `key` is the
/// 16-byte key.
pub(crate) closed spec fn spec_siphash24(key: Seq<u8>, data: Seq<u8>) -> u64 {
    let s = spec_init(key);
    let nb = (data.len() / 8) as int;
    let s = spec_blocks(s, data, nb);
    let rem = (data.len() - 8 * nb) as int;
    let low = (data.len() % 256) as u64;
    let b = spec_le64(data, 8 * nb, rem) | (low << 56);
    let s = spec_compress(s, b);
    spec_finalize(s)
}

/// `siphash24()` of `input` followed by the bytes of `tail`, at most seven.
/// The length that goes into the last block is that of both together.
// port: src/basic/siphash24.c siphash24_init_inline tested=name_differential
// port: src/basic/siphash24.c siphash24_compress_inline partial
// port: src/basic/siphash24.c siphash24_finalize_inline partial
fn siphash24_parts(input: &[u8], tail: &[u8], key: &[u8; 16]) -> (r: u64)
    requires
        tail.len() < 8,
    ensures
        r == spec_siphash24(key@, input@ + tail@),
{
    let ghost msg = input@ + tail@;
    let k0 = le64(key, 0, 8);
    let k1 = le64(key, 8, 8);
    let mut s = State {
        v0: 0x736f_6d65_7073_6575 ^ k0,
        v1: 0x646f_7261_6e64_6f6d ^ k1,
        v2: 0x6c79_6765_6e65_7261 ^ k0,
        v3: 0x7465_6462_7974_6573 ^ k1,
    };
    assert(s == spec_init(key@));

    let mut i: usize = 0;
    while input.len() - i >= 8
        invariant
            i % 8 == 0,
            i <= input.len(),
            tail.len() < 8,
            msg == input@ + tail@,
            s == spec_blocks(spec_init(key@), msg, (i / 8) as int),
        decreases input.len() - i,
    {
        proof {
            assert forall|jj: int| #![trigger input@[i + jj]]
                0 <= jj < 8 implies input@[i + jj] == msg[i + jj] by {
                assert(i + jj < input@.len());
            }
            lemma_le64_agree(input@, i as int, msg, i as int, 8);
            assert((i + 8) / 8 == (i / 8) + 1) by (nonlinear_arith)
                requires i % 8 == 0;
            assert(8 * (i / 8) == i) by (nonlinear_arith)
                requires i % 8 == 0;
        }
        s = compress(s, le64(input, i, 8));
        i += 8;
    }
    // What is left of `input`, then `tail`: one more full block if the two
    // fill it, and the last block, which holds the remaining bytes and the
    // length's low byte.
    let rest = input.len() - i;
    let ghost q = (i / 8) as int;
    proof {
        assert(8 * (i / 8) == i) by (nonlinear_arith)
            requires i % 8 == 0;
        assert(8 * q == i);
    }
    let mut last: [u8; 16] = [0u8; 16];
    let mut k: usize = 0;
    while k < rest
        invariant
            k <= rest < 8,
            i + rest == input.len(),
            last@.len() == 16,
            forall|p: int| 0 <= p < k ==> last[p] == input@[i + p],
        decreases rest - k,
    {
        last[k] = input[i + k];
        k += 1;
    }
    let mut j: usize = 0;
    while j < tail.len()
        invariant
            j <= tail.len() < 8,
            rest < 8,
            i + rest == input.len(),
            last@.len() == 16,
            forall|p: int| 0 <= p < rest ==> last[p] == input@[i + p],
            forall|p: int| 0 <= p < j ==> last[rest + p] == tail@[p],
        decreases tail.len() - j,
    {
        last[rest + j] = tail[j];
        j += 1;
    }
    let total = rest + tail.len();
    let ghost dl = msg.len() as int;
    let ghost nb = (msg.len() / 8) as int;
    let ghost rem = (msg.len() - 8 * nb) as int;
    // `last[0..total]` is `msg[i..i+total]` (leftover input, then tail), and
    // `msg` is `8 * q + total` bytes long.
    proof {
        assert(8 * q == i) by (nonlinear_arith)
            requires i % 8 == 0, q == i / 8;
        assert(msg.len() == input.len() + tail.len());
        assert(dl == 8 * q + total);
        assert forall|p: int| 0 <= p < total implies last[p] == msg[i + p] by {
            if p < rest {
                assert(last[p] == input@[i + p]);
                assert(msg[i + p] == input@[i + p]);
            } else {
                assert(last[p] == tail@[p - rest]);
                assert(i + rest == input.len());
                assert(msg[i + p] == tail@[p - rest]);
            }
        }
    }
    let mut at: usize = 0;
    if total >= 8 {
        proof {
            lemma_le64_agree(last@, 0, msg, i as int, 8);
        }
        s = compress(s, le64(&last, 0, 8));
        at = 8;
        proof {
            assert(nb == q + 1) by (nonlinear_arith)
                requires dl == 8 * q + total, 8 <= total < 16, nb == dl / 8;
            assert(8 * nb == i + at);
            assert(rem == total - at);
            assert(spec_le64(msg, 8 * (nb - 1), 8) == spec_le64(msg, i as int, 8));
            assert(s == spec_blocks(spec_init(key@), msg, nb));
        }
    } else {
        proof {
            assert(nb == q) by (nonlinear_arith)
                requires dl == 8 * q + total, 0 <= total < 8, nb == dl / 8;
            assert(8 * nb == i + at);
            assert(rem == total - at);
            assert(s == spec_blocks(spec_init(key@), msg, nb));
        }
    }
    let low = ((input.len() % 256 + tail.len()) % 256) as u64;
    proof {
        assert(low == (msg.len() % 256) as u64) by (nonlinear_arith)
            requires
                dl == input.len() + tail.len(),
                dl == msg.len(),
                low == ((input.len() % 256 + tail.len()) % 256) as u64,
                tail.len() < 8;
        lemma_le64_agree(last@, at as int, msg, (i + at) as int, (total - at) as int);
    }
    let b = le64(&last, at, total - at) | (low << 56);
    proof {
        assert(b == spec_le64(msg, 8 * nb, rem) | (low << 56));
    }
    s = compress(s, b);
    assert(s == spec_compress(spec_blocks(spec_init(key@), msg, nb), b));

    s = State { v0: s.v0, v1: s.v1, v2: s.v2 ^ 0xff, v3: s.v3 };
    s = round(round(round(round(s))));
    let r = s.v0 ^ s.v1 ^ s.v2 ^ s.v3;
    assert(r == spec_siphash24(key@, msg));
    r
}

/// `siphash24_string()`: note that upstream hashes the string together
/// with its terminating NUL.
// port: src/basic/siphash24.c siphash24_string tested=name_differential
pub(crate) fn siphash24_string(s: &[u8], key: &[u8; 16]) -> (r: u64)
    ensures
        r == spec_siphash24(key@, s@ + seq![0u8]),
{
    let nul: [u8; 1] = [0];
    let r = siphash24_parts(s, &nul, key);
    proof {
        assert(nul@ =~= seq![0u8]);
    }
    r
}

/// `siphash24()` over the bytes of `s`.
// port: src/basic/siphash24.c siphash24
pub(crate) fn siphash24(s: &[u8], key: &[u8; 16]) -> (r: u64)
    ensures
        r == spec_siphash24(key@, s@),
{
    let none: [u8; 0] = [];
    let r = siphash24_parts(s, &none, key);
    proof {
        assert(s@ + none@ =~= s@);
    }
    r
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    /// `siphash24()`.
    fn siphash24(input: &[u8], key: &[u8; 16]) -> u64 {
        siphash24_parts(input, &[], key)
    }

    #[test]
    fn reference_vector() {
        // From the SipHash paper, appendix A: key 00..0f, message 00..0e.
        let key: [u8; 16] = std::array::from_fn(|i| i as u8);
        let msg: Vec<u8> = (0u8..15).collect();
        assert_eq!(siphash24(&msg, &key), 0xa129_ca61_49be_45e5);
        assert_eq!(siphash24(b"", &key), 0x726f_db47_dd0e_0e31);
        // siphash24_string() is siphash24() of the string and a NUL, for
        // every length of the last block.
        for len in 0..40 {
            let mut with_nul: Vec<u8> = (0..len).map(|i| (i * 7 + 1) as u8).collect();
            let s = with_nul.clone();
            with_nul.push(0);
            assert_eq!(siphash24_string(&s, &key), siphash24(&with_nul, &key), "{len}");
        }
    }
}
