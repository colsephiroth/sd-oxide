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

// port: src/basic/siphash24.c sipround tested=name_differential
// port: src/basic/siphash24.c rotate_left tested=name_differential
fn round(s: State) -> State {
    let v0 = s.v0.wrapping_add(s.v1);
    let v1 = s.v1;
    let v2 = s.v2;
    let v3 = s.v3;
    let v1 = v1.rotate_left(13);
    let v1 = v1 ^ v0;
    let v0 = v0.rotate_left(32);
    let v2 = v2.wrapping_add(v3);
    let v3 = v3.rotate_left(16);
    let v3 = v3 ^ v2;
    let v0 = v0.wrapping_add(v3);
    let v3 = v3.rotate_left(21);
    let v3 = v3 ^ v0;
    let v2 = v2.wrapping_add(v1);
    let v1 = v1.rotate_left(17);
    let v1 = v1 ^ v2;
    let v2 = v2.rotate_left(32);
    State { v0, v1, v2, v3 }
}

fn compress(s: State, m: u64) -> State {
    let s = State { v0: s.v0, v1: s.v1, v2: s.v2, v3: s.v3 ^ m };
    let s = round(round(s));
    State { v0: s.v0 ^ m, v1: s.v1, v2: s.v2, v3: s.v3 }
}

/// The `n` bytes at `b[from..]`, at most eight, as a little-endian number.
fn le64(b: &[u8], from: usize, n: usize) -> u64
    requires
        n <= 8,
        from + n <= b.len(),
{
    let mut v: u64 = 0;
    let mut k: usize = 0;
    while k < n
        invariant
            k <= n <= 8,
            from + n <= b.len(),
        decreases n - k,
    {
        v |= (b[from + k] as u64) << (8 * k as u64);
        k += 1;
    }
    v
}

/// `siphash24()` of `input` followed by the bytes of `tail`, at most seven.
/// The length that goes into the last block is that of both together.
// port: src/basic/siphash24.c siphash24_init_inline tested=name_differential
// port: src/basic/siphash24.c siphash24_compress_inline partial
// port: src/basic/siphash24.c siphash24_finalize_inline partial
fn siphash24_parts(input: &[u8], tail: &[u8], key: &[u8; 16]) -> u64
    requires
        tail.len() < 8,
{
    let k0 = le64(key, 0, 8);
    let k1 = le64(key, 8, 8);
    let mut s = State {
        v0: 0x736f_6d65_7073_6575 ^ k0,
        v1: 0x646f_7261_6e64_6f6d ^ k1,
        v2: 0x6c79_6765_6e65_7261 ^ k0,
        v3: 0x7465_6462_7974_6573 ^ k1,
    };

    let mut i: usize = 0;
    while input.len() - i >= 8
        invariant
            i <= input.len(),
        decreases input.len() - i,
    {
        s = compress(s, le64(input, i, 8));
        i += 8;
    }
    // What is left of `input`, then `tail`: one more full block if the two
    // fill it, and the last block, which holds the remaining bytes and the
    // length's low byte.
    let rest = input.len() - i;
    let mut last: [u8; 16] = [0u8; 16];
    let mut k: usize = 0;
    while k < rest
        invariant
            k <= rest < 8,
            i + rest == input.len(),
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
        decreases tail.len() - j,
    {
        last[rest + j] = tail[j];
        j += 1;
    }
    let total = rest + tail.len();
    let mut at: usize = 0;
    if total >= 8 {
        s = compress(s, le64(&last, 0, 8));
        at = 8;
    }
    let low = ((input.len() % 256 + tail.len()) % 256) as u64;
    let b = le64(&last, at, total - at) | (low << 56);
    s = compress(s, b);

    s = State { v0: s.v0, v1: s.v1, v2: s.v2 ^ 0xff, v3: s.v3 };
    s = round(round(round(round(s))));
    s.v0 ^ s.v1 ^ s.v2 ^ s.v3
}

/// `siphash24_string()`: note that upstream hashes the string together
/// with its terminating NUL.
// port: src/basic/siphash24.c siphash24_string tested=name_differential
pub(crate) fn siphash24_string(s: &[u8], key: &[u8; 16]) -> u64 {
    let nul: [u8; 1] = [0];
    siphash24_parts(s, &nul, key)
}

/// `siphash24()` over the bytes of `s`.
// port: src/basic/siphash24.c siphash24
pub(crate) fn siphash24(s: &[u8], key: &[u8; 16]) -> u64 {
    let none: [u8; 0] = [];
    siphash24_parts(s, &none, key)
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
