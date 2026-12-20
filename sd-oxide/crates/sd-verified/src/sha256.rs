// SPDX-License-Identifier: LGPL-2.1-or-later
//! SHA-256 (FIPS 180-4), ported from systemd v263's
//! `src/fundamental/sha256.c`, which is glibc's implementation.
//!
//! The code sits in `verus!` and is checked by [Verus]. Verus proves, for
//! all inputs:
//!
//! - nothing here panics: every index is in bounds and the only arithmetic
//!   that can wrap is the arithmetic the standard defines modulo 2^32 and
//!   2^64, written with `wrapping_add`;
//! - the buffer of a [`Sha256`] always holds fewer than 64 bytes between
//!   calls (the type invariant `wf()`), and a digest is 32 bytes (its
//!   type).
//!
//! Not proved: that the digest is the SHA-256 of the input. There is no
//! functional specification of the hash here. That it computes SHA-256 is
//! tested: the FIPS 180 example vectors, the vectors of upstream's
//! `src/test/test-sha256.c`, a million `a`, and every split of a message
//! between two `update()` calls (`tests` below), and through HMAC the
//! vectors of RFC 4231 and a differential test against v263's
//! `sd_id128_get_app_specific()`.
//!
//! Differences from the C code, none visible in the result: the context
//! buffers 64 bytes, not 128, and the message length is kept in one `u64`;
//! upstream wraps at 2^64 bytes as well.
//!
//! To check: `tools/verus.sh`.
//!
//! [Verus]: https://github.com/verus-lang/verus
// Verus proves the indexing in bounds.
#![allow(clippy::indexing_slicing, clippy::needless_range_loop, clippy::manual_memcpy, clippy::new_without_default)]

use vstd::prelude::*;

verus! {

pub const DIGEST_SIZE: usize = 32;

pub const BLOCK_SIZE: usize = 64;

/// The constants of FIPS 180-4, 4.2.2.
fn k(t: usize) -> u32
    requires
        t < 64,
{
    let table: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
        0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
        0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
        0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
        0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
        0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
        0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
    ];
    table[t]
}

/// The state of a hash in progress: `struct sha256_ctx`.
pub struct Sha256 {
    h: [u32; 8],
    /// Bytes taken in so far, modulo 2^64.
    total: u64,
    /// The bytes not yet hashed, `buffer[..buflen]`.
    buffer: [u8; 64],
    buflen: usize,
}

/// The four bytes at `b[at..]` as a big-endian number.
fn be32(b: &[u8; 64], at: usize) -> u32
    requires
        at + 4 <= 64,
{
    ((b[at] as u32) << 24) | ((b[at + 1] as u32) << 16) | ((b[at + 2] as u32) << 8) | (b[at + 3] as u32)
}

/// One block into the state: FIPS 180-4, 6.2.2.
// port: src/fundamental/sha256.c sha256_process_block
fn process_block(h: [u32; 8], block: &[u8; 64]) -> [u32; 8] {
    let mut w: [u32; 64] = [0u32; 64];
    let mut t: usize = 0;
    while t < 16
        invariant
            t <= 16,
        decreases 16 - t,
    {
        w[t] = be32(block, 4 * t);
        t += 1;
    }
    while t < 64
        invariant
            16 <= t <= 64,
        decreases 64 - t,
    {
        let x = w[t - 2];
        let r1 = x.rotate_right(17) ^ x.rotate_right(19) ^ (x >> 10);
        let y = w[t - 15];
        let r0 = y.rotate_right(7) ^ y.rotate_right(18) ^ (y >> 3);
        w[t] = r1.wrapping_add(w[t - 7]).wrapping_add(r0).wrapping_add(w[t - 16]);
        t += 1;
    }
    let mut a = h[0];
    let mut b = h[1];
    let mut c = h[2];
    let mut d = h[3];
    let mut e = h[4];
    let mut f = h[5];
    let mut g = h[6];
    let mut hh = h[7];
    let mut t: usize = 0;
    while t < 64
        invariant
            t <= 64,
        decreases 64 - t,
    {
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ (!e & g);
        let t1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(k(t)).wrapping_add(w[t]);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);
        hh = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
        t += 1;
    }
    [
        h[0].wrapping_add(a),
        h[1].wrapping_add(b),
        h[2].wrapping_add(c),
        h[3].wrapping_add(d),
        h[4].wrapping_add(e),
        h[5].wrapping_add(f),
        h[6].wrapping_add(g),
        h[7].wrapping_add(hh),
    ]
}

impl Sha256 {
    /// The buffer is never full between calls.
    pub closed spec fn wf(&self) -> bool {
        self.buflen < 64
    }

    /// `sha256_init_ctx()`: the initial hash value of FIPS 180-4, 5.3.3.
    // port: src/fundamental/sha256.c sha256_init_ctx
    pub fn new() -> (s: Sha256)
        ensures
            s.wf(),
    {
        Sha256 {
            h: [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19],
            total: 0,
            buffer: [0u8; 64],
            buflen: 0,
        }
    }

    /// `sha256_process_bytes()`: more of the message.
    // port: src/fundamental/sha256.c sha256_process_bytes
    pub fn update(&mut self, data: &[u8])
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
    {
        let mut i: usize = 0;
        while i < data.len()
            invariant
                i <= data.len(),
                self.wf(),
            decreases data.len() - i,
        {
            self.buffer[self.buflen] = data[i];
            self.buflen += 1;
            self.total = self.total.wrapping_add(1);
            if self.buflen == 64 {
                self.h = process_block(self.h, &self.buffer);
                self.buflen = 0;
            }
            i += 1;
        }
    }

    /// `sha256_finish_ctx()`: the padding of FIPS 180-4, 5.1.1 (a `0x80`
    /// byte, zeros, the length in bits as 64 bits big-endian), and the
    /// digest.
    // port: src/fundamental/sha256.c sha256_finish_ctx
    pub fn finish(self) -> [u8; 32]
        requires
            self.wf(),
    {
        let mut s = self;
        let bits: u64 = s.total.wrapping_mul(8);
        s.buffer[s.buflen] = 0x80;
        s.buflen += 1;
        if s.buflen > 56 {
            while s.buflen < 64
                invariant
                    s.buflen <= 64,
                decreases 64 - s.buflen,
            {
                s.buffer[s.buflen] = 0;
                s.buflen += 1;
            }
            s.h = process_block(s.h, &s.buffer);
            s.buflen = 0;
        }
        while s.buflen < 56
            invariant
                s.buflen <= 56,
            decreases 56 - s.buflen,
        {
            s.buffer[s.buflen] = 0;
            s.buflen += 1;
        }
        let mut j: usize = 0;
        while j < 8
            invariant
                j <= 8,
            decreases 8 - j,
        {
            s.buffer[56 + j] = (bits >> ((8 * (7 - j)) as u64)) as u8;
            j += 1;
        }
        s.h = process_block(s.h, &s.buffer);
        let mut out: [u8; 32] = [0u8; 32];
        let mut j: usize = 0;
        while j < 8
            invariant
                j <= 8,
            decreases 8 - j,
        {
            let v = s.h[j];
            out[4 * j] = (v >> 24) as u8;
            out[4 * j + 1] = (v >> 16) as u8;
            out[4 * j + 2] = (v >> 8) as u8;
            out[4 * j + 3] = v as u8;
            j += 1;
        }
        out
    }
}

/// `sha256_direct()`: the digest of `data`.
// port: src/fundamental/sha256.c sha256_direct
pub fn sha256(data: &[u8]) -> [u8; 32] {
    let mut s = Sha256::new();
    s.update(data);
    s.finish()
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    fn hex(d: &[u8]) -> String {
        d.iter().map(|b| format!("{b:02x}")).collect()
    }

    #[test]
    fn fips_180_examples() {
        assert_eq!(hex(&sha256(b"abc")), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
        assert_eq!(hex(&sha256(b"")), "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
        assert_eq!(
            hex(&sha256(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")),
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
        );
        assert_eq!(
            hex(&sha256(
                b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu"
            )),
            "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1"
        );
        let million = vec![b'a'; 1_000_000];
        assert_eq!(hex(&sha256(&million)), "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0");
    }

    /// The vectors of upstream's `src/test/test-sha256.c`.
    #[test]
    fn upstream_vectors() {
        assert_eq!(
            hex(&sha256(b"abcdefghijklmnopqrstuvwxyz")),
            "71c480df93d6ae2f1efad1447c66c9525e316218cf51fc8d9ed832f2daf18b73"
        );
        assert_eq!(
            hex(&sha256("ほげほげあっちょんぶりけ".as_bytes())),
            "ce7225683653be3b74861c5a4323b6baf3c3ceb361413ca99e3a5b52c04411bd"
        );
        assert_eq!(
            hex(&sha256(
                b"0123456789012345678901234567890123456789012345678901234567890123456789012345678901234567890123456789"
            )),
            "9cfe7faff7054298ca87557e15a10262de8d3eee77827417fbdfea1c41b9ec23"
        );
    }

    /// Every length around the block and padding boundaries, and every way
    /// to split the message between two calls, gives the one-shot digest.
    #[test]
    fn streaming_is_one_shot() {
        let msg: Vec<u8> = (0..200u32).map(|i| (i * 31 + 7) as u8).collect();
        for len in 0..msg.len() {
            let whole = sha256(&msg[..len]);
            for cut in 0..=len {
                let mut s = Sha256::new();
                s.update(&msg[..cut]);
                s.update(&msg[cut..len]);
                assert_eq!(s.finish(), whole, "{len} {cut}");
            }
        }
        // Lengths 55, 56, 63, 64: the padding fits, spills, and the block is full.
        assert_eq!(hex(&sha256(&[b'a'; 55])), "9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318");
        assert_eq!(hex(&sha256(&[b'a'; 56])), "b35439a4ac6f0948b6d6f9e3c6af0f5f590ce20f1bde7090ef7970686ec6738a");
        assert_eq!(hex(&sha256(&[b'a'; 64])), "ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb");
    }
}
