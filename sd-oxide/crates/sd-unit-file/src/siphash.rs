// SPDX-License-Identifier: LGPL-2.1-or-later
//! SipHash-2-4 with a 64-bit result, as in systemd v263's
//! `src/basic/siphash24.c` (itself the CC0 reference implementation).
//! Unit names use it to shorten over-long names, see
//! `unit_name_hash_long()`.

struct State {
    v0: u64,
    v1: u64,
    v2: u64,
    v3: u64,
}

impl State {
    fn round(&mut self) {
        self.v0 = self.v0.wrapping_add(self.v1);
        self.v1 = self.v1.rotate_left(13);
        self.v1 ^= self.v0;
        self.v0 = self.v0.rotate_left(32);
        self.v2 = self.v2.wrapping_add(self.v3);
        self.v3 = self.v3.rotate_left(16);
        self.v3 ^= self.v2;
        self.v0 = self.v0.wrapping_add(self.v3);
        self.v3 = self.v3.rotate_left(21);
        self.v3 ^= self.v0;
        self.v2 = self.v2.wrapping_add(self.v1);
        self.v1 = self.v1.rotate_left(17);
        self.v1 ^= self.v2;
        self.v2 = self.v2.rotate_left(32);
    }

    fn compress(&mut self, m: u64) {
        self.v3 ^= m;
        self.round();
        self.round();
        self.v0 ^= m;
    }
}

fn le64(b: &[u8]) -> u64 {
    let mut buf = [0u8; 8];
    for (d, s) in buf.iter_mut().zip(b) {
        *d = *s;
    }
    u64::from_le_bytes(buf)
}

/// `siphash24()`.
pub(crate) fn siphash24(input: &[u8], key: &[u8; 16]) -> u64 {
    let (k0, k1) = (le64(&key[..8]), le64(&key[8..]));
    let mut s = State {
        v0: 0x736f_6d65_7073_6575 ^ k0,
        v1: 0x646f_7261_6e64_6f6d ^ k1,
        v2: 0x6c79_6765_6e65_7261 ^ k0,
        v3: 0x7465_6462_7974_6573 ^ k1,
    };

    let mut blocks = input.chunks_exact(8);
    for block in &mut blocks {
        s.compress(le64(block));
    }
    // The last block holds the remaining bytes and the length's low byte.
    let b = le64(blocks.remainder()) | ((input.len() as u64) << 56);
    s.compress(b);

    s.v2 ^= 0xff;
    for _ in 0..4 {
        s.round();
    }
    s.v0 ^ s.v1 ^ s.v2 ^ s.v3
}

/// `siphash24_string()`: note that upstream hashes the string together
/// with its terminating NUL.
pub(crate) fn siphash24_string(s: &[u8], key: &[u8; 16]) -> u64 {
    let mut buf = Vec::with_capacity(s.len() + 1);
    buf.extend_from_slice(s);
    buf.push(0);
    siphash24(&buf, key)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reference_vector() {
        // From the SipHash paper, appendix A: key 00..0f, message 00..0e.
        let key: [u8; 16] = std::array::from_fn(|i| i as u8);
        let msg: Vec<u8> = (0u8..15).collect();
        assert_eq!(siphash24(&msg, &key), 0xa129_ca61_49be_45e5);
        assert_eq!(siphash24(b"", &key), 0x726f_db47_dd0e_0e31);
    }
}
