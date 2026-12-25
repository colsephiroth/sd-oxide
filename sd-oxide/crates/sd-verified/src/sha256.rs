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
//!   type);
//! - the value: the module carries `closed spec fn`s that model FIPS 180-4
//!   (the logical functions of 4.1.2, the schedule and compression of
//!   6.2.2 in `spec_process_block`, the padding of 5.1.1 in
//!   `spec_finish`, and the standard's digest in `fips_digest`), and
//!   Verus proves `sha256()` returns that digest for any message, and that
//!   feeding a message in pieces reaches the same state as feeding the
//!   whole (`lemma_feed_concat`), so any chunking gives the one-shot
//!   digest. The length is kept modulo 2^64, as upstream keeps it; for
//!   messages under 2^61 bytes (FIPS 180-4's domain) that is the FIPS
//!   length exactly. See `docs/properties/sha256.md`.
//!
//! The value is also tested: the FIPS 180 example vectors, the vectors of
//! upstream's `src/test/test-sha256.c`, a million `a`, and every split of a
//! message between two `update()` calls (`tests` below), and through HMAC
//! the vectors of RFC 4231 and a differential test against v263's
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

// ----------------------------------------------------------------------
// The specification: SHA-256 as the functions of FIPS 180-4.
//
// These `closed spec fn`s model the standard directly (the logical
// functions of 4.1.2, the schedule and compression of 6.2.2, the padding
// of 5.1.1), not the control flow of the code. Each exec function below
// carries an `ensures` that its result is the value these produce, so a
// reader checks the standard against the specs and the specs against the
// code, and Verus checks the code against the specs. (A `proof fn`'s
// `ensures` cannot mention an exec function, so the functional claim lives
// in the exec function's own `ensures`.)
// ----------------------------------------------------------------------

/// Rotate-right on 32 bits (FIPS 180-4, 3.2: `ROTR^n(x)`). For the shift
/// amounts the standard uses, `0 < n < 32`, this is the rotation.
pub closed spec fn rotr(x: u32, n: u32) -> u32 {
    ((x >> n) | (x << ((32 - n) as u32))) as u32
}

/// Addition modulo 2^32 (FIPS 180-4, 3.2: "addition ... modulo 2^32").
/// Opaque, so the modular arithmetic is reasoned about only through
/// [`lemma_wadd`]; everywhere else `wadd` is an atom and matching is cheap.
#[verifier::opaque]
pub closed spec fn wadd(a: u32, b: u32) -> u32 {
    ((a as int + b as int) % 0x1_0000_0000) as u32
}

/// The wrapping addition of the code is addition modulo 2^32.
pub broadcast proof fn lemma_wadd(a: u32, b: u32)
    ensures
        #[trigger] a.wrapping_add(b) == wadd(a, b),
{
    reveal(wadd);
}

/// `Ch(x, y, z)` of FIPS 180-4, 4.1.2.
pub closed spec fn ch(x: u32, y: u32, z: u32) -> u32 {
    (x & y) ^ (!x & z)
}

/// `Maj(x, y, z)` of FIPS 180-4, 4.1.2.
pub closed spec fn maj(x: u32, y: u32, z: u32) -> u32 {
    (x & y) ^ (x & z) ^ (y & z)
}

/// `BSIG0(x)` = `Σ{256}_0(x)` of FIPS 180-4, 4.1.2.
pub closed spec fn bsig0(x: u32) -> u32 {
    rotr(x, 2) ^ rotr(x, 13) ^ rotr(x, 22)
}

/// `BSIG1(x)` = `Σ{256}_1(x)` of FIPS 180-4, 4.1.2.
pub closed spec fn bsig1(x: u32) -> u32 {
    rotr(x, 6) ^ rotr(x, 11) ^ rotr(x, 25)
}

/// `SSIG0(x)` = `σ{256}_0(x)` of FIPS 180-4, 4.1.2.
pub closed spec fn ssig0(x: u32) -> u32 {
    rotr(x, 7) ^ rotr(x, 18) ^ (x >> 3)
}

/// `SSIG1(x)` = `σ{256}_1(x)` of FIPS 180-4, 4.1.2.
pub closed spec fn ssig1(x: u32) -> u32 {
    rotr(x, 17) ^ rotr(x, 19) ^ (x >> 10)
}

/// The 64 round constants `K{256}_t` of FIPS 180-4, 4.2.2.
pub closed spec fn kseq() -> Seq<u32> {
    seq![
        0x428a2f98u32, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
        0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
        0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
        0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
        0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
        0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
        0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
    ]
}

/// The initial hash value `H{256}_0` of FIPS 180-4, 5.3.3.
pub closed spec fn h0() -> Seq<u32> {
    seq![
        0x6a09e667u32, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ]
}

/// The four bytes at `b[at..]` as a big-endian number.
pub closed spec fn be32_spec(b: Seq<u8>, at: int) -> u32 {
    ((b[at] as u32) << 24) | ((b[at + 1] as u32) << 16) | ((b[at + 2] as u32) << 8) | (b[at + 3] as u32)
}

/// The message schedule `W_t` of FIPS 180-4, 6.2.2 step 1, for a 64-byte
/// block: `W_t = M_t` for `t < 16`, and otherwise
/// `SSIG1(W_{t-2}) + W_{t-7} + SSIG0(W_{t-15}) + W_{t-16}`.
pub closed spec fn w_spec(block: Seq<u8>, t: int) -> u32
    decreases t,
{
    if t < 16 {
        be32_spec(block, 4 * t)
    } else {
        wadd(
            wadd(wadd(ssig1(w_spec(block, t - 2)), w_spec(block, t - 7)), ssig0(w_spec(block, t - 15))),
            w_spec(block, t - 16),
        )
    }
}

/// One round of the compression of FIPS 180-4, 6.2.2 step 3: the state
/// `[a, b, c, d, e, f, g, h]` after applying round `t`.
pub closed spec fn one_round(s: Seq<u32>, block: Seq<u8>, t: int) -> Seq<u32> {
    let a = s[0]; let b = s[1]; let c = s[2]; let d = s[3];
    let e = s[4]; let f = s[5]; let g = s[6]; let hh = s[7];
    let t1 = wadd(wadd(wadd(wadd(hh, bsig1(e)), ch(e, f, g)), kseq()[t]), w_spec(block, t));
    let t2 = wadd(bsig0(a), maj(a, b, c));
    seq![wadd(t1, t2), a, b, c, wadd(d, t1), e, f, g]
}

/// The state after the first `t` rounds of compression, starting from
/// `state` (FIPS 180-4, 6.2.2 step 3).
pub closed spec fn rounds(state: Seq<u32>, block: Seq<u8>, t: int) -> Seq<u32>
    decreases t,
{
    if t <= 0 {
        state
    } else {
        one_round(rounds(state, block, t - 1), block, t - 1)
    }
}

/// One 512-bit block into the eight-word state (FIPS 180-4, 6.2.2): the 64
/// rounds, then step 4, the word-wise addition of the input state.
pub closed spec fn spec_process_block(h: Seq<u32>, block: Seq<u8>) -> Seq<u32> {
    let f = rounds(h, block, 64);
    seq![
        wadd(h[0], f[0]), wadd(h[1], f[1]), wadd(h[2], f[2]), wadd(h[3], f[3]),
        wadd(h[4], f[4]), wadd(h[5], f[5]), wadd(h[6], f[6]), wadd(h[7], f[7]),
    ]
}

/// `x.rotate_right(n) == rotr(x, n)` for the standard's shift amounts.
proof fn lemma_rotr(x: u32, n: u32)
    requires
        0 < n < 32,
    ensures
        x.rotate_right(n) == rotr(x, n),
{
    assert(x.rotate_right(n) == ((x >> n) | (x << ((32 - n) as u32))) as u32) by (bit_vector)
        requires 0 < n < 32;
}

/// The constants of FIPS 180-4, 4.2.2.
fn k(t: usize) -> (r: u32)
    requires
        t < 64,
    ensures
        r == kseq()[t as int],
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
    assert(table@ =~= kseq());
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
fn be32(b: &[u8; 64], at: usize) -> (r: u32)
    requires
        at + 4 <= 64,
    ensures
        r == be32_spec(b@, at as int),
{
    ((b[at] as u32) << 24) | ((b[at + 1] as u32) << 16) | ((b[at + 2] as u32) << 8) | (b[at + 3] as u32)
}

/// One block into the state: FIPS 180-4, 6.2.2.
// port: src/fundamental/sha256.c sha256_process_block
fn process_block(h: [u32; 8], block: &[u8; 64]) -> (r: [u32; 8])
    ensures
        r@ == spec_process_block(h@, block@),
{
    let mut w: [u32; 64] = [0u32; 64];
    let mut t: usize = 0;
    while t < 16
        invariant
            t <= 16,
            forall|j: int| 0 <= j < t ==> w[j] == w_spec(block@, j),
        decreases 16 - t,
    {
        w[t] = be32(block, 4 * t);
        assert(w_spec(block@, t as int) == be32_spec(block@, 4 * t as int)) by {
            reveal_with_fuel(w_spec, 1);
        }
        t += 1;
    }
    while t < 64
        invariant
            16 <= t <= 64,
            forall|j: int| 0 <= j < t ==> w[j] == w_spec(block@, j),
        decreases 64 - t,
    {
        let x = w[t - 2];
        let r1 = x.rotate_right(17) ^ x.rotate_right(19) ^ (x >> 10);
        let y = w[t - 15];
        let r0 = y.rotate_right(7) ^ y.rotate_right(18) ^ (y >> 3);
        let wa = w[t - 7];
        let wb = w[t - 16];
        let s1acc = r1.wrapping_add(wa);
        let s2acc = s1acc.wrapping_add(r0);
        let nw = s2acc.wrapping_add(wb);
        proof {
            lemma_rotr(x, 17);
            lemma_rotr(x, 19);
            lemma_rotr(y, 7);
            lemma_rotr(y, 18);
            lemma_wadd(r1, wa);
            lemma_wadd(s1acc, r0);
            lemma_wadd(s2acc, wb);
            assert(r1 == ssig1(x));
            assert(r0 == ssig0(y));
            assert(w_spec(block@, t as int) == wadd(
                wadd(wadd(ssig1(w_spec(block@, t - 2)), w_spec(block@, t - 7)), ssig0(w_spec(block@, t - 15))),
                w_spec(block@, t - 16),
            )) by { reveal_with_fuel(w_spec, 1); }
            assert(nw == w_spec(block@, t as int));
        }
        w[t] = nw;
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
    assert(seq![a, b, c, d, e, f, g, hh] =~= rounds(h@, block@, 0));
    let mut t: usize = 0;
    while t < 64
        invariant
            t <= 64,
            forall|j: int| 0 <= j < 64 ==> w[j] == w_spec(block@, j),
            seq![a, b, c, d, e, f, g, hh] == rounds(h@, block@, t as int),
        decreases 64 - t,
    {
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let chv = (e & f) ^ (!e & g);
        let kt = k(t);
        let wt = w[t];
        let p1 = hh.wrapping_add(s1);
        let p2 = p1.wrapping_add(chv);
        let p3 = p2.wrapping_add(kt);
        let t1 = p3.wrapping_add(wt);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let majv = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(majv);
        let na = t1.wrapping_add(t2);
        let ne = d.wrapping_add(t1);
        proof {
            lemma_rotr(e, 6); lemma_rotr(e, 11); lemma_rotr(e, 25);
            lemma_rotr(a, 2); lemma_rotr(a, 13); lemma_rotr(a, 22);
            lemma_wadd(hh, s1);
            lemma_wadd(p1, chv);
            lemma_wadd(p2, kt);
            lemma_wadd(p3, wt);
            lemma_wadd(s0, majv);
            lemma_wadd(t1, t2);
            lemma_wadd(d, t1);
            assert(w[t as int] == w_spec(block@, t as int));
            assert(s1 == bsig1(e));
            assert(chv == ch(e, f, g));
            assert(s0 == bsig0(a));
            assert(majv == maj(a, b, c));
            assert(t1 == wadd(wadd(wadd(wadd(hh, bsig1(e)), ch(e, f, g)), kseq()[t as int]), w_spec(block@, t as int)));
            assert(t2 == wadd(bsig0(a), maj(a, b, c)));
            assert(one_round(rounds(h@, block@, t as int), block@, t as int)
                =~= seq![na, a, b, c, ne, e, f, g]);
            assert(rounds(h@, block@, (t + 1) as int)
                == one_round(rounds(h@, block@, t as int), block@, t as int)) by {
                reveal_with_fuel(rounds, 1);
            }
        }
        hh = g;
        g = f;
        f = e;
        e = ne;
        d = c;
        c = b;
        b = a;
        a = na;
        t += 1;
    }
    let r = [
        h[0].wrapping_add(a),
        h[1].wrapping_add(b),
        h[2].wrapping_add(c),
        h[3].wrapping_add(d),
        h[4].wrapping_add(e),
        h[5].wrapping_add(f),
        h[6].wrapping_add(g),
        h[7].wrapping_add(hh),
    ];
    proof {
        lemma_wadd(h[0], a); lemma_wadd(h[1], b); lemma_wadd(h[2], c); lemma_wadd(h[3], d);
        lemma_wadd(h[4], e); lemma_wadd(h[5], f); lemma_wadd(h[6], g); lemma_wadd(h[7], hh);
        assert(r@ =~= spec_process_block(h@, block@));
    }
    r
}

/// Wrapping addition on 64 bits, as the byte count is kept.
#[verifier::opaque]
pub closed spec fn wadd64(a: u64, b: u64) -> u64 {
    ((a as int + b as int) % 0x1_0000_0000_0000_0000) as u64
}

pub broadcast proof fn lemma_wadd64(a: u64, b: u64)
    ensures
        #[trigger] a.wrapping_add(b) == wadd64(a, b),
{
    reveal(wadd64);
}

/// Multiplication by 8 modulo 2^64: a byte count to a bit count.
#[verifier::opaque]
pub closed spec fn wmul8(a: u64) -> u64 {
    ((a as int * 8) % 0x1_0000_0000_0000_0000) as u64
}

pub proof fn lemma_wmul8(a: u64)
    ensures
        a.wrapping_mul(8) == wmul8(a),
{
    reveal(wmul8);
}

/// The abstract state of a hash in progress: the eight-word chaining
/// value, the buffered tail (fewer than 64 bytes), and the byte count
/// modulo 2^64. Row 2 (streaming) is stated over this.
pub struct HashState {
    pub h: Seq<u32>,
    pub buf: Seq<u8>,
    pub total: u64,
}

/// The initial state (`sha256_init_ctx`): `H0`, an empty buffer, count 0.
pub closed spec fn spec_init() -> HashState {
    HashState { h: h0(), buf: Seq::empty(), total: 0 }
}

/// One more byte into the state, as `update()` takes it: append to the
/// buffer, and when the buffer fills 64 bytes, compress it away.
pub closed spec fn feed_byte(st: HashState, x: u8) -> HashState {
    let buf2 = st.buf.push(x);
    let total2 = wadd64(st.total, 1);
    if buf2.len() == 64 {
        HashState { h: spec_process_block(st.h, buf2), buf: Seq::empty(), total: total2 }
    } else {
        HashState { h: st.h, buf: buf2, total: total2 }
    }
}

/// Feeding a sequence of bytes, one by one, left to right.
pub closed spec fn feed(st: HashState, data: Seq<u8>) -> HashState
    decreases data.len(),
{
    if data.len() == 0 {
        st
    } else {
        feed_byte(feed(st, data.drop_last()), data.last())
    }
}

/// Feeding `a` then `b` is feeding `a ++ b` (the fold over the two pieces
/// is the fold over their concatenation). This is the heart of row 2.
pub proof fn lemma_feed_concat(st: HashState, a: Seq<u8>, b: Seq<u8>)
    ensures
        feed(feed(st, a), b) == feed(st, a + b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_feed_concat(st, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
    }
}

/// `n` zero bytes.
pub closed spec fn zeros(n: nat) -> Seq<u8> {
    Seq::new(n, |i: int| 0u8)
}

/// A 64-bit number as eight big-endian bytes.
pub closed spec fn bytes_be64(x: u64) -> Seq<u8> {
    Seq::new(8, |k: int| (x >> ((8 * (7 - k)) as u64)) as u8)
}

/// The eight-word state as 32 big-endian bytes (the output of the hash):
/// byte `t` is byte `t % 4` (big end first) of word `t / 4`.
pub closed spec fn serialize(h: Seq<u32>) -> Seq<u8> {
    Seq::new(32, |t: int| (h[t / 4] >> ((8 * (3 - t % 4)) as u32)) as u8)
}

/// The padding and final compression of FIPS 180-4, 5.1.1: append `0x80`,
/// then zeros, then the 64-bit big-endian bit count, to the next 64-byte
/// boundary, compress the one or two resulting blocks, and serialize. This
/// mirrors `sha256_finish_ctx`: the buffer holds `st.buf` (fewer than 64
/// bytes), and the appended `0x80` fits in the current block unless the
/// buffer already reaches 56 bytes.
pub closed spec fn spec_finish(st: HashState) -> Seq<u8> {
    let bits = wmul8(st.total);
    let l = st.buf.len();
    if l >= 56 {
        let block1 = st.buf + seq![0x80u8] + zeros((64 - (l + 1)) as nat);
        let ha = spec_process_block(st.h, block1);
        let block2 = zeros(56) + bytes_be64(bits);
        serialize(spec_process_block(ha, block2))
    } else {
        let block = st.buf + seq![0x80u8] + zeros((55 - l) as nat) + bytes_be64(bits);
        serialize(spec_process_block(st.h, block))
    }
}

// ----------------------------------------------------------------------
// FIPS 180-4 in its own terms: pad the whole message (5.1.1), then process
// every 512-bit block left to right (6.2.2). Row 1 is stated against this
// form, which does not mention the buffering the code and `feed` use. The
// bridge lemma below shows the two agree.
// ----------------------------------------------------------------------

/// The number of zero bytes in the padding of a message of `ml` bytes: the
/// count that brings `ml + 1` (message and the `0x80`) up to 56 modulo 64,
/// leaving room for the 8-byte length (FIPS 180-4, 5.1.1).
pub closed spec fn padzeros(ml: nat) -> nat {
    ((55 + 64 - (ml % 64)) % 64) as nat
}

/// The padded message of FIPS 180-4, 5.1.1: the message, a `0x80` byte,
/// zero bytes, and the 64-bit big-endian bit length. The length is taken
/// modulo 2^64, as the implementation keeps it; for messages shorter than
/// 2^61 bytes (the domain of FIPS 180-4, whose length field is under 2^64
/// bits) this is the FIPS length exactly.
pub closed spec fn pad(msg: Seq<u8>) -> Seq<u8> {
    msg + seq![0x80u8] + zeros(padzeros(msg.len()))
        + bytes_be64(wmul8((msg.len() % 0x1_0000_0000_0000_0000) as u64))
}

/// The first `n` 512-bit blocks of `data` folded into the state by the
/// block function (FIPS 180-4, 6.2.2), left to right.
pub closed spec fn blockfold(h: Seq<u32>, data: Seq<u8>, n: nat) -> Seq<u32>
    decreases n,
{
    if n == 0 {
        h
    } else {
        spec_process_block(
            blockfold(h, data, (n - 1) as nat),
            data.subrange((64 * (n - 1)) as int, (64 * n) as int),
        )
    }
}

/// The SHA-256 digest of FIPS 180-4: pad the message, process every block,
/// serialize the state.
pub closed spec fn fips_digest(msg: Seq<u8>) -> Seq<u8> {
    serialize(blockfold(h0(), pad(msg), (pad(msg).len() / 64) as nat))
}

/// `zeros(a) ++ zeros(b)` is `zeros(a + b)`.
pub proof fn lemma_zeros_concat(a: nat, b: nat)
    ensures
        zeros(a) + zeros(b) == zeros(a + b),
{
    assert(zeros(a) + zeros(b) =~= zeros(a + b));
}

/// `blockfold` reads only the first `64 * n` bytes, so it is the same on
/// two sequences that agree there.
pub proof fn lemma_blockfold_prefix(h: Seq<u32>, d1: Seq<u8>, d2: Seq<u8>, n: nat)
    requires
        64 * n <= d1.len(),
        64 * n <= d2.len(),
        d1.subrange(0, (64 * n) as int) == d2.subrange(0, (64 * n) as int),
    ensures
        blockfold(h, d1, n) == blockfold(h, d2, n),
    decreases n,
{
    if n == 0 {
    } else {
        let lo = (64 * (n - 1)) as int;
        let hi = (64 * n) as int;
        assert(d1.subrange(0, lo) =~= d2.subrange(0, lo)) by {
            assert forall|i: int| 0 <= i < lo implies #[trigger] d1[i] == d2[i] by {
                assert(d1[i] == d1.subrange(0, hi)[i]);
                assert(d2[i] == d2.subrange(0, hi)[i]);
            }
        }
        assert(d1.subrange(lo, hi) =~= d2.subrange(lo, hi)) by {
            assert forall|i: int| 0 <= i < 64 implies
                #[trigger] d1.subrange(lo, hi)[i] == d2.subrange(lo, hi)[i] by {
                assert(d1.subrange(lo, hi)[i] == d1[lo + i]);
                assert(d2.subrange(lo, hi)[i] == d2[lo + i]);
                assert(d1[lo + i] == d1.subrange(0, hi)[lo + i]);
                assert(d2[lo + i] == d2.subrange(0, hi)[lo + i]);
            }
        }
        lemma_blockfold_prefix(h, d1, d2, (n - 1) as nat);
    }
}

/// Folding `na + nb` blocks of `a ++ b`, where `a` is exactly `na` blocks,
/// is folding `a`'s blocks and then `b`'s.
pub proof fn lemma_blockfold_concat(h: Seq<u32>, a: Seq<u8>, b: Seq<u8>, na: nat, nb: nat)
    requires
        a.len() == 64 * na,
        64 * nb <= b.len(),
    ensures
        blockfold(h, a + b, (na + nb) as nat) == blockfold(blockfold(h, a, na), b, nb),
    decreases nb,
{
    if nb == 0 {
        assert((a + b).subrange(0, (64 * na) as int) =~= a) by {
            assert forall|i: int| 0 <= i < 64 * na implies #[trigger] (a + b)[i] == a[i] by {}
        }
        assert(a.subrange(0, (64 * na) as int) =~= a);
        lemma_blockfold_prefix(h, a + b, a, na);
    } else {
        lemma_blockfold_concat(h, a, b, na, (nb - 1) as nat);
        let lo = (64 * (na + nb - 1)) as int;
        let hi = (64 * (na + nb)) as int;
        let blo = (64 * (nb - 1)) as int;
        let bhi = (64 * nb) as int;
        assert((a + b).subrange(lo, hi) =~= b.subrange(blo, bhi)) by {
            assert forall|i: int| 0 <= i < 64 implies
                #[trigger] (a + b).subrange(lo, hi)[i] == b.subrange(blo, bhi)[i] by {
                assert((a + b).subrange(lo, hi)[i] == (a + b)[lo + i]);
                assert(b.subrange(blo, bhi)[i] == b[blo + i]);
                assert(lo + i == 64 * na + (blo + i));
                assert((a + b)[64 * na + (blo + i)] == b[blo + i]);
            }
        }
    }
}

/// Feeding a whole message from the start is: fold its complete 512-bit
/// blocks, keep its trailing partial block in the buffer, and count its
/// bytes modulo 2^64. This is the fact that connects the byte-buffered
/// `feed` to the block form of FIPS 180-4.
pub proof fn lemma_feed_char(msg: Seq<u8>)
    ensures
        feed(spec_init(), msg) == (HashState {
            h: blockfold(h0(), msg, (msg.len() / 64) as nat),
            buf: msg.subrange((64 * (msg.len() / 64)) as int, msg.len() as int),
            total: (msg.len() % 0x1_0000_0000_0000_0000) as u64,
        }),
    decreases msg.len(),
{
    reveal(wadd64);
    if msg.len() == 0 {
        assert(msg.subrange(0, 0) =~= Seq::<u8>::empty());
    } else {
        let n = msg.len() as int;
        let pre = msg.drop_last();
        let x = msg.last();
        lemma_feed_char(pre);
        let qp = (pre.len() / 64) as int;
        let rp = (pre.len() % 64) as int;
        // division algorithm for the shorter message
        assert(pre.len() == 64 * qp + rp);
        assert(0 <= rp < 64);
        assert(n == 64 * qp + rp + 1);
        let old = feed(spec_init(), pre);
        // old.buf is pre's trailing block, of length rp
        assert(old.buf =~= pre.subrange((64 * qp) as int, (n - 1)));
        assert(old.buf.len() == rp);
        let buf2 = old.buf.push(x);
        assert(buf2 =~= msg.subrange((64 * qp) as int, n)) by {
            assert(pre.subrange((64 * qp) as int, n - 1) =~= msg.subrange((64 * qp) as int, n - 1));
            assert(msg.subrange((64 * qp) as int, n) =~= msg.subrange((64 * qp) as int, n - 1).push(x));
        }
        // the first 64*qp bytes of msg and pre agree
        assert(msg.subrange(0, (64 * qp) as int) =~= pre.subrange(0, (64 * qp) as int));
        assert(blockfold(h0(), msg, qp as nat) == blockfold(h0(), pre, qp as nat)) by {
            lemma_blockfold_prefix(h0(), msg, pre, qp as nat);
        }
        if rp + 1 < 64 {
            // no block completes: q unchanged, tail grows
            assert(n / 64 == qp && n % 64 == rp + 1) by (nonlinear_arith)
                requires n == 64 * qp + rp + 1, 0 <= rp + 1 < 64, qp >= 0;
            assert(feed(spec_init(), msg) == feed_byte(old, x));
            assert(feed_byte(old, x) == (HashState { h: old.h, buf: buf2, total: wadd64(old.total, 1) }));
            assert(wadd64(old.total, 1) == (n % 0x1_0000_0000_0000_0000) as u64) by {
                reveal(wadd64);
            }
            assert(feed(spec_init(), msg).buf =~= msg.subrange((64 * (n / 64)), n));
        } else {
            // a block completes: q increases by one, tail becomes empty
            assert(rp == 63);
            assert(n == 64 * (qp + 1));
            assert(n / 64 == qp + 1 && n % 64 == 0) by (nonlinear_arith)
                requires n == 64 * (qp + 1), qp >= 0;
            assert(buf2.len() == 64);
            assert(feed(spec_init(), msg) == feed_byte(old, x));
            assert(feed_byte(old, x) == (HashState {
                h: spec_process_block(old.h, buf2),
                buf: Seq::<u8>::empty(),
                total: wadd64(old.total, 1),
            }));
            // h: fold one more block
            assert(buf2 =~= msg.subrange((64 * qp) as int, (64 * (qp + 1)) as int));
            assert(blockfold(h0(), msg, (qp + 1) as nat)
                == spec_process_block(blockfold(h0(), msg, qp as nat),
                    msg.subrange((64 * qp) as int, (64 * (qp + 1)) as int))) by {
                reveal_with_fuel(blockfold, 1);
            }
            assert(spec_process_block(old.h, buf2) == blockfold(h0(), msg, (qp + 1) as nat));
            assert(wadd64(old.total, 1) == (n % 0x1_0000_0000_0000_0000) as u64) by {
                reveal(wadd64);
            }
            assert(msg.subrange((64 * (n / 64)), n) =~= Seq::<u8>::empty());
        }
    }
}

/// The bridge, row 1: the digest the code computes (the streaming
/// `feed`/`finish`) is the SHA-256 digest of FIPS 180-4 (`fips_digest`:
/// pad the whole message, fold every block). The two differ only in how
/// they group the work; `lemma_feed_char` lines the folds up, and the
/// padding is the same bytes either way.
pub proof fn lemma_fips(msg: Seq<u8>)
    ensures
        spec_finish(feed(spec_init(), msg)) == fips_digest(msg),
{
    lemma_feed_char(msg);
    let n = msg.len() as int;
    let q = n / 64;
    let el = n % 64;
    assert(n == 64 * q + el);
    assert(0 <= el < 64);
    let bits = wmul8((msg.len() % 0x1_0000_0000_0000_0000) as u64);
    let st = feed(spec_init(), msg);
    let bigt = msg.subrange((64 * q) as int, n);
    assert(st.buf == bigt && st.h == blockfold(h0(), msg, q as nat));
    assert(wmul8(st.total) == bits);
    assert(bigt.len() == el);

    let mc = msg.subrange(0, (64 * q) as int);
    assert(mc.len() == 64 * q);
    assert(msg =~= mc + bigt);

    let pz = padzeros(msg.len());
    let rest = bigt + seq![0x80u8] + zeros(pz) + bytes_be64(bits);
    assert(pad(msg) =~= mc + rest);

    // H folded over the complete blocks is the same whether read from
    // `msg` or from its complete-block prefix `mc`.
    assert(blockfold(h0(), mc, q as nat) == st.h) by {
        assert(mc.subrange(0, (64 * q) as int) =~= msg.subrange(0, (64 * q) as int));
        lemma_blockfold_prefix(h0(), mc, msg, q as nat);
    }

    if el < 56 {
        assert(pz == 55 - el) by (nonlinear_arith)
            requires pz == (55 + 64 - el) % 64, 0 <= el < 56;
        let block = bigt + seq![0x80u8] + zeros((55 - el) as nat) + bytes_be64(bits);
        assert(rest =~= block);
        assert(rest.len() == 64);
        let pm = (pad(msg).len() / 64) as nat;
        assert(pad(msg).len() == 64 * q + 64) by {
            assert((mc + rest).len() == mc.len() + rest.len());
        }
        assert(pm == q + 1) by (nonlinear_arith)
            requires pad(msg).len() == 64 * q + 64, q >= 0, pm == pad(msg).len() / 64;
        assert(blockfold(h0(), pad(msg), pm) == blockfold(st.h, rest, 1)) by {
            lemma_blockfold_concat(h0(), mc, rest, q as nat, 1);
        }
        assert(rest.subrange(0, 64) =~= block);
        assert(blockfold(st.h, rest, 0) == st.h);
        assert(blockfold(st.h, rest, 1) == spec_process_block(st.h, block)) by {
            reveal_with_fuel(blockfold, 2);
        }
    } else {
        assert(pz == 119 - el) by (nonlinear_arith)
            requires pz == (55 + 64 - el) % 64, 56 <= el < 64;
        let block1 = bigt + seq![0x80u8] + zeros((64 - (el + 1)) as nat);
        let block2 = zeros(56) + bytes_be64(bits);
        assert(rest.len() == 128);
        let pm = (pad(msg).len() / 64) as nat;
        assert(pad(msg).len() == 64 * q + 128) by {
            assert((mc + rest).len() == mc.len() + rest.len());
        }
        assert(pm == q + 2) by (nonlinear_arith)
            requires pad(msg).len() == 64 * q + 128, q >= 0, pm == pad(msg).len() / 64;
        assert(blockfold(h0(), pad(msg), pm) == blockfold(st.h, rest, 2)) by {
            lemma_blockfold_concat(h0(), mc, rest, q as nat, 2);
        }
        // The two blocks of `rest` are exactly the blocks `spec_finish` builds.
        assert(rest.subrange(0, 64) =~= block1) by {
            assert forall|i: int| 0 <= i < 64 implies #[trigger] rest.subrange(0, 64)[i] == block1[i] by {}
        }
        assert(rest.subrange(64, 128) =~= block2) by {
            assert forall|i: int| 0 <= i < 64 implies #[trigger] rest.subrange(64, 128)[i] == block2[i] by {}
        }
        assert(blockfold(st.h, rest, 0) == st.h);
        assert(blockfold(st.h, rest, 2)
            == spec_process_block(spec_process_block(st.h, block1), block2)) by {
            reveal_with_fuel(blockfold, 3);
        }
    }
}

impl Sha256 {
    /// The buffer is never full between calls.
    pub closed spec fn wf(&self) -> bool {
        self.buflen < 64
    }

    /// The abstract state of this context.
    pub closed spec fn abs(&self) -> HashState {
        HashState { h: self.h@, buf: self.buffer@.subrange(0, self.buflen as int), total: self.total }
    }

    /// `sha256_init_ctx()`: the initial hash value of FIPS 180-4, 5.3.3.
    // port: src/fundamental/sha256.c sha256_init_ctx
    pub fn new() -> (s: Sha256)
        ensures
            s.wf(),
            s.abs() == spec_init(),
    {
        let s = Sha256 {
            h: [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19],
            total: 0,
            buffer: [0u8; 64],
            buflen: 0,
        };
        assert(s.h@ =~= h0());
        assert(s.buffer@.subrange(0, 0) =~= Seq::<u8>::empty());
        assert(s.abs() == spec_init());
        s
    }

    /// `sha256_process_bytes()`: more of the message.
    // port: src/fundamental/sha256.c sha256_process_bytes
    pub fn update(&mut self, data: &[u8])
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).abs() == feed(old(self).abs(), data@),
    {
        let ghost old_abs = self.abs();
        let mut i: usize = 0;
        while i < data.len()
            invariant
                i <= data.len(),
                self.wf(),
                self.abs() == feed(old_abs, data@.subrange(0, i as int)),
            decreases data.len() - i,
        {
            let ghost pre = self.abs();
            let ghost pbuf = self.buffer@;
            let ghost pbuflen = self.buflen;
            self.buffer[self.buflen] = data[i];
            self.buflen += 1;
            self.total = self.total.wrapping_add(1);
            proof {
                lemma_wadd64(pre.total, 1);
                assert(self.buffer@.subrange(0, pbuflen as int) =~= pbuf.subrange(0, pbuflen as int));
                assert(self.buffer@.subrange(0, self.buflen as int) =~= pre.buf.push(data[i as int]));
            }
            if self.buflen == 64 {
                proof {
                    assert(self.buffer@ =~= self.buffer@.subrange(0, 64));
                    assert(self.buffer@ =~= pre.buf.push(data[i as int]));
                }
                self.h = process_block(self.h, &self.buffer);
                self.buflen = 0;
                proof {
                    assert(self.buffer@.subrange(0, self.buflen as int) =~= Seq::<u8>::empty());
                    assert(self.abs() == feed_byte(pre, data[i as int]));
                }
            } else {
                proof {
                    assert(self.abs() == feed_byte(pre, data[i as int]));
                }
            }
            proof {
                assert(data@.subrange(0, i + 1).drop_last() =~= data@.subrange(0, i as int));
                assert(data@.subrange(0, i + 1).last() == data@[i as int]);
                assert(feed(old_abs, data@.subrange(0, i + 1))
                    == feed_byte(feed(old_abs, data@.subrange(0, i as int)), data@[i as int]));
            }
            i += 1;
        }
        proof {
            assert(data@.subrange(0, data.len() as int) =~= data@);
        }
    }

    /// `sha256_finish_ctx()`: the padding of FIPS 180-4, 5.1.1 (a `0x80`
    /// byte, zeros, the length in bits as 64 bits big-endian), and the
    /// digest.
    // port: src/fundamental/sha256.c sha256_finish_ctx
    pub fn finish(self) -> (out: [u8; 32])
        requires
            self.wf(),
        ensures
            out@ == spec_finish(self.abs()),
    {
        let ghost st = self.abs();
        let mut s = self;
        let ghost l = s.buflen as int;
        proof {
            assert(st.buf =~= s.buffer@.subrange(0, l));
        }
        let bits: u64 = s.total.wrapping_mul(8);
        proof {
            lemma_wmul8(s.total);
        }
        s.buffer[s.buflen] = 0x80;
        s.buflen += 1;
        proof {
            assert(s.buffer@.subrange(0, l + 1) =~= st.buf + seq![0x80u8]);
        }
        // The prefix `st.buf + [0x80]` stays; the fill writes only zeros
        // above it, so the buffer is that prefix followed by zeros.
        if s.buflen > 56 {
            let ghost start1 = s.buflen as int;
            while s.buflen < 64
                invariant
                    start1 <= s.buflen <= 64,
                    start1 == l + 1,
                    56 < start1,
                    s.total == st.total,
                    s.h@ == st.h,
                    s.buffer@.subrange(0, start1) == st.buf + seq![0x80u8],
                    forall|t: int| start1 <= t < s.buflen ==> s.buffer@[t] == 0u8,
                decreases 64 - s.buflen,
            {
                s.buffer[s.buflen] = 0;
                s.buflen += 1;
                proof {
                    assert(s.buffer@.subrange(0, start1) =~= st.buf + seq![0x80u8]);
                }
            }
            proof {
                assert(s.buffer@ =~= st.buf + seq![0x80u8] + zeros((64 - (l + 1)) as nat));
            }
            s.h = process_block(s.h, &s.buffer);
            s.buflen = 0;
        }
        // `h_mid` is the state after any first-block compression, and the
        // fact relating it to the spec per case (one block or two).
        let ghost h_mid = s.h@;
        proof {
            if l >= 56 {
                assert(h_mid == spec_process_block(st.h, st.buf + seq![0x80u8] + zeros((64 - (l + 1)) as nat)));
            } else {
                assert(h_mid == st.h);
            }
        }
        let ghost start2 = s.buflen as int;
        let ghost p2 = s.buffer@.subrange(0, start2);
        while s.buflen < 56
            invariant
                start2 <= s.buflen <= 56,
                s.total == st.total,
                s.h@ == h_mid,
                p2 == s.buffer@.subrange(0, start2),
                p2.len() == start2,
                forall|t: int| start2 <= t < s.buflen ==> s.buffer@[t] == 0u8,
            decreases 56 - s.buflen,
        {
            s.buffer[s.buflen] = 0;
            s.buflen += 1;
            proof {
                assert(s.buffer@.subrange(0, start2) =~= p2);
            }
        }
        let ghost prefix56 = s.buffer@.subrange(0, 56);
        proof {
            assert(prefix56 =~= p2 + zeros((56 - start2) as nat));
        }
        let mut j: usize = 0;
        while j < 8
            invariant
                j <= 8,
                s.total == st.total,
                s.h@ == h_mid,
                bits == wmul8(st.total),
                s.buffer@.subrange(0, 56) == prefix56,
                forall|t: int| 0 <= t < j ==> s.buffer@[56 + t] == bytes_be64(bits)[t],
            decreases 8 - j,
        {
            s.buffer[56 + j] = (bits >> ((8 * (7 - j)) as u64)) as u8;
            proof {
                assert(s.buffer@.subrange(0, 56) =~= prefix56);
                assert(s.buffer@[56 + j as int] == bytes_be64(bits)[j as int]);
            }
            j += 1;
        }
        proof {
            assert(s.buffer@ =~= prefix56 + bytes_be64(bits));
        }
        s.h = process_block(s.h, &s.buffer);
        let mut out: [u8; 32] = [0u8; 32];
        let mut j: usize = 0;
        while j < 8
            invariant
                j <= 8,
                s.h@ == spec_process_block(h_mid, prefix56 + bytes_be64(bits)),
                forall|t: int| 0 <= t < 4 * j ==> out@[t] == serialize(s.h@)[t],
            decreases 8 - j,
        {
            let v = s.h[j];
            out[4 * j] = (v >> 24) as u8;
            out[4 * j + 1] = (v >> 16) as u8;
            out[4 * j + 2] = (v >> 8) as u8;
            out[4 * j + 3] = v as u8;
            proof {
                assert((4 * j) / 4 == j && (4 * j) % 4 == 0) by (nonlinear_arith);
                assert((4 * j + 1) / 4 == j && (4 * j + 1) % 4 == 1) by (nonlinear_arith);
                assert((4 * j + 2) / 4 == j && (4 * j + 2) % 4 == 2) by (nonlinear_arith);
                assert((4 * j + 3) / 4 == j && (4 * j + 3) % 4 == 3) by (nonlinear_arith);
                assert(v == s.h@[j as int]);
                assert((v >> 0u32) == v) by (bit_vector);
                assert(out@[4 * j as int] == serialize(s.h@)[4 * j as int]);
                assert(out@[(4 * j + 1) as int] == serialize(s.h@)[(4 * j + 1) as int]);
                assert(out@[(4 * j + 2) as int] == serialize(s.h@)[(4 * j + 2) as int]);
                assert(out@[(4 * j + 3) as int] == serialize(s.h@)[(4 * j + 3) as int]);
                assert forall|t: int| 0 <= t < 4 * (j + 1) implies out@[t] == serialize(s.h@)[t] by {
                    if t >= 4 * j {
                        assert(t == 4 * j || t == 4 * (j as int) + 1 || t == 4 * (j as int) + 2 || t == 4 * (j as int) + 3);
                    }
                }
            }
            j += 1;
        }
        proof {
            assert(out@ =~= serialize(s.h@));
            assert(out@ == spec_finish(st));
        }
        out
    }
}

/// Row 2: feeding `a` then `b` reaches the same state as feeding `a ++ b`,
/// so the digest after any chunking equals the digest of the whole message.
/// (This is [`lemma_feed_concat`] read at the level of `update`: by its
/// `ensures`, `update(a); update(b)` leaves the state `feed(feed(st, a), b)`
/// and `update(a ++ b)` leaves `feed(st, a ++ b)`; `finish` is a function of
/// that state, so the two digests agree.)
pub proof fn feed_pieces_is_whole(st: HashState, a: Seq<u8>, b: Seq<u8>)
    ensures
        feed(feed(st, a), b) == feed(st, a + b),
{
    lemma_feed_concat(st, a, b);
}

/// `sha256_direct()`: the digest of `data`.
// port: src/fundamental/sha256.c sha256_direct
pub fn sha256(data: &[u8]) -> (out: [u8; 32])
    ensures
        out@ == spec_finish(feed(spec_init(), data@)),
        out@ == fips_digest(data@),
{
    let mut s = Sha256::new();
    s.update(data);
    let out = s.finish();
    proof {
        lemma_fips(data@);
    }
    out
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
