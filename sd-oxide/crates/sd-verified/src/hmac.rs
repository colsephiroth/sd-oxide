// SPDX-License-Identifier: LGPL-2.1-or-later
//! HMAC-SHA256 (RFC 2104, FIPS 198), ported from systemd v263's
//! `hmac_sha256()` in `src/basic/hmac.c`.
//!
//! The code sits in `verus!` and is checked by [Verus], which proves that
//! nothing here panics, for any key and any message, and that
//! [`hmac_sha256`] returns the HMAC-SHA256 of RFC 2104 and FIPS 198: with
//! `H` the SHA-256 of [`crate::sha256`] and `B` = 64 the block size, the
//! result is `H((K0 ^ opad) || H((K0 ^ ipad) || m))`, where `K0` is the
//! key padded with zero bytes to `B` bytes (or `H(key)` so padded when the
//! key is longer than `B`), `ipad` is `0x36` and `opad` is `0x5c`, each
//! repeated `B` times ([`spec_hmac_sha256`]). The value is also tested
//! against the vectors of RFC 4231 (test cases 1 to 4, 6 and 7; case 5
//! truncates the output) and of upstream's `src/test/test-hmac.c`.
//!
//! One difference from the C code: upstream asserts that the key is not
//! empty. An empty key is well defined by RFC 2104 (a block of zeros) and
//! is accepted here.
//!
//! To check: `tools/verus.sh`.
//!
//! [Verus]: https://github.com/verus-lang/verus
// Verus proves the indexing in bounds.
#![allow(clippy::indexing_slicing, clippy::needless_range_loop, clippy::assign_op_pattern)]

use crate::sha256::{sha256, Sha256};
#[cfg(verus_keep_ghost)]
use crate::sha256::{fips_digest, lemma_feed_concat, lemma_fips, spec_init};
use vstd::prelude::*;

verus! {

/// `K0` of RFC 2104 and FIPS 198: the key padded with zero bytes to one
/// block (`B` = 64), or the SHA-256 of the key so padded when the key is
/// longer than a block. Transparent, with the zero padding spelled out, so
/// it carries no dependence on the hidden body of [`crate::sha256::zeros`].
pub open spec fn k0_spec(key: Seq<u8>) -> Seq<u8> {
    Seq::new(64, |i: int| k0_byte(key, i))
}

/// Byte `i` of [`k0_spec`].
pub open spec fn k0_byte(key: Seq<u8>, i: int) -> u8 {
    if key.len() > 64 {
        if i < 32 {
            fips_digest(key)[i]
        } else {
            0u8
        }
    } else {
        if i < key.len() {
            key[i]
        } else {
            0u8
        }
    }
}

/// `K0` XORed byte by byte with a byte repeated across the block: `ipad`
/// (`0x36`) before the message, `opad` (`0x5c`) before the inner digest.
pub open spec fn xor_pad(k0: Seq<u8>, pad: u8) -> Seq<u8> {
    Seq::new(64, |i: int| (k0[i] ^ pad) as u8)
}

/// HMAC-SHA256 of RFC 2104 and FIPS 198:
/// `H((K0 ^ opad) || H((K0 ^ ipad) || m))`, with `H` the SHA-256 of
/// [`fips_digest`] and `K0` of [`k0_spec`].
pub open spec fn spec_hmac_sha256(key: Seq<u8>, msg: Seq<u8>) -> Seq<u8> {
    let k0 = k0_spec(key);
    fips_digest(xor_pad(k0, 0x5c) + fips_digest(xor_pad(k0, 0x36) + msg))
}

/// `hmac_sha256()`: a key longer than a block is replaced by its hash; the
/// key, padded with zeros to a block and XORed with `0x36`, goes before the
/// message, and XORed with `0x5c` before the digest of that. The result is
/// the HMAC-SHA256 of [`spec_hmac_sha256`] (RFC 2104, FIPS 198).
// port: src/basic/hmac.c hmac_sha256
pub fn hmac_sha256(key: &[u8], input: &[u8]) -> (r: [u8; 32])
    ensures
        r@ == spec_hmac_sha256(key@, input@),
{
    let ghost k0 = k0_spec(key@);
    let mut inner: [u8; 64] = [0u8; 64];
    let mut outer: [u8; 64] = [0u8; 64];
    if key.len() > 64 {
        let replacement = sha256(key);
        let mut i: usize = 0;
        while i < 32
            invariant
                i <= 32,
                key.len() > 64,
                replacement@ == fips_digest(key@),
                forall|j: int| 0 <= j < i ==> inner@[j] == replacement@[j],
                forall|j: int| 0 <= j < i ==> outer@[j] == replacement@[j],
                forall|j: int| i <= j < 64 ==> inner@[j] == 0,
                forall|j: int| i <= j < 64 ==> outer@[j] == 0,
            decreases 32 - i,
        {
            inner[i] = replacement[i];
            outer[i] = replacement[i];
            i += 1;
        }
        proof {
            assert(inner@ =~= k0);
            assert(outer@ =~= k0);
        }
    } else {
        let mut i: usize = 0;
        while i < key.len()
            invariant
                i <= key.len() <= 64,
                forall|j: int| 0 <= j < i ==> inner@[j] == key@[j],
                forall|j: int| 0 <= j < i ==> outer@[j] == key@[j],
                forall|j: int| i <= j < 64 ==> inner@[j] == 0,
                forall|j: int| i <= j < 64 ==> outer@[j] == 0,
            decreases key.len() - i,
        {
            inner[i] = key[i];
            outer[i] = key[i];
            i += 1;
        }
        proof {
            assert(inner@ =~= k0);
            assert(outer@ =~= k0);
        }
    }
    let mut i: usize = 0;
    while i < 64
        invariant
            i <= 64,
            forall|j: int| i <= j < 64 ==> inner@[j] == k0[j],
            forall|j: int| i <= j < 64 ==> outer@[j] == k0[j],
            forall|j: int| 0 <= j < i ==> inner@[j] == (k0[j] ^ 0x36u8),
            forall|j: int| 0 <= j < i ==> outer@[j] == (k0[j] ^ 0x5cu8),
        decreases 64 - i,
    {
        inner[i] = inner[i] ^ 0x36;
        outer[i] = outer[i] ^ 0x5c;
        i += 1;
    }
    proof {
        assert(inner@ =~= xor_pad(k0, 0x36));
        assert(outer@ =~= xor_pad(k0, 0x5c));
    }
    let mut h = Sha256::new();
    h.update(&inner);
    h.update(input);
    let first = h.finish();
    proof {
        lemma_feed_concat(spec_init(), inner@, input@);
        lemma_fips(inner@ + input@);
        assert(first@ == fips_digest(xor_pad(k0, 0x36) + input@));
    }
    let mut h = Sha256::new();
    h.update(&outer);
    h.update(&first);
    let r = h.finish();
    proof {
        lemma_feed_concat(spec_init(), outer@, first@);
        lemma_fips(outer@ + first@);
        assert(r@ == fips_digest(xor_pad(k0, 0x5c) + first@));
        assert(r@ == spec_hmac_sha256(key@, input@));
    }
    r
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    fn hex(d: &[u8]) -> String {
        d.iter().map(|b| format!("{b:02x}")).collect()
    }

    /// RFC 4231, section 4.
    #[test]
    fn rfc_4231() {
        assert_eq!(
            hex(&hmac_sha256(&[0x0b; 20], b"Hi There")),
            "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7"
        );
        assert_eq!(
            hex(&hmac_sha256(b"Jefe", b"what do ya want for nothing?")),
            "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843"
        );
        assert_eq!(
            hex(&hmac_sha256(&[0xaa; 20], &[0xdd; 50])),
            "773ea91e36800e46854db8ebd09181a72959098b3ef8c122d9635514ced565fe"
        );
        let key4: Vec<u8> = (1..=25).collect();
        assert_eq!(
            hex(&hmac_sha256(&key4, &[0xcd; 50])),
            "82558a389a443c0ea4cc819899f2083a85f0faa3e578f8077a2e3ff46729665b"
        );
        assert_eq!(
            hex(&hmac_sha256(&[0xaa; 131], b"Test Using Larger Than Block-Size Key - Hash Key First")),
            "60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54"
        );
        assert_eq!(
            hex(&hmac_sha256(
                &[0xaa; 131],
                b"This is a test using a larger than block-size key and a larger than block-size data. The key needs to be hashed before being used by the HMAC algorithm."
            )),
            "9b09ffa71b942fcb27635fbcd5b0e944bfdc63644f0713938a7f51535c3a35e2"
        );
    }

    /// The vectors of upstream's `src/test/test-hmac.c`.
    #[test]
    fn upstream_vectors() {
        let h = |k: &str, v: &str| hex(&hmac_sha256(k.as_bytes(), v.as_bytes()));
        assert_eq!(h("waldo", ""), "cadd5e42114351181f3abff477641d88efb57d2b5641a1e5c6d623363a6d3bad");
        assert_eq!(h("waldo", "baldohaldo"), "c47ad5031ba21605e52c6ca68090d66a2dd5ccf84efa4bace15361a8cba63cda");
        assert_eq!(h("waldo", "baldo haldo"), "4e8974ad6c08b98cc2519cd1e27aa7195769fcf86db1dd7ceaab4d44c490ad69");
        assert_eq!(
            h("waldo", "baldo 4e8974ad6c08b98cc2519cd1e27aa7195769fcf86db1dd7ceaab4d44c490ad69 haldo"),
            "039f3df430b19753ffb493e5b90708f75c5210b63c6bcbef3374eb3f0a3f97f7"
        );
        let k = "4e8974ad6c08b98cc2519cd1e27aa7195769fcf86db1dd7ceaab4d44c490ad69";
        assert_eq!(h(k, "baldo haldo"), "c4cfaf48077cbb0bbd177a09e59ec4c248f4ca771503410f5b54b98d88d2f47b");
        assert_eq!(
            h(k, "supercalifragilisticexpialidocious"),
            "2c059e7a63c4c3b23f47966a65fd2f8a2f5d7161e2e90d78ff68866b5c375cb7"
        );
        assert_eq!(
            h(
                "4e8974ad6c08b98cc2519cd1e27aa7195769fcf86db1dd7ceaab4d44c490ad69c47ad5031ba21605e52c6ca68090d66a2dd5ccf84efa4bace15361a8cba63cda",
                "supercalifragilisticexpialidocious"
            ),
            "1dd1d1d45b9d9f9673dc9983c968c46ff3168e03cfeb4156a219eba1af4cff5f"
        );
    }
}
