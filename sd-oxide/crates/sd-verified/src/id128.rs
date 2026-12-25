// SPDX-License-Identifier: LGPL-2.1-or-later
//! 128-bit IDs as text and as values: the logic of systemd v263's
//! `src/libsystemd/sd-id128/sd-id128.c` and `id128-util.c` that touches
//! neither files nor the kernel. An ID is 16 bytes.
//!
//! The code sits in `verus!` and is checked by [Verus]. Verus proves, for
//! all inputs:
//!
//! - nothing here panics;
//! - [`to_string`] writes the 32 lower-case hex digits of `plain_spec()`
//!   and [`to_uuid_string`] the 36 characters of `uuid_spec()`
//!   (`lemma_charset`: digits `0-9a-f`, and dashes at 8, 13, 18 and 23 of
//!   the UUID form only);
//! - [`from_string`] accepts exactly three forms and nothing else
//!   (`parse_spec()`, `lemma_accepts`): 32 hex digits of either case; the
//!   36 characters of a UUID, dashes at 8, 13, 18 and 23; and that UUID
//!   after `urn:uuid:` in any case. The ID is the digits read as bytes in
//!   order;
//! - parsing what was formatted gives the ID back, from both forms
//!   (`lemma_roundtrip`);
//! - [`make_v4_uuid`] sets the version to 4 and the variant to 10 and
//!   leaves the other 122 bits alone; [`app_specific`] returns the first
//!   16 bytes of HMAC-SHA256 keyed by the base ID over the application ID
//!   (`crate::hmac::spec_hmac_sha256`), made such an ID
//!   (`app_specific_spec`);
//! - [`read_contents`], the decision of `id128_read_fd()` on what a file
//!   held: an ID it returns is the file's text without one optional final
//!   newline, parsed by `parse_spec()`, in a form the caller allowed, and
//!   not all zeros when the caller refuses that (`lemma_read`).
//!
//! Not proved: which errno value a refused file gives (tested).
//!
//! [`from_string`] is written from the grammar, not as upstream's loop;
//! that the two accept the same strings is what the differential test
//! `id128_differential` of the `libsystemd` crate compares.
//!
//! To check: `tools/verus.sh`.
//!
//! [Verus]: https://github.com/verus-lang/verus
// Verus proves the indexing in bounds.
#![allow(
    clippy::indexing_slicing,
    clippy::needless_range_loop,
    clippy::manual_range_contains,
    clippy::collapsible_else_if,
    clippy::nonminimal_bool,
    clippy::needless_return,
    clippy::byte_char_slices,
    clippy::collapsible_if,
    clippy::if_same_then_else,
    clippy::len_zero
)]

use crate::ascii::eq_nocase;
#[cfg(verus_keep_ghost)]
use crate::ascii::eq_nocase_spec;
use crate::hex::{hexchar, unhexchar};
#[cfg(verus_keep_ghost)]
use crate::hex::{hexchar_spec, lemma_hex_roundtrip, lemma_nibbles, unhexchar_spec};
use crate::hmac::hmac_sha256;
#[cfg(verus_keep_ghost)]
use crate::hmac::spec_hmac_sha256;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

pub const EINVAL: i32 = 22;

pub const ENOPKG: i32 = 65;

pub const EUCLEAN: i32 = 117;

pub const ENOMEDIUM: i32 = 123;

/// `c` is a hex digit of either case.
pub open spec fn is_hex(c: u8) -> bool {
    unhexchar_spec(c).is_some()
}

/// `c` is one of `0-9a-f`.
pub open spec fn is_lower_hex(c: u8) -> bool {
    (b'0' <= c <= b'9') || (b'a' <= c <= b'f')
}

/// Where the dashes of a UUID are.
pub open spec fn is_dash_pos(i: int) -> bool {
    i == 8 || i == 13 || i == 18 || i == 23
}

/// 32 hex digits.
pub open spec fn is_plain(s: Seq<u8>) -> bool {
    s.len() == 32 && forall|i: int| 0 <= i < 32 ==> is_hex(#[trigger] s[i])
}

/// 8, 4, 4, 4 and 12 hex digits with dashes between: RFC 4122.
pub open spec fn is_uuid(s: Seq<u8>) -> bool {
    s.len() == 36 && forall|i: int|
        0 <= i < 36 ==> if is_dash_pos(i) {
            #[trigger] s[i] == b'-'
        } else {
            is_hex(s[i])
        }
}

/// `urn:uuid:` in any case, then a UUID.
pub open spec fn is_urn(s: Seq<u8>) -> bool {
    s.len() == 45 && eq_nocase_spec(s.subrange(0, 9), URN@) && is_uuid(s.subrange(9, 45))
}

/// The number of dashes before byte `n` of a UUID.
pub open spec fn dashes(n: int) -> int {
    (if n >= 4 { 1int } else { 0 }) + (if n >= 6 { 1int } else { 0 }) + (if n >= 8 { 1int } else { 0 }) + (if n >= 10 { 1int } else { 0 })
}

/// Where the two digits of byte `n` start.
pub open spec fn pos(n: int, uuid: bool) -> int {
    2 * n + if uuid { dashes(n) } else { 0 }
}

/// The byte two hex digits at `s[i..]` stand for.
pub open spec fn pair_spec(s: Seq<u8>, i: int) -> u8 {
    ((unhexchar_spec(s[i]).unwrap() << 4) | unhexchar_spec(s[i + 1]).unwrap()) as u8
}

/// The 16 bytes whose digits are in `s`, in the plain or the UUID layout.
pub open spec fn bytes_spec(s: Seq<u8>, uuid: bool) -> Seq<u8> {
    Seq::new(16, |n: int| pair_spec(s, pos(n, uuid)))
}

/// `sd_id128_from_string()`: the ID a string stands for, if any.
pub open spec fn parse_spec(s: Seq<u8>) -> Option<Seq<u8>> {
    if is_plain(s) {
        Some(bytes_spec(s, false))
    } else if is_uuid(s) {
        Some(bytes_spec(s, true))
    } else if is_urn(s) {
        Some(bytes_spec(s.subrange(9, 45), true))
    } else {
        None
    }
}

/// Half of byte `i / 2`: the high half for an even `i`.
pub open spec fn nibble(id: Seq<u8>, i: int) -> u8 {
    if i % 2 == 0 {
        id[i / 2] >> 4
    } else {
        id[i / 2] & 15
    }
}

/// `sd_id128_to_string()`: 32 lower-case hex digits.
pub open spec fn plain_spec(id: Seq<u8>) -> Seq<u8> {
    Seq::new(32, |i: int| hexchar_spec(nibble(id, i)))
}

/// The number of dashes before character `i` of a UUID.
pub open spec fn dashes_before(i: int) -> int {
    (if i > 8 { 1int } else { 0 }) + (if i > 13 { 1int } else { 0 }) + (if i > 18 { 1int } else { 0 }) + (if i > 23 { 1int } else { 0 })
}

/// `sd_id128_to_uuid_string()`: the same digits with four dashes.
pub open spec fn uuid_spec(id: Seq<u8>) -> Seq<u8> {
    Seq::new(36, |i: int| if is_dash_pos(i) { b'-' } else { hexchar_spec(nibble(id, i - dashes_before(i))) })
}

/// `from_string()` accepts the three documented forms and nothing else;
/// what it accepts has 32, 36 or 45 characters.
pub proof fn lemma_accepts(s: Seq<u8>)
    ensures
        parse_spec(s).is_some() <==> (is_plain(s) || is_uuid(s) || is_urn(s)),
        parse_spec(s).is_some() ==> (s.len() == 32 || s.len() == 36 || s.len() == 45),
        parse_spec(s) matches Some(id) ==> id.len() == 16,
{
}

/// The formatted forms use only `0-9a-f`, and the UUID form dashes at 8,
/// 13, 18 and 23.
pub proof fn lemma_charset(id: Seq<u8>)
    requires
        id.len() == 16,
    ensures
        plain_spec(id).len() == 32,
        forall|i: int| 0 <= i < 32 ==> is_lower_hex(#[trigger] plain_spec(id)[i]),
        uuid_spec(id).len() == 36,
        forall|i: int| 0 <= i < 36 ==> if is_dash_pos(i) { #[trigger] uuid_spec(id)[i] == b'-' } else { is_lower_hex(uuid_spec(id)[i]) },
{
    assert forall|i: int| 0 <= i < 32 implies is_lower_hex(#[trigger] plain_spec(id)[i]) by {
        lemma_nibbles(id[i / 2]);
        lemma_hex_roundtrip(nibble(id, i));
    }
    assert forall|i: int| 0 <= i < 36 implies if is_dash_pos(i) { #[trigger] uuid_spec(id)[i] == b'-' } else { is_lower_hex(uuid_spec(id)[i]) } by {
        if !is_dash_pos(i) {
            let k = i - dashes_before(i);
            lemma_nibbles(id[k / 2]);
            lemma_hex_roundtrip(nibble(id, k));
        }
    }
}

/// Two digits written for a byte read back as that byte.
proof fn lemma_pair(c: u8)
    ensures
        (((unhexchar_spec(hexchar_spec(c >> 4)).unwrap() << 4) | unhexchar_spec(hexchar_spec(c & 15)).unwrap()) as u8) == c,
        is_hex(hexchar_spec(c >> 4)),
        is_hex(hexchar_spec(c & 15)),
{
    lemma_nibbles(c);
    lemma_hex_roundtrip(c >> 4);
    lemma_hex_roundtrip(c & 15);
}

/// Parsing the plain form of an ID gives the ID back.
pub proof fn lemma_roundtrip_plain(id: Seq<u8>)
    requires
        id.len() == 16,
    ensures
        parse_spec(plain_spec(id)) == Some(id),
{
    let p = plain_spec(id);
    assert forall|i: int| 0 <= i < 32 implies is_hex(#[trigger] p[i]) by {
        lemma_pair(id[i / 2]);
    }
    assert(is_plain(p));
    assert forall|n: int| 0 <= n < 16 implies #[trigger] bytes_spec(p, false)[n] == id[n] by {
        lemma_pair(id[n]);
        assert((2 * n) % 2 == 0 && (2 * n) / 2 == n && (2 * n + 1) % 2 == 1 && (2 * n + 1) / 2 == n);
        assert(p[2 * n] == hexchar_spec(id[n] >> 4));
        assert(p[2 * n + 1] == hexchar_spec(id[n] & 15));
    }
    assert(bytes_spec(p, false) =~= id);
}

/// The two characters of byte `n` in the UUID form.
proof fn lemma_uuid_at(id: Seq<u8>, n: int)
    requires
        id.len() == 16,
        0 <= n < 16,
    ensures
        uuid_spec(id)[pos(n, true)] == hexchar_spec(id[n] >> 4),
        uuid_spec(id)[pos(n, true) + 1] == hexchar_spec(id[n] & 15),
{
    let q = pos(n, true);
    assert(0 <= q && q + 1 < 36);
    assert(!is_dash_pos(q) && !is_dash_pos(q + 1));
    assert(q - dashes_before(q) == 2 * n);
    assert(q + 1 - dashes_before(q + 1) == 2 * n + 1);
    assert((2 * n) % 2 == 0 && (2 * n) / 2 == n && (2 * n + 1) % 2 == 1 && (2 * n + 1) / 2 == n);
}

/// Parsing the UUID form of an ID gives the ID back.
pub proof fn lemma_roundtrip_uuid(id: Seq<u8>)
    requires
        id.len() == 16,
    ensures
        parse_spec(uuid_spec(id)) == Some(id),
{
    let u = uuid_spec(id);
    assert forall|i: int| 0 <= i < 36 implies if is_dash_pos(i) { #[trigger] u[i] == b'-' } else { is_hex(u[i]) } by {
        if !is_dash_pos(i) {
            lemma_pair(id[(i - dashes_before(i)) / 2]);
        }
    }
    assert(is_uuid(u));
    assert(!is_plain(u));
    assert forall|n: int| 0 <= n < 16 implies #[trigger] bytes_spec(u, true)[n] == id[n] by {
        lemma_pair(id[n]);
        lemma_uuid_at(id, n);
    }
    assert(bytes_spec(u, true) =~= id);
}

/// Parsing what was formatted gives the ID back, from both forms.
pub proof fn lemma_roundtrip(id: Seq<u8>)
    requires
        id.len() == 16,
    ensures
        parse_spec(plain_spec(id)) == Some(id),
        parse_spec(uuid_spec(id)) == Some(id),
{
    lemma_roundtrip_plain(id);
    lemma_roundtrip_uuid(id);
}

/// `sd_id128_to_string()`, without the NUL.
// port: src/libsystemd/sd-id128/sd-id128.c sd_id128_to_string tested=id128_differential
pub fn to_string(id: &[u8; 16]) -> (r: [u8; 32])
    ensures
        r@ == plain_spec(id@),
{
    let mut out: [u8; 32] = [0u8; 32];
    let mut n: usize = 0;
    while n < 16
        invariant
            n <= 16,
            forall|i: int| 0 <= i < 2 * n ==> out@[i] == hexchar_spec(nibble(id@, i)),
        decreases 16 - n,
    {
        proof {
            lemma_nibbles(id@[n as int]);
        }
        out[2 * n] = hexchar(id[n] >> 4);
        out[2 * n + 1] = hexchar(id[n] & 15);
        n += 1;
    }
    assert(out@ =~= plain_spec(id@));
    out
}

/// The number of dashes before byte `n` of a UUID.
fn dashes_exec(n: usize) -> (r: usize)
    requires
        n < 16,
    ensures
        r == dashes(n as int),
        r <= 4,
{
    (if n >= 4 { 1usize } else { 0 }) + (if n >= 6 { 1usize } else { 0 }) + (if n >= 8 { 1usize } else { 0 }) + (if n >= 10 { 1usize } else { 0 })
}

/// `sd_id128_to_uuid_string()`, without the NUL.
// port: src/libsystemd/sd-id128/sd-id128.c sd_id128_to_uuid_string tested=id128_differential
pub fn to_uuid_string(id: &[u8; 16]) -> (r: [u8; 36])
    ensures
        r@ == uuid_spec(id@),
{
    let mut out: [u8; 36] = [b'-'; 36];
    let mut n: usize = 0;
    while n < 16
        invariant
            n <= 16,
            forall|i: int| 0 <= i < 36 && is_dash_pos(i) ==> out@[i] == b'-',
            forall|i: int| 0 <= i < pos(n as int, true) && !is_dash_pos(i) ==> out@[i] == hexchar_spec(nibble(id@, i - dashes_before(i))),
        decreases 16 - n,
    {
        proof {
            lemma_nibbles(id@[n as int]);
        }
        let q = 2 * n + dashes_exec(n);
        assert(!is_dash_pos(q as int) && !is_dash_pos(q + 1));
        assert(q - dashes_before(q as int) == 2 * n);
        assert(q + 1 - dashes_before(q + 1) == 2 * n + 1);
        out[q] = hexchar(id[n] >> 4);
        out[q + 1] = hexchar(id[n] & 15);
        n += 1;
    }
    assert(out@ =~= uuid_spec(id@));
    out
}

/// Byte `m` of `s` in the given layout is two hex digits.
pub open spec fn digits_ok(s: Seq<u8>, m: int, uuid: bool) -> bool {
    is_hex(s[pos(m, uuid)]) && is_hex(s[pos(m, uuid) + 1])
}

/// The 16 bytes of an ID laid out as 32 digits, or as a UUID: `None`
/// unless `s` is exactly that.
fn parse_fixed(s: &[u8], uuid: bool) -> (r: Option<[u8; 16]>)
    requires
        s.len() == (if uuid { 36int } else { 32int }),
    ensures
        match r {
            Some(id) => (if uuid { is_uuid(s@) } else { is_plain(s@) }) && id@ == bytes_spec(s@, uuid),
            None => !(if uuid { is_uuid(s@) } else { is_plain(s@) }),
        },
{
    if uuid {
        if s[8] != b'-' || s[13] != b'-' || s[18] != b'-' || s[23] != b'-' {
            assert(is_dash_pos(8) && is_dash_pos(13) && is_dash_pos(18) && is_dash_pos(23));
            return None;
        }
    }
    let mut out: [u8; 16] = [0u8; 16];
    let mut n: usize = 0;
    while n < 16
        invariant
            n <= 16,
            s.len() == (if uuid { 36int } else { 32int }),
            forall|m: int| 0 <= m < n ==> #[trigger] digits_ok(s@, m, uuid),
            forall|m: int| 0 <= m < n ==> out@[m] == pair_spec(s@, pos(m, uuid)),
        decreases 16 - n,
    {
        let q = 2 * n + if uuid { dashes_exec(n) } else { 0 };
        assert(q == pos(n as int, uuid));
        assert(uuid ==> !is_dash_pos(q as int) && !is_dash_pos(q + 1));
        let a = match unhexchar(s[q]) {
            Some(a) => a,
            None => {
                return None;
            },
        };
        let b = match unhexchar(s[q + 1]) {
            Some(b) => b,
            None => {
                return None;
            },
        };
        assert(a < 16 && b < 16);
        assert(digits_ok(s@, n as int, uuid));
        assert((a << 4) | b == (((a << 4) | b) as u8)) by (bit_vector)
            requires
                a < 16,
                b < 16,
        ;
        out[n] = (a << 4) | b;
        n += 1;
    }
    assert(out@ =~= bytes_spec(s@, uuid));
    if uuid {
        assert forall|i: int| 0 <= i < 36 implies if is_dash_pos(i) { #[trigger] s@[i] == b'-' } else { is_hex(s@[i]) } by {
            if !is_dash_pos(i) {
                let k = i - dashes_before(i);
                let m = k / 2;
                assert(0 <= m < 16);
                assert(digits_ok(s@, m, uuid));
                assert(pos(m, true) == i || pos(m, true) + 1 == i);
            }
        }
    } else {
        assert forall|i: int| 0 <= i < 32 implies is_hex(#[trigger] s@[i]) by {
            let m = i / 2;
            assert(0 <= m < 16);
            assert(digits_ok(s@, m, uuid));
            assert(pos(m, false) == i || pos(m, false) + 1 == i);
        }
    }
    Some(out)
}

pub const URN: [u8; 9] = [b'u', b'r', b'n', b':', b'u', b'u', b'i', b'd', b':'];

/// `sd_id128_from_string()`: `s` is the string without its NUL.
// port: src/libsystemd/sd-id128/sd-id128.c sd_id128_from_string tested=id128_differential
pub fn from_string(s: &[u8]) -> (r: Option<[u8; 16]>)
    ensures
        match r {
            Some(id) => parse_spec(s@) == Some(id@),
            None => parse_spec(s@).is_none(),
        },
{
    if s.len() == 32 {
        parse_fixed(s, false)
    } else if s.len() == 36 {
        parse_fixed(s, true)
    } else if s.len() == 45 {
        if !eq_nocase(slice_subrange(s, 0, 9), &URN) {
            return None;
        }
        parse_fixed(slice_subrange(s, 9, 45), true)
    } else {
        None
    }
}

/// All 16 bytes are zero.
pub open spec fn null_spec(id: Seq<u8>) -> bool {
    forall|i: int| 0 <= i < 16 ==> id[i] == 0
}

pub fn is_null(id: &[u8; 16]) -> (r: bool)
    ensures
        r == null_spec(id@),
{
    let mut i: usize = 0;
    while i < 16
        invariant
            i <= 16,
            forall|j: int| 0 <= j < i ==> id@[j] == 0,
        decreases 16 - i,
    {
        if id[i] != 0 {
            return false;
        }
        i += 1;
    }
    true
}

/// A version 4 UUID in the DCE variant: RFC 4122, 4.1.1 and 4.1.3.
pub open spec fn is_v4(id: Seq<u8>) -> bool {
    id.len() == 16 && id[6] >> 4 == 4 && id[8] >> 6 == 2
}

/// `id128_make_v4_uuid()`: version 4, variant 10, the other bits kept.
// port: src/libsystemd/sd-id128/id128-util.c id128_make_v4_uuid tested=id128_differential
pub fn make_v4_uuid(id: [u8; 16]) -> (r: [u8; 16])
    ensures
        is_v4(r@),
        forall|i: int| 0 <= i < 16 && i != 6 && i != 8 ==> r@[i] == id@[i],
        r@[6] & 0x0f == id@[6] & 0x0f,
        r@[8] & 0x3f == id@[8] & 0x3f,
{
    let mut r = id;
    let a = id[6];
    let b = id[8];
    r[6] = (a & 0x0f) | 0x40;
    r[8] = (b & 0x3f) | 0x80;
    assert((((a & 0x0f) | 0x40) as u8) >> 4 == 4 && (((a & 0x0f) | 0x40) as u8) & 0x0f == a & 0x0f) by (bit_vector);
    assert((((b & 0x3f) | 0x80) as u8) >> 6 == 2 && (((b & 0x3f) | 0x80) as u8) & 0x3f == b & 0x3f) by (bit_vector);
    r
}

/// The 16 bytes `id128_make_v4_uuid()` produces from a 16-byte input:
/// version 4 in byte 6, variant 10 in byte 8, the other 122 bits kept.
pub open spec fn v4_of(id: Seq<u8>) -> Seq<u8> {
    Seq::new(
        16,
        |i: int|
            if i == 6 {
                ((id[6] & 0x0f) | 0x40) as u8
            } else if i == 8 {
                ((id[8] & 0x3f) | 0x80) as u8
            } else {
                id[i]
            },
    )
}

/// The value of `sd_id128_get_app_specific()`: the first 16 bytes of the
/// HMAC-SHA256 keyed with `base` over `app`, made a version-4 UUID.
pub open spec fn app_specific_spec(base: Seq<u8>, app: Seq<u8>) -> Seq<u8> {
    v4_of(spec_hmac_sha256(base, app).subrange(0, 16))
}

/// The value of `sd_id128_get_app_specific()`: the first 16 bytes of
/// HMAC-SHA256 keyed with `base` over `app`, made a v4 UUID.
// port: src/libsystemd/sd-id128/sd-id128.c sd_id128_get_app_specific tested=id128_differential
pub fn app_specific(base: &[u8; 16], app: &[u8; 16]) -> (r: [u8; 16])
    ensures
        is_v4(r@),
        r@ == app_specific_spec(base@, app@),
{
    let mac = hmac_sha256(base, app);
    let mut half: [u8; 16] = [0u8; 16];
    let mut i: usize = 0;
    while i < 16
        invariant
            i <= 16,
            mac@ == spec_hmac_sha256(base@, app@),
            forall|j: int| 0 <= j < i ==> half@[j] == mac@[j],
        decreases 16 - i,
    {
        half[i] = mac[i];
        i += 1;
    }
    let r = make_v4_uuid(half);
    proof {
        assert(half@ =~= mac@.subrange(0, 16));
        assert(mac@.subrange(0, 16) == spec_hmac_sha256(base@, app@).subrange(0, 16));
        let r6 = r@[6];
        let h6 = half@[6];
        let r8 = r@[8];
        let h8 = half@[8];
        assert(r6 == ((h6 & 0x0f) | 0x40) as u8) by (bit_vector)
            requires
                r6 >> 4 == 4,
                r6 & 0x0f == h6 & 0x0f,
        ;
        assert(r8 == ((h8 & 0x3f) | 0x80) as u8) by (bit_vector)
            requires
                r8 >> 6 == 2,
                r8 & 0x3f == h8 & 0x3f,
        ;
        assert(r@ =~= app_specific_spec(base@, app@));
    }
    r
}

/// The formats a caller of `id128_read_fd()` allows: `ID128_FORMAT_PLAIN`,
/// `ID128_FORMAT_UUID`, `ID128_REFUSE_NULL`.
pub struct ReadFlags {
    pub plain: bool,
    pub uuid: bool,
    pub refuse_null: bool,
}

/// `s` up to its first NUL: what C sees of a buffer as a string.
pub open spec fn cstr_spec(s: Seq<u8>) -> Seq<u8>
    decreases s.len(),
{
    if s.len() == 0 || s[0] == 0 {
        Seq::empty()
    } else {
        seq![s[0]].add(cstr_spec(s.subrange(1, s.len() as int)))
    }
}

/// The text of the ID in a file of `l` bytes that may end in a newline:
/// `None` if the length is none an ID file can have.
pub open spec fn body_len(buf: Seq<u8>) -> Option<int> {
    let l = buf.len();
    if l == 32 || l == 36 {
        Some(l as int)
    } else if (l == 33 || l == 37) && buf[l - 1] == b'\n' {
        Some(l - 1)
    } else {
        None
    }
}

/// An ID that `read_contents()` returns is the file's text, less one
/// final newline, parsed as `sd_id128_from_string()` parses the string C
/// sees there, in a layout the caller allowed, and is not all zeros if
/// the caller refuses that.
pub proof fn lemma_read(buf: Seq<u8>, f: ReadFlags, id: Seq<u8>)
    requires
        read_spec(buf, f) == Some(id),
    ensures
        body_len(buf) matches Some(n) && parse_spec(cstr_spec(buf.subrange(0, n))) == Some(id) && (if n == 32 { f.plain } else { f.uuid }),
        f.refuse_null ==> !null_spec(id),
        id.len() == 16,
{
    let n = body_len(buf).unwrap();
    lemma_accepts(cstr_spec(buf.subrange(0, n)));
}

/// What `read_contents()` returns on success.
pub open spec fn read_spec(buf: Seq<u8>, f: ReadFlags) -> Option<Seq<u8>> {
    match body_len(buf) {
        Some(n) => if (if n == 32 { f.plain } else { f.uuid }) {
            match parse_spec(cstr_spec(buf.subrange(0, n))) {
                Some(id) => if f.refuse_null && null_spec(id) {
                    None
                } else {
                    Some(id)
                },
                None => None,
            }
        } else {
            None
        },
        None => None,
    }
}

/// The part of `s` before its first NUL.
fn cstr(s: &[u8]) -> (r: &[u8])
    ensures
        r@ == cstr_spec(s@),
{
    let mut i: usize = 0;
    proof {
        assert(s@.subrange(0, s@.len() as int) =~= s@);
        assert(s@.subrange(0, 0).add(cstr_spec(s@)) =~= cstr_spec(s@));
    }
    while i < s.len() && s[i] != 0
        invariant
            i <= s.len(),
            cstr_spec(s@) == s@.subrange(0, i as int).add(cstr_spec(s@.subrange(i as int, s@.len() as int))),
        decreases s.len() - i,
    {
        proof {
            let t = s@.subrange(i as int, s@.len() as int);
            assert(t.subrange(1, t.len() as int) =~= s@.subrange(i + 1, s@.len() as int));
            assert(s@.subrange(0, i as int).add(seq![t[0]]) =~= s@.subrange(0, i + 1));
            assert(s@.subrange(0, i as int).add(seq![t[0]].add(cstr_spec(t.subrange(1, t.len() as int)))) =~= s@.subrange(0, i as int).add(
                seq![t[0]],
            ).add(cstr_spec(t.subrange(1, t.len() as int))));
        }
        i += 1;
    }
    proof {
        assert(cstr_spec(s@.subrange(i as int, s@.len() as int)) =~= Seq::<u8>::empty());
        assert(s@.subrange(0, i as int).add(Seq::empty()) =~= s@.subrange(0, i as int));
    }
    slice_subrange(s, 0, i)
}

pub const UNINITIALIZED: [u8; 14] = [b'u', b'n', b'i', b'n', b'i', b't', b'i', b'a', b'l', b'i', b'z', b'e', b'd', b'\n'];

/// `id128_read_fd()` after the read: `buf` is what the file held, up to
/// 38 bytes of it. The errors are upstream's: `ENOMEDIUM` for an empty
/// file and for a refused all-zero ID, `ENOPKG` for `uninitialized`,
/// `EINVAL` for anything else of 13 or 14 bytes, `EUCLEAN` for the rest.
// port: src/libsystemd/sd-id128/id128-util.c id128_read_fd
pub fn read_contents(buf: &[u8], f: &ReadFlags) -> (r: Result<[u8; 16], i32>)
    ensures
        match r {
            Ok(id) => read_spec(buf@, *f) == Some(id@),
            Err(e) => read_spec(buf@, *f).is_none() && (e == ENOMEDIUM || e == ENOPKG || e == EINVAL || e == EUCLEAN),
        },
{
    let l = buf.len();
    if l == 0 {
        return Err(ENOMEDIUM);
    }
    if l == 13 || l == 14 {
        // strneq(buffer, "uninitialized\n", l)
        let mut i: usize = 0;
        while i < l
            invariant
                i <= l,
                l == buf.len(),
                l <= 14,
            decreases l - i,
        {
            if buf[i] != UNINITIALIZED[i] {
                return Err(EINVAL);
            }
            i += 1;
        }
        return Err(ENOPKG);
    }
    let n: usize = if l == 32 || l == 36 {
        l
    } else if l == 33 || l == 37 {
        if buf[l - 1] != b'\n' {
            return Err(EUCLEAN);
        }
        l - 1
    } else {
        return Err(EUCLEAN);
    };
    if !(if n == 32 { f.plain } else { f.uuid }) {
        return Err(EUCLEAN);
    }
    // buffer[n] = 0, and sd_id128_from_string() of the C string there.
    let id = match from_string(cstr(slice_subrange(buf, 0, n))) {
        Some(id) => id,
        None => {
            return Err(EUCLEAN);
        },
    };
    if f.refuse_null && is_null(&id) {
        return Err(ENOMEDIUM);
    }
    assert(body_len(buf@) == Some(n as int));
    assert(parse_spec(cstr_spec(buf@.subrange(0, n as int))) == Some(id@));
    Ok(id)
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    const ID: [u8; 16] = [0x01, 0x23, 0x45, 0x67, 0x89, 0xab, 0xcd, 0xef, 0xfe, 0xdc, 0xba, 0x98, 0x76, 0x54, 0x32, 0x10];

    #[test]
    fn formats() {
        assert_eq!(&to_string(&ID), b"0123456789abcdeffedcba9876543210");
        assert_eq!(&to_uuid_string(&ID), b"01234567-89ab-cdef-fedc-ba9876543210");
    }

    #[test]
    fn parses_three_forms_and_nothing_else() {
        assert_eq!(from_string(b"0123456789abcdeffedcba9876543210"), Some(ID));
        assert_eq!(from_string(b"0123456789ABCDEFFEDCBA9876543210"), Some(ID));
        assert_eq!(from_string(b"01234567-89ab-cdef-fedc-ba9876543210"), Some(ID));
        assert_eq!(from_string(b"urn:uuid:01234567-89ab-cdef-fedc-ba9876543210"), Some(ID));
        assert_eq!(from_string(b"URN:UUID:01234567-89ab-cdef-fedc-ba9876543210"), Some(ID));
        for bad in [
            &b""[..],
            b"0123456789abcdeffedcba987654321",
            b"0123456789abcdeffedcba98765432100",
            b"0123456789abcdeffedcba987654321g",
            b"01234567-89abcdef-fedc-ba9876543210",
            b"0123456789ab-cdef-fedc-ba9876543210",
            b"01234567-89ab-cdef-fedc-ba987654321-",
            b"01234567-89ab-cdef-fedcba9876543210",
            b"urn:uuid:0123456789abcdeffedcba9876543210",
            b"urn:uuid 01234567-89ab-cdef-fedc-ba9876543210",
            b"-0123456789abcdeffedcba9876543210",
            b"01234567-89ab-cdef-fedc-ba9876543210\n",
        ] {
            assert_eq!(from_string(bad), None, "{:?}", String::from_utf8_lossy(bad));
        }
    }

    #[test]
    fn round_trips() {
        let mut id = [0u8; 16];
        for k in 0..2000u32 {
            for (i, b) in id.iter_mut().enumerate() {
                *b = (k.wrapping_mul(2654435761).rotate_left(i as u32) >> 5) as u8;
            }
            assert_eq!(from_string(&to_string(&id)), Some(id));
            assert_eq!(from_string(&to_uuid_string(&id)), Some(id));
        }
    }

    #[test]
    fn v4() {
        let r = make_v4_uuid([0xff; 16]);
        assert_eq!(r[6], 0x4f);
        assert_eq!(r[8], 0xbf);
        let r = make_v4_uuid([0; 16]);
        assert_eq!(r[6], 0x40);
        assert_eq!(r[8], 0x80);
    }

    #[test]
    fn file_contents() {
        let plain = ReadFlags { plain: true, uuid: false, refuse_null: true };
        let uuid = ReadFlags { plain: false, uuid: true, refuse_null: true };
        assert_eq!(read_contents(b"0123456789abcdeffedcba9876543210\n", &plain), Ok(ID));
        assert_eq!(read_contents(b"0123456789abcdeffedcba9876543210", &plain), Ok(ID));
        assert_eq!(read_contents(b"01234567-89ab-cdef-fedc-ba9876543210\n", &uuid), Ok(ID));
        assert_eq!(read_contents(b"01234567-89ab-cdef-fedc-ba9876543210\n", &plain), Err(EUCLEAN));
        assert_eq!(read_contents(b"0123456789abcdeffedcba9876543210\n", &uuid), Err(EUCLEAN));
        assert_eq!(read_contents(b"", &plain), Err(ENOMEDIUM));
        assert_eq!(read_contents(b"uninitialized\n", &plain), Err(ENOPKG));
        assert_eq!(read_contents(b"uninitialized", &plain), Err(ENOPKG));
        assert_eq!(read_contents(b"uninitialised\n", &plain), Err(EINVAL));
        assert_eq!(read_contents(b"0123456789abc", &plain), Err(EINVAL));
        assert_eq!(read_contents(b"00000000000000000000000000000000\n", &plain), Err(ENOMEDIUM));
        assert_eq!(read_contents(b"0123456789abcdeffedcba9876543210\n\n", &plain), Err(EUCLEAN));
        assert_eq!(read_contents(b"0123456789abcdeffedcba9876543210 ", &plain), Err(EUCLEAN));
        // What C sees of the buffer is a string: 32 digits, a NUL and three
        // more bytes are 36 bytes that hold a plain ID.
        assert_eq!(read_contents(b"0123456789abcdeffedcba9876543210\0abc", &uuid), Ok(ID));
    }
}
