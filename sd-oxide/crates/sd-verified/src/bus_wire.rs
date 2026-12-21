// SPDX-License-Identifier: LGPL-2.1-or-later
//! The D-Bus wire format below the level of a message: alignment and
//! padding, integers in either byte order, and the strings, object paths
//! and signatures of a marshalled block, read from untrusted bytes the
//! way systemd v263's `src/libsystemd/sd-bus/bus-message.c` reads them
//! (`message_peek_fields()`, `message_peek_body()`, `validate_nul()`,
//! `validate_string()`, `validate_signature()`, `validate_object_path()`,
//! and the string and signature parts of `message_peek_field_string()`,
//! `message_peek_field_signature()` and `sd_bus_message_read_basic()`).
//!
//! A block is a slice and a limit: only `data[..limit]` belongs to it.
//! Offsets count from the start of the slice, which is where alignment
//! counts from (the header fields and the body of a message each start on
//! an 8-byte boundary of the message).
//!
//! The code sits in `verus!` and is checked by [Verus]. Verus proves, for
//! all inputs:
//!
//! - nothing here panics: every index is in bounds, no arithmetic
//!   overflows, every loop ends;
//! - [`peek`] gives a range that starts at the next multiple of the
//!   alignment, lies inside the block, and is preceded by padding that is
//!   all zero and shorter than the alignment; it never accepts a range
//!   that reaches past the limit;
//! - [`string_at`] and [`signature_at`] give a range inside the block
//!   that is followed by a NUL byte inside the block, has no NUL in it,
//!   and is valid for its kind: UTF-8 as `utf8_valid_spec()`, an object
//!   path, an interface, member or bus name, a signature;
//! - an integer written by [`push_u16`], [`push_u32`], [`push_u64`] or
//!   [`set_u32`] in a byte order is read back by [`get_u16`],
//!   [`get_u32`], [`get_u64`] in that order as the same value
//!   (`lemma_u16_round_trip`, `lemma_u32_round_trip`,
//!   `lemma_u64_round_trip`);
//! - [`pad_to`] appends the fewest zero bytes that align the length.
//!
//! To check: `tools/verus.sh`.
//!
//! [Verus]: https://github.com/verus-lang/verus
#![allow(
    clippy::indexing_slicing,
    clippy::manual_range_contains,
    clippy::collapsible_else_if,
    clippy::collapsible_if,
    clippy::if_same_then_else,
    clippy::len_zero,
    clippy::needless_bool,
    clippy::needless_return,
    clippy::nonminimal_bool,
    clippy::question_mark,
    clippy::identity_op,
    clippy::manual_is_multiple_of
)]

use crate::bus_names::{interface_name_is_valid, member_name_is_valid, object_path_is_valid, service_name_is_valid};
#[cfg(verus_keep_ghost)]
use crate::bus_names::{interface_name_spec, member_name_spec, object_path_spec, service_name_spec};
use crate::bus_signature::is_valid;
#[cfg(verus_keep_ghost)]
use crate::bus_signature::valid_spec;
use crate::utf8::utf8_valid;
#[cfg(verus_keep_ghost)]
use crate::utf8::utf8_valid_spec;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// An alignment of the wire format.
pub open spec fn is_align(a: usize) -> bool {
    a == 1 || a == 2 || a == 4 || a == 8
}

/// `ALIGN_TO()`: the next multiple of `a` from `i` on; `None` if there is
/// none in a `usize`.
pub fn align_to(i: usize, a: usize) -> (r: Option<usize>)
    requires
        is_align(a),
    ensures
        r matches Some(v) ==> i <= v < i + a && v % a == 0,
        r.is_none() ==> i + a > usize::MAX,
{
    let rem = i % a;
    if rem == 0 {
        Some(i)
    } else {
        match i.checked_add(a - rem) {
            Some(v) => {
                assert(v % a == 0) by {
                    if a == 2 {
                        assert((i + (2 - i % 2)) % 2 == 0);
                    } else if a == 4 {
                        assert((i + (4 - i % 4)) % 4 == 0);
                    } else if a == 8 {
                        assert((i + (8 - i % 8)) % 8 == 0);
                    }
                }
                Some(v)
            },
            None => None,
        }
    }
}

/// `message_peek_fields()` and `message_peek_body()`: the range of
/// `nbytes` bytes at the next multiple of `align` from `rindex` on, if
/// it lies in `data[..limit]` and the padding before it is zero. `None`
/// is upstream's `-EBADMSG`.
// port: src/libsystemd/sd-bus/bus-message.c message_peek_fields
// port: src/libsystemd/sd-bus/bus-message.c message_peek_body
pub fn peek(data: &[u8], limit: usize, rindex: usize, align: usize, nbytes: usize) -> (r: Option<(usize, usize)>)
    requires
        limit <= data.len(),
        is_align(align),
    ensures
        r matches Some((start, end)) ==> {
            &&& rindex <= start < rindex + align
            &&& start % align == 0
            &&& end == start + nbytes
            &&& end <= limit
            &&& forall|k: int| rindex <= k < start ==> data[k] == 0
        },
{
    let start = match align_to(rindex, align) {
        Some(v) => v,
        None => return None,
    };
    if start > limit {
        return None;
    }
    let end = match start.checked_add(nbytes) {
        Some(v) => v,
        None => return None,
    };
    if end > limit {
        return None;
    }
    let mut k = rindex;
    while k < start
        invariant
            rindex <= k <= start <= limit <= data.len(),
            forall|j: int| rindex <= j < k ==> data[j] == 0,
        decreases start - k,
    {
        if data[k] != 0 {
            return None;
        }
        k += 1;
    }
    Some((start, end))
}

pub open spec fn u16_at(s: Seq<u8>, at: int, big: bool) -> u16 {
    if big {
        (s[at] as u16) << 8 | (s[at + 1] as u16)
    } else {
        (s[at + 1] as u16) << 8 | (s[at] as u16)
    }
}

pub open spec fn u32_at(s: Seq<u8>, at: int, big: bool) -> u32 {
    if big {
        (s[at] as u32) << 24 | (s[at + 1] as u32) << 16 | (s[at + 2] as u32) << 8 | (s[at + 3] as u32)
    } else {
        (s[at + 3] as u32) << 24 | (s[at + 2] as u32) << 16 | (s[at + 1] as u32) << 8 | (s[at] as u32)
    }
}

pub open spec fn u64_at(s: Seq<u8>, at: int, big: bool) -> u64 {
    if big {
        (u32_at(s, at, true) as u64) << 32 | (u32_at(s, at + 4, true) as u64)
    } else {
        (u32_at(s, at + 4, false) as u64) << 32 | (u32_at(s, at, false) as u64)
    }
}

/// A 16-bit integer at `at`, big-endian if `big`.
pub fn get_u16(data: &[u8], at: usize, big: bool) -> (r: u16)
    requires
        at + 2 <= data.len(),
    ensures
        r == u16_at(data@, at as int, big),
{
    if big {
        (data[at] as u16) << 8 | (data[at + 1] as u16)
    } else {
        (data[at + 1] as u16) << 8 | (data[at] as u16)
    }
}

/// A 32-bit integer at `at`, big-endian if `big`.
pub fn get_u32(data: &[u8], at: usize, big: bool) -> (r: u32)
    requires
        at + 4 <= data.len(),
    ensures
        r == u32_at(data@, at as int, big),
{
    if big {
        (data[at] as u32) << 24 | (data[at + 1] as u32) << 16 | (data[at + 2] as u32) << 8 | (data[at + 3] as u32)
    } else {
        (data[at + 3] as u32) << 24 | (data[at + 2] as u32) << 16 | (data[at + 1] as u32) << 8 | (data[at] as u32)
    }
}

/// A 64-bit integer at `at`, big-endian if `big`.
pub fn get_u64(data: &[u8], at: usize, big: bool) -> (r: u64)
    requires
        at + 8 <= data.len(),
    ensures
        r == u64_at(data@, at as int, big),
{
    if big {
        (get_u32(data, at, true) as u64) << 32 | (get_u32(data, at + 4, true) as u64)
    } else {
        (get_u32(data, at + 4, false) as u64) << 32 | (get_u32(data, at, false) as u64)
    }
}

pub open spec fn u16_bytes(v: u16, big: bool) -> Seq<u8> {
    if big {
        seq![(v >> 8) as u8, (v & 0xff) as u8]
    } else {
        seq![(v & 0xff) as u8, (v >> 8) as u8]
    }
}

pub open spec fn u32_bytes(v: u32, big: bool) -> Seq<u8> {
    if big {
        seq![(v >> 24) as u8, ((v >> 16) & 0xff) as u8, ((v >> 8) & 0xff) as u8, (v & 0xff) as u8]
    } else {
        seq![(v & 0xff) as u8, ((v >> 8) & 0xff) as u8, ((v >> 16) & 0xff) as u8, (v >> 24) as u8]
    }
}

pub open spec fn u64_bytes(v: u64, big: bool) -> Seq<u8> {
    if big {
        u32_bytes((v >> 32) as u32, true) + u32_bytes((v & 0xffff_ffff) as u32, true)
    } else {
        u32_bytes((v & 0xffff_ffff) as u32, false) + u32_bytes((v >> 32) as u32, false)
    }
}

pub proof fn lemma_u16_round_trip(v: u16, big: bool)
    ensures
        u16_bytes(v, big).len() == 2,
        u16_at(u16_bytes(v, big), 0, big) == v,
{
    assert((((v >> 8) as u8) as u16) << 8 | (((v & 0xff) as u8) as u16) == v) by (bit_vector);
}

pub proof fn lemma_u32_round_trip(v: u32, big: bool)
    ensures
        u32_bytes(v, big).len() == 4,
        u32_at(u32_bytes(v, big), 0, big) == v,
{
    assert((((v >> 24) as u8) as u32) << 24 | ((((v >> 16) & 0xff) as u8) as u32) << 16 | ((((v >> 8) & 0xff) as u8) as u32)
        << 8 | (((v & 0xff) as u8) as u32) == v) by (bit_vector);
}

pub proof fn lemma_u64_round_trip(v: u64, big: bool)
    ensures
        u64_bytes(v, big).len() == 8,
        u64_at(u64_bytes(v, big), 0, big) == v,
{
    let hi = (v >> 32) as u32;
    let lo = (v & 0xffff_ffff) as u32;
    lemma_u32_round_trip(hi, big);
    lemma_u32_round_trip(lo, big);
    let b = u64_bytes(v, big);
    if big {
        assert(u32_at(b, 0, true) == u32_at(u32_bytes(hi, true), 0, true));
        assert(u32_at(b, 4, true) == u32_at(u32_bytes(lo, true), 0, true));
    } else {
        assert(u32_at(b, 0, false) == u32_at(u32_bytes(lo, false), 0, false));
        assert(u32_at(b, 4, false) == u32_at(u32_bytes(hi, false), 0, false));
    }
    assert((((v >> 32) as u32) as u64) << 32 | (((v & 0xffff_ffff) as u32) as u64) == v) by (bit_vector);
}

/// Appends a 16-bit integer.
pub fn push_u16(out: &mut Vec<u8>, v: u16, big: bool)
    ensures
        final(out)@ == old(out)@ + u16_bytes(v, big),
{
    if big {
        out.push((v >> 8) as u8);
        out.push((v & 0xff) as u8);
    } else {
        out.push((v & 0xff) as u8);
        out.push((v >> 8) as u8);
    }
    assert(out@ =~= old(out)@ + u16_bytes(v, big));
}

/// Appends a 32-bit integer.
pub fn push_u32(out: &mut Vec<u8>, v: u32, big: bool)
    ensures
        final(out)@ == old(out)@ + u32_bytes(v, big),
{
    if big {
        out.push((v >> 24) as u8);
        out.push(((v >> 16) & 0xff) as u8);
        out.push(((v >> 8) & 0xff) as u8);
        out.push((v & 0xff) as u8);
    } else {
        out.push((v & 0xff) as u8);
        out.push(((v >> 8) & 0xff) as u8);
        out.push(((v >> 16) & 0xff) as u8);
        out.push((v >> 24) as u8);
    }
    assert(out@ =~= old(out)@ + u32_bytes(v, big));
}

/// Appends a 64-bit integer.
pub fn push_u64(out: &mut Vec<u8>, v: u64, big: bool)
    ensures
        final(out)@ == old(out)@ + u64_bytes(v, big),
{
    let ghost before = out@;
    if big {
        push_u32(out, (v >> 32) as u32, true);
        push_u32(out, (v & 0xffff_ffff) as u32, true);
    } else {
        push_u32(out, (v & 0xffff_ffff) as u32, false);
        push_u32(out, (v >> 32) as u32, false);
    }
    assert(out@ =~= before + u64_bytes(v, big));
}

/// Overwrites the 32-bit integer at `at`.
pub fn set_u32(buf: &mut Vec<u8>, at: usize, v: u32, big: bool)
    requires
        at + 4 <= old(buf).len(),
    ensures
        final(buf).len() == old(buf).len(),
        u32_at(final(buf)@, at as int, big) == v,
        forall|j: int| 0 <= j < final(buf).len() && !(at <= j < at + 4) ==> final(buf)[j] == old(buf)[j],
{
    proof {
        lemma_u32_round_trip(v, big);
    }
    let ghost want = u32_bytes(v, big);
    if big {
        buf.set(at, (v >> 24) as u8);
        buf.set(at + 1, ((v >> 16) & 0xff) as u8);
        buf.set(at + 2, ((v >> 8) & 0xff) as u8);
        buf.set(at + 3, (v & 0xff) as u8);
    } else {
        buf.set(at, (v & 0xff) as u8);
        buf.set(at + 1, ((v >> 8) & 0xff) as u8);
        buf.set(at + 2, ((v >> 16) & 0xff) as u8);
        buf.set(at + 3, (v >> 24) as u8);
    }
    assert(buf[at as int] == want[0] && buf[at + 1] == want[1] && buf[at + 2] == want[2] && buf[at + 3] == want[3]);
    assert(u32_at(buf@, at as int, big) == u32_at(want, 0, big));
}

/// Appends zero bytes until the length is a multiple of `a`.
pub fn pad_to(out: &mut Vec<u8>, a: usize)
    requires
        is_align(a),
    ensures
        final(out).len() % a == 0,
        old(out).len() <= final(out).len() < old(out).len() + a,
        final(out)@.subrange(0, old(out).len() as int) == old(out)@,
        forall|j: int| old(out).len() <= j < final(out).len() ==> final(out)[j] == 0,
{
    let rem = out.len() % a;
    let n = if rem == 0 {
        0
    } else {
        a - rem
    };
    let ghost o = out.len();
    assert((o + n) % (a as int) == 0) by {
        if a == 2 {
            assert((o + (2 - o % 2)) % 2 == 0);
        } else if a == 4 {
            assert((o + (4 - o % 4)) % 4 == 0);
        } else if a == 8 {
            assert((o + (8 - o % 8)) % 8 == 0);
        }
    }
    let mut k: usize = 0;
    while k < n
        invariant
            k <= n < a,
            out.len() == o + k,
            o == old(out).len(),
            out@.subrange(0, o as int) == old(out)@,
            forall|j: int| o <= j < out.len() ==> out[j] == 0,
        decreases n - k,
    {
        let ghost before = out@;
        out.push(0);
        assert(out@.subrange(0, o as int) =~= before.subrange(0, o as int));
        k += 1;
    }
}

/// What a string on the wire has to be.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    /// `validate_string()`: UTF-8.
    Utf8,
    /// `object_path_is_valid()`.
    ObjectPath,
    /// `interface_name_is_valid()`, for error names too.
    Interface,
    /// `member_name_is_valid()`.
    Member,
    /// `service_name_is_valid()`.
    Service,
}

pub open spec fn kind_spec(kind: Kind, s: Seq<u8>) -> bool {
    match kind {
        Kind::Utf8 => utf8_valid_spec(s, 0),
        Kind::ObjectPath => object_path_spec(s),
        Kind::Interface => interface_name_spec(s),
        Kind::Member => member_name_spec(s),
        Kind::Service => service_name_spec(s),
    }
}

/// `data[start..start + len]` is a C string inside the block: no NUL in
/// it and a NUL after it, below `limit`.
pub open spec fn c_string_at(data: Seq<u8>, limit: int, start: int, len: int) -> bool {
    &&& 0 <= start
    &&& 0 <= len
    &&& start + len < limit <= data.len()
    &&& data[start + len] == 0
    &&& forall|j: int| start <= j < start + len ==> data[j] != 0
}

/// `validate_nul()`.
// port: src/libsystemd/sd-bus/bus-message.c validate_nul
fn validate_nul(data: &[u8], start: usize, len: usize) -> (r: bool)
    requires
        start + len < data.len(),
    ensures
        r == (data[start + len] == 0 && forall|j: int| start <= j < start + len ==> data[j] != 0),
{
    let mut j = start;
    while j < start + len
        invariant
            start <= j <= start + len < data.len(),
            forall|k: int| start <= k < j ==> data[k] != 0,
        decreases start + len - j,
    {
        if data[j] == 0 {
            return false;
        }
        j += 1;
    }
    data[start + len] == 0
}

/// A string or object path as `sd_bus_message_read_basic()` and
/// `message_peek_field_string()` read it: a 32-bit length on a 4-byte
/// boundary, the bytes and a NUL, checked for its kind. Gives where the
/// bytes start, how many there are, and the offset after the NUL; `None`
/// is `-EBADMSG`.
// port: src/libsystemd/sd-bus/bus-message.c message_peek_field_string
// port: src/libsystemd/sd-bus/bus-message.c validate_string
// port: src/libsystemd/sd-bus/bus-message.c validate_object_path
pub fn string_at(data: &[u8], limit: usize, rindex: usize, big: bool, kind: Kind) -> (r: Option<(usize, usize, usize)>)
    requires
        limit <= data.len(),
    ensures
        r matches Some((start, len, next)) ==> {
            &&& rindex + 4 <= start
            &&& start % 4 == 0
            &&& next == start + len + 1
            &&& next <= limit
            &&& len < u32::MAX
            &&& len == u32_at(data@, start - 4, big)
            &&& forall|k: int| rindex <= k < start - 4 ==> data[k] == 0
            &&& c_string_at(data@, limit as int, start as int, len as int)
            &&& kind_spec(kind, data@.subrange(start as int, start + len))
        },
{
    let (at, start) = match peek(data, limit, rindex, 4, 4) {
        Some(v) => v,
        None => return None,
    };
    let l = get_u32(data, at, big);
    if l == u32::MAX {
        return None;
    }
    let len = l as usize;
    let (_, next) = match peek(data, limit, start, 1, len + 1) {
        Some(v) => v,
        None => return None,
    };
    if !validate_nul(data, start, len) {
        return None;
    }
    let s = slice_subrange(data, start, start + len);
    let ok = match kind {
        Kind::Utf8 => utf8_valid(s),
        Kind::ObjectPath => object_path_is_valid(s),
        Kind::Interface => interface_name_is_valid(s),
        Kind::Member => member_name_is_valid(s),
        Kind::Service => service_name_is_valid(s),
    };
    if !ok {
        return None;
    }
    Some((start, len, next))
}

/// A signature as `sd_bus_message_read_basic()`,
/// `message_peek_field_signature()` and the variants read it: a length
/// byte, the bytes and a NUL, a valid signature in which a dict entry may
/// stand at the top. Gives where the bytes start, how many there are,
/// and the offset after the NUL; `None` is `-EBADMSG`.
// port: src/libsystemd/sd-bus/bus-message.c message_peek_field_signature
// port: src/libsystemd/sd-bus/bus-message.c validate_signature
pub fn signature_at(data: &[u8], limit: usize, rindex: usize) -> (r: Option<(usize, usize, usize)>)
    requires
        limit <= data.len(),
    ensures
        r matches Some((start, len, next)) ==> {
            &&& start == rindex + 1
            &&& next == start + len + 1
            &&& next <= limit
            &&& len < 255
            &&& len == data[rindex as int]
            &&& c_string_at(data@, limit as int, start as int, len as int)
            &&& valid_spec(data@.subrange(start as int, start + len), true)
        },
{
    let (at, start) = match peek(data, limit, rindex, 1, 1) {
        Some(v) => v,
        None => return None,
    };
    let l = data[at];
    if l == u8::MAX {
        return None;
    }
    let len = l as usize;
    let (_, next) = match peek(data, limit, start, 1, len + 1) {
        Some(v) => v,
        None => return None,
    };
    if !validate_nul(data, start, len) {
        return None;
    }
    if !is_valid(slice_subrange(data, start, start + len), true) {
        return None;
    }
    Some((start, len, next))
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn peeking() {
        let data = [1u8, 0, 0, 0, 5, 0, 0, 0, 9];
        assert_eq!(peek(&data, 9, 1, 4, 4), Some((4, 8)));
        assert_eq!(peek(&data, 7, 1, 4, 4), None);
        assert_eq!(peek(&data, 9, 0, 4, 4), Some((0, 4)));
        assert_eq!(peek(&data, 9, 5, 8, 1), Some((8, 9)));
        assert_eq!(peek(&data, 8, 5, 8, 1), None);
        assert_eq!(peek(&data, 9, 5, 8, 0), Some((8, 8)));
        assert_eq!(peek(&data, 9, 4, 8, 0), None); // data[4] is padding and not zero
        assert_eq!(peek(&data, 9, usize::MAX, 8, 0), None);
        assert_eq!(peek(&data, 9, 8, 1, usize::MAX), None);
    }

    #[test]
    fn integers() {
        for big in [false, true] {
            let mut v = Vec::new();
            push_u16(&mut v, 0x1234, big);
            push_u32(&mut v, 0x5678_9abc, big);
            push_u64(&mut v, 0x0102_0304_0506_0708, big);
            assert_eq!(get_u16(&v, 0, big), 0x1234);
            assert_eq!(get_u32(&v, 2, big), 0x5678_9abc);
            assert_eq!(get_u64(&v, 6, big), 0x0102_0304_0506_0708);
            set_u32(&mut v, 2, 0xdead_beef, big);
            assert_eq!(get_u32(&v, 2, big), 0xdead_beef);
            assert_eq!(get_u16(&v, 0, big), 0x1234);
        }
        let mut v = Vec::new();
        push_u32(&mut v, 1, false);
        assert_eq!(v, [1, 0, 0, 0]);
        assert_eq!(get_u32(&v, 0, true), 0x0100_0000);
        v.push(7);
        pad_to(&mut v, 8);
        assert_eq!(v, [1, 0, 0, 0, 7, 0, 0, 0]);
        pad_to(&mut v, 8);
        assert_eq!(v.len(), 8);
    }

    #[test]
    fn strings() {
        // length 3, "abc", NUL
        let data = [0u8, 0, 0, 0, 3, 0, 0, 0, b'a', b'b', b'c', 0, 0xff];
        assert_eq!(string_at(&data, 13, 1, false, Kind::Utf8), Some((8, 3, 12)));
        assert_eq!(string_at(&data, 11, 1, false, Kind::Utf8), None);
        assert_eq!(string_at(&data, 13, 1, true, Kind::Utf8), None);
        assert_eq!(string_at(&data, 13, 1, false, Kind::ObjectPath), None);
        let sig = [2u8, b'a', b'i', 0];
        assert_eq!(signature_at(&sig, 4, 0), Some((1, 2, 4)));
        assert_eq!(signature_at(&sig, 3, 0), None);
        assert_eq!(signature_at(&[1u8, b'a', 0], 3, 0), None);
        assert_eq!(signature_at(&[1u8, b'i', 1], 3, 0), None);
        assert_eq!(signature_at(&[2u8, b'i', 0, 0], 4, 0), None);
    }
}
