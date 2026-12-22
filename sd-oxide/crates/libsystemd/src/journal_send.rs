// SPDX-License-Identifier: LGPL-2.1-or-later
//! The wire format of sd-journal's sending functions, as a pure function
//! of the fields given: `sd_journal_sendv()` of
//! `src/libsystemd/sd-journal/journal-send.c` turns the array of
//! `struct iovec` it is given into the bytes of one datagram to
//! `/run/systemd/journal/socket`. Reading the program name, opening the
//! socket, the memfd fallback and sending are in [`crate::sd_journal_send`],
//! outside Verus.
//!
//! A field is `KEY=value`. A field without a newline in it goes on the
//! wire as it is, then a newline. A field that has a newline is written
//! framed: the key, a newline, the length of the value as a 64-bit
//! little-endian number, the value, a newline. If the program did not
//! give a `SYSLOG_IDENTIFIER` field and its name is safe, one is added at
//! the end.
//!
//! Verus proves that the framing never panics and that its loops end.
//! What bytes it produces is compared with v263 by `journal_send_differential`.
//!
//! To check: `tools/verus.sh`.
// Verus proves the indexing in bounds.
#![forbid(unsafe_code)]
#![allow(
    clippy::indexing_slicing,
    clippy::needless_return,
    clippy::len_zero,
    clippy::byte_char_slices,
    clippy::assign_op_pattern,
    clippy::unwrap_used,
    clippy::question_mark,
    clippy::single_match
)]

use sd_verified::ascii::starts_with;
use sd_verified::bytes::{append, find_first, push_range};
use vstd::prelude::*;

verus! {

pub const EINVAL: i32 = 22;

/// Appends the eight bytes of `v` as a little-endian number, `htole64()`.
fn push_u64_le(out: &mut Vec<u8>, v: u64) {
    let mut rem = v;
    let mut k: usize = 0;
    while k < 8
        invariant
            k <= 8,
        decreases 8 - k,
    {
        out.push((rem % 256) as u8);
        rem = rem / 256; // clippy::assign_op_pattern: /= is fine but kept explicit for Verus
        k += 1;
    }
}

/// Appends the wire bytes of one field to `out` and says whether it was a
/// `SYSLOG_IDENTIFIER` field. `EINVAL` for a field that is empty or a
/// single byte, has no `=`, has one only at its start, or has a newline
/// before its `=`.
// port: src/libsystemd/sd-journal/journal-send.c sd_journal_sendv tested=journal_send_differential
fn frame_one(out: &mut Vec<u8>, iov: &[u8]) -> (r: Result<bool, i32>) {
    if iov.len() <= 1 {
        return Err(EINVAL);
    }
    let c = match find_first(iov, iov.len(), b'=') {
        Some(c) => c,
        None => return Err(EINVAL),
    };
    if c == 0 {
        return Err(EINVAL);
    }
    let syslog_identifier = [
        b'S', b'Y', b'S', b'L', b'O', b'G', b'_', b'I', b'D', b'E', b'N', b'T', b'I', b'F', b'I', b'E', b'R',
    ];
    let is_syslog_id = c == 17 && starts_with(iov, 0, &syslog_identifier);
    match find_first(iov, iov.len(), b'\n') {
        Some(nl) => {
            if nl < c {
                return Err(EINVAL);
            }
            // Already includes a newline: the name, a newline, the length
            // of the value as 64-bit LE, the value, a final newline.
            push_range(out, iov, 0, c);
            out.push(b'\n');
            push_u64_le(out, (iov.len() - c - 1) as u64);
            push_range(out, iov, c + 1, iov.len());
        },
        None => {
            // Nothing special: the field and a newline.
            append(out, iov);
        },
    }
    out.push(b'\n');
    Ok(is_syslog_id)
}

/// `sd_journal_sendv()`'s wire bytes for `iovs`. `prog` is the program's
/// name when it is safe (the caller's `string_is_safe()`), added as
/// `SYSLOG_IDENTIFIER` when no field already carried one. `EINVAL` if any
/// field is malformed.
// port: src/libsystemd/sd-journal/journal-send.c sd_journal_sendv tested=journal_send_differential
pub fn frame(iovs: &[&[u8]], prog: Option<&[u8]>) -> (r: Result<Vec<u8>, i32>) {
    let mut out: Vec<u8> = Vec::new();
    let mut have_syslog_identifier = false;
    let mut i: usize = 0;
    while i < iovs.len()
        invariant
            i <= iovs.len(),
        decreases iovs.len() - i,
    {
        match frame_one(&mut out, iovs[i]) {
            Ok(id) => {
                if id {
                    have_syslog_identifier = true;
                }
            },
            Err(e) => return Err(e),
        }
        i += 1;
    }
    if !have_syslog_identifier {
        match prog {
            Some(name) => {
                let head = [
                    b'S', b'Y', b'S', b'L', b'O', b'G', b'_', b'I', b'D', b'E', b'N', b'T', b'I', b'F', b'I', b'E', b'R',
                    b'=',
                ];
                append(&mut out, &head);
                append(&mut out, name);
                out.push(b'\n');
            },
            None => {},
        }
    }
    Ok(out)
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn plain_field_gets_a_newline() {
        assert_eq!(frame(&[b"MESSAGE=hi"], None).unwrap(), b"MESSAGE=hi\n");
    }

    #[test]
    fn a_newline_is_framed() {
        // value "a\nb" (length 3): key, \n, length LE, value, \n
        let mut want = b"MESSAGE\n".to_vec();
        want.extend_from_slice(&[3, 0, 0, 0, 0, 0, 0, 0]);
        want.extend_from_slice(b"a\nb\n");
        assert_eq!(frame(&[b"MESSAGE=a\nb"], None).unwrap(), want);
    }

    #[test]
    fn syslog_identifier_added_when_absent() {
        assert_eq!(frame(&[b"MESSAGE=hi"], Some(b"prog")).unwrap(), b"MESSAGE=hi\nSYSLOG_IDENTIFIER=prog\n");
        // present: not added
        let out = frame(&[b"SYSLOG_IDENTIFIER=x"], Some(b"prog")).unwrap();
        assert_eq!(out, b"SYSLOG_IDENTIFIER=x\n");
    }

    #[test]
    fn malformed_fields() {
        assert_eq!(frame(&[b"x"], None), Err(EINVAL));
        assert_eq!(frame(&[b"noeq"], None), Err(EINVAL));
        assert_eq!(frame(&[b"=v"], None), Err(EINVAL));
        assert_eq!(frame(&[b"a\nb=c"], None), Err(EINVAL));
    }
}
