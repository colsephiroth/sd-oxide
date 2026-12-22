// SPDX-License-Identifier: LGPL-2.1-or-later
//! The message `sd_journal_sendv()` of
//! `src/libsystemd/sd-journal/journal-send.c` sends for the fields it is
//! given, as a pure function: the list of pieces, each a slice of the
//! caller's memory or of a few constants, that `sendmsg()` joins into one
//! datagram. Nothing is copied and nothing is allocated, as upstream,
//! which promises that `sd_journal_sendv()` may be called from a signal
//! handler. The socket, the program's name and the way around a message
//! too large for a datagram are in [`crate::sd_journal_send`], outside
//! Verus.
//!
//! A field is `NAME=value`. One without a newline is sent as it is, then
//! a newline. One with a newline in the value is sent as the name, a
//! newline, the size of the value as a 64-bit little-endian number, the
//! value, a newline. If no field is a `SYSLOG_IDENTIFIER`, the program's
//! name is added as one at the end.
//!
//! Verus proves that nothing here panics, that every loop ends, and:
//!
//! - [`check_field`] accepts a field exactly when it is a name, `=` and a
//!   value, and the name is not empty and has neither `=` nor a newline
//!   (`lemma_field_ok`);
//! - [`build`] gives pieces whose bytes, joined, are `message_spec()`, and
//!   says no only when they are more than the list holds;
//! - whoever reads that message by the rules of the Journal Native
//!   Protocol (`decode()`, written from the document and not from the
//!   code) finds exactly the fields given, in order, and the program's
//!   name if it was added (`lemma_decode_message`). So no value, whatever
//!   its bytes, can add a field, hide one or change another.
//!
//! What v263 sends for the same call is compared byte by byte by
//! `journal_send_differential`.
//!
//! To check: `tools/verus.sh`.
// Verus proves the indexing in bounds.
#![forbid(unsafe_code)]
#![allow(clippy::indexing_slicing, clippy::len_zero, clippy::byte_char_slices, clippy::question_mark)]

use crate::sys::Iovs;
#[cfg(verus_keep_ghost)]
use sd_verified::ascii::has_prefix;
use sd_verified::ascii::starts_with;
#[cfg(verus_keep_ghost)]
use sd_verified::byte_order::contents;
#[cfg(verus_keep_ghost)]
use sd_verified::bytes::{index, lemma_index, opt_int};
use sd_verified::bytes::find_first;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

pub const EINVAL: i32 = 22;

/// `SYSLOG_IDENTIFIER=`
pub const IDENTIFIER: [u8; 18] = [
    b'S', b'Y', b'S', b'L', b'O', b'G', b'_', b'I', b'D', b'E', b'N', b'T', b'I', b'F', b'I', b'E', b'R', b'=',
];

pub const NEWLINE: [u8; 1] = [b'\n'];

/// The first `k` bytes of `v` as a little-endian number.
pub open spec fn le(v: nat, k: nat) -> Seq<u8>
    decreases k,
{
    if k == 0 {
        seq![]
    } else {
        seq![(v % 256) as u8].add(le(v / 256, (k - 1) as nat))
    }
}

/// The number that `s` is in little-endian order.
pub open spec fn le_value(s: Seq<u8>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        s[0] as nat + 256 * le_value(s.drop_first())
    }
}

/// 256 to the power of `k`.
pub open spec fn pow256(k: nat) -> nat
    decreases k,
{
    if k == 0 {
        1
    } else {
        256 * pow256((k - 1) as nat)
    }
}

/// Reading back what `le()` wrote gives the number, if it fits.
pub proof fn lemma_le(v: nat, k: nat)
    requires
        v < pow256(k),
    ensures
        le(v, k).len() == k,
        le_value(le(v, k)) == v,
    decreases k,
{
    if k > 0 {
        assert(v / 256 < pow256((k - 1) as nat));
        lemma_le(v / 256, (k - 1) as nat);
        assert(le(v, k).drop_first() =~= le(v / 256, (k - 1) as nat));
    }
}

/// `htole64(v)`, as bytes.
fn le64(v: u64) -> (r: [u8; 8])
    ensures
        r@ == le(v as nat, 8),
{
    let v1 = v / 256;
    let v2 = v1 / 256;
    let v3 = v2 / 256;
    let v4 = v3 / 256;
    let v5 = v4 / 256;
    let v6 = v5 / 256;
    let v7 = v6 / 256;
    let r = [
        (v % 256) as u8,
        (v1 % 256) as u8,
        (v2 % 256) as u8,
        (v3 % 256) as u8,
        (v4 % 256) as u8,
        (v5 % 256) as u8,
        (v6 % 256) as u8,
        (v7 % 256) as u8,
    ];
    proof {
        reveal_with_fuel(le, 9);
        assert(r@ =~= le(v as nat, 8));
    }
    r
}

/// Where the name of `f` ends: its first `=`, or -1.
pub open spec fn eq_at(f: Seq<u8>) -> int {
    index(f, b'=')
}

/// The first newline of `f`, or -1.
pub open spec fn nl_at(f: Seq<u8>) -> int {
    index(f, b'\n')
}

/// `sd_journal_sendv()` takes the field.
pub open spec fn field_ok(f: Seq<u8>) -> bool {
    &&& f.len() > 1
    &&& eq_at(f) > 0
    &&& nl_at(f) < 0 || nl_at(f) > eq_at(f)
}

/// `f` is the name `name`, a `=` and the value `value`.
pub open spec fn is_field(f: Seq<u8>, name: Seq<u8>, value: Seq<u8>) -> bool {
    &&& f == name.add(seq![b'=']).add(value)
    &&& name.len() > 0
    &&& !name.contains(b'=')
    &&& !name.contains(b'\n')
}

/// The name and the value of a field.
pub open spec fn pair(f: Seq<u8>) -> (Seq<u8>, Seq<u8>) {
    (f.subrange(0, eq_at(f)), f.subrange(eq_at(f) + 1, f.len() as int))
}

/// The bytes one field is sent as.
pub open spec fn field_spec(f: Seq<u8>) -> Seq<u8> {
    if nl_at(f) < 0 {
        f.add(NEWLINE@)
    } else {
        pair(f).0.add(NEWLINE@).add(le(pair(f).1.len(), 8)).add(pair(f).1).add(NEWLINE@)
    }
}

/// The bytes all fields are sent as.
pub open spec fn fields_spec(fs: Seq<Seq<u8>>) -> Seq<u8>
    decreases fs.len(),
{
    if fs.len() == 0 {
        seq![]
    } else {
        field_spec(fs[0]).add(fields_spec(fs.drop_first()))
    }
}

/// The field is a `SYSLOG_IDENTIFIER`.
pub open spec fn is_identifier(f: Seq<u8>) -> bool {
    has_prefix(f, 0, IDENTIFIER@)
}

pub open spec fn any_identifier(fs: Seq<Seq<u8>>) -> bool {
    exists|i: int| 0 <= i < fs.len() && is_identifier(#[trigger] fs[i])
}

/// The fields that are sent for the fields given: with the program's name
/// at the end, if that is known and no field takes its place.
pub open spec fn all_fields(fs: Seq<Seq<u8>>, prog: Option<Seq<u8>>) -> Seq<Seq<u8>> {
    match prog {
        Some(name) if !any_identifier(fs) => fs.push(IDENTIFIER@.add(name)),
        _ => fs,
    }
}

/// The message for the fields given.
pub open spec fn message_spec(fs: Seq<Seq<u8>>, prog: Option<Seq<u8>>) -> Seq<u8> {
    fields_spec(all_fields(fs, prog))
}

/// The pieces upstream makes of one field.
pub open spec fn piece_count(f: Seq<u8>) -> int {
    if nl_at(f) < 0 {
        2
    } else {
        5
    }
}

pub open spec fn pieces_count(fs: Seq<Seq<u8>>) -> int
    decreases fs.len(),
{
    if fs.len() == 0 {
        0
    } else {
        pieces_count(fs.drop_last()) + piece_count(fs.last())
    }
}

/// The pieces joined.
pub open spec fn joined(p: Seq<Seq<u8>>) -> Seq<u8>
    decreases p.len(),
{
    if p.len() == 0 {
        seq![]
    } else {
        joined(p.drop_last()).add(p.last())
    }
}

/// A message read by the rules of `docs/JOURNAL_NATIVE_PROTOCOL.md`, "Data
/// Format": up to the next newline there is `NAME=value`, or a name alone;
/// after a name alone come the size of the value as an unaligned
/// little-endian 64-bit number, the value and a newline. `None` if the
/// bytes are no such message.
pub open spec fn decode(w: Seq<u8>) -> Option<Seq<(Seq<u8>, Seq<u8>)>>
    decreases w.len(),
{
    if w.len() == 0 {
        Some(seq![])
    } else {
        let nl = index(w, b'\n');
        let line = w.subrange(0, nl);
        let eq = index(line, b'=');
        let size = le_value(w.subrange(nl + 1, nl + 9)) as int;
        if nl < 0 || nl >= w.len() {
            None
        } else if eq >= 0 {
            decoded(line.subrange(0, eq), line.subrange(eq + 1, nl), decode(w.subrange(nl + 1, w.len() as int)))
        } else if w.len() < nl + 9 || w.len() < nl + 9 + size + 1 || w[nl + 9 + size] != b'\n' {
            None
        } else {
            decoded(line, w.subrange(nl + 9, nl + 9 + size), decode(w.subrange(nl + 9 + size + 1, w.len() as int)))
        }
    }
}

/// One field and what was read after it.
pub open spec fn decoded(name: Seq<u8>, value: Seq<u8>, rest: Option<Seq<(Seq<u8>, Seq<u8>)>>) -> Option<
    Seq<(Seq<u8>, Seq<u8>)>,
> {
    match rest {
        Some(r) => Some(seq![(name, value)].add(r)),
        None => None,
    }
}

proof fn lemma_index_is(s: Seq<u8>, c: u8, i: int)
    requires
        0 <= i < s.len(),
        s[i] == c,
        forall|j: int| 0 <= j < i ==> s[j] != c,
    ensures
        index(s, c) == i,
{
    lemma_index(s, c);
}

/// What `field_ok()` says, without the order in which the C looks for
/// things: a name, `=`, a value.
pub proof fn lemma_field_ok(f: Seq<u8>)
    ensures
        field_ok(f) <==> exists|name: Seq<u8>, value: Seq<u8>| is_field(f, name, value),
        field_ok(f) ==> is_field(f, pair(f).0, pair(f).1),
{
    lemma_index(f, b'=');
    lemma_index(f, b'\n');
    if field_ok(f) {
        let (name, value) = pair(f);
        assert(f =~= name.add(seq![b'=']).add(value));
        assert(is_field(f, name, value));
    }
    if exists|name: Seq<u8>, value: Seq<u8>| is_field(f, name, value) {
        let (name, value) = choose|name: Seq<u8>, value: Seq<u8>| is_field(f, name, value);
        assert(f[name.len() as int] == b'=');
        assert forall|j: int| 0 <= j < name.len() implies f[j] != b'=' && f[j] != b'\n' by {
            assert(f[j] == name[j]);
            assert(name.contains(name[j]));
        }
        lemma_index_is(f, b'=', name.len() as int);
    }
}

/// One field at the start of a message is read as it was given.
proof fn lemma_decode_field(f: Seq<u8>, rest: Seq<u8>)
    requires
        field_ok(f),
        f.len() <= u64::MAX,
    ensures
        decode(field_spec(f).add(rest)) == decoded(pair(f).0, pair(f).1, decode(rest)),
{
    let w = field_spec(f).add(rest);
    let c = eq_at(f);
    let (name, value) = pair(f);
    lemma_index(f, b'=');
    lemma_index(f, b'\n');
    if nl_at(f) < 0 {
        let n = f.len() as int;
        assert(w.subrange(0, n) =~= f);
        assert(w[n] == b'\n');
        assert forall|j: int| 0 <= j < n implies w[j] != b'\n' by {
            assert(w[j] == f[j]);
        }
        lemma_index_is(w, b'\n', n);
        assert(w.subrange(n + 1, w.len() as int) =~= rest);
    } else {
        let size = le(value.len(), 8);
        assert(pow256(8) == 0x1_0000_0000_0000_0000) by {
            reveal_with_fuel(pow256, 9);
        }
        lemma_le(value.len(), 8);
        assert(w.subrange(0, c) =~= name);
        assert(w[c] == b'\n');
        assert forall|j: int| 0 <= j < c implies w[j] != b'\n' by {
            assert(w[j] == f[j]);
        }
        lemma_index_is(w, b'\n', c);
        lemma_index(name, b'=');
        assert(index(name, b'=') < 0) by {
            if index(name, b'=') >= 0 {
                assert(f[index(name, b'=')] == b'=');
            }
        }
        assert(w.subrange(c + 1, c + 9) =~= size);
        assert(w.subrange(c + 9, c + 9 + value.len()) =~= value);
        assert(w[c + 9 + value.len()] == b'\n');
        assert(w.subrange(c + 9 + value.len() + 1, w.len() as int) =~= rest);
    }
}

/// Fields sent one after the other are read as they were given.
proof fn lemma_decode_fields(fs: Seq<Seq<u8>>)
    requires
        forall|i: int| 0 <= i < fs.len() ==> field_ok(#[trigger] fs[i]) && fs[i].len() <= u64::MAX,
    ensures
        decode(fields_spec(fs)) == Some(fs.map_values(|f: Seq<u8>| pair(f))),
    decreases fs.len(),
{
    let pairs = fs.map_values(|f: Seq<u8>| pair(f));
    if fs.len() == 0 {
        assert(pairs =~= seq![]);
    } else {
        let rest = fs.drop_first();
        assert forall|i: int| 0 <= i < rest.len() implies field_ok(#[trigger] rest[i]) && rest[i].len() <= u64::MAX by {
            assert(rest[i] == fs[i + 1]);
        }
        lemma_decode_fields(rest);
        lemma_decode_field(fs[0], fields_spec(rest));
        assert(pairs =~= seq![pair(fs[0])].add(rest.map_values(|f: Seq<u8>| pair(f))));
    }
}

/// The message holds the fields given, in order, then the program's name
/// if no field is a `SYSLOG_IDENTIFIER`, and nothing else.
pub proof fn lemma_decode_message(fs: Seq<Seq<u8>>, prog: Option<Seq<u8>>)
    requires
        forall|i: int| 0 <= i < fs.len() ==> field_ok(#[trigger] fs[i]) && fs[i].len() <= u64::MAX,
        prog matches Some(name) ==> !name.contains(b'\n') && name.len() <= u32::MAX,
    ensures
        decode(message_spec(fs, prog)) == Some(
            match prog {
                Some(name) if !any_identifier(fs) => fs.map_values(|f: Seq<u8>| pair(f)).push(
                    (IDENTIFIER@.subrange(0, 17), name),
                ),
                _ => fs.map_values(|f: Seq<u8>| pair(f)),
            },
        ),
{
    let all = all_fields(fs, prog);
    match prog {
        Some(name) if !any_identifier(fs) => {
            let f = IDENTIFIER@.add(name);
            assert forall|j: int| 0 <= j < f.len() implies f[j] != b'\n' by {
                if j >= 18 {
                    assert(name.contains(name[j - 18]));
                }
            }
            lemma_index(f, b'\n');
            lemma_index_is(f, b'=', 17);
            assert(pair(f).0 =~= IDENTIFIER@.subrange(0, 17));
            assert(pair(f).1 =~= name);
            assert forall|i: int| 0 <= i < all.len() implies field_ok(#[trigger] all[i]) && all[i].len() <= u64::MAX by {
                if i < fs.len() {
                    assert(all[i] == fs[i]);
                }
            }
            lemma_decode_fields(all);
            assert(all.map_values(|f: Seq<u8>| pair(f)) =~= fs.map_values(|f: Seq<u8>| pair(f)).push(pair(f)));
        },
        _ => {
            lemma_decode_fields(all);
        },
    }
}

proof fn lemma_fields_push(fs: Seq<Seq<u8>>, f: Seq<u8>)
    ensures
        fields_spec(fs.push(f)) == fields_spec(fs).add(field_spec(f)),
    decreases fs.len(),
{
    let l = fs.push(f);
    if fs.len() == 0 {
        assert(l.drop_first() =~= seq![]);
        assert(fields_spec(l.drop_first()) =~= seq![]);
        assert(fields_spec(l) =~= field_spec(f));
        assert(fields_spec(fs).add(field_spec(f)) =~= field_spec(f));
    } else {
        lemma_fields_push(fs.drop_first(), f);
        assert(l.drop_first() =~= fs.drop_first().push(f));
        assert(fields_spec(l) =~= fields_spec(fs).add(field_spec(f)));
    }
}

proof fn lemma_joined_push(p: Seq<Seq<u8>>, x: Seq<u8>)
    ensures
        joined(p.push(x)) == joined(p).add(x),
{
    assert(p.push(x).drop_last() =~= p);
}

/// Fewer fields never make more pieces.
proof fn lemma_count_prefix(fs: Seq<Seq<u8>>, i: int)
    requires
        0 <= i <= fs.len(),
    ensures
        0 <= pieces_count(fs.subrange(0, i)) <= pieces_count(fs),
        pieces_count(fs) <= 5 * fs.len(),
    decreases fs.len(),
{
    if i == fs.len() {
        assert(fs.subrange(0, i) =~= fs);
        if i > 0 {
            lemma_count_prefix(fs.drop_last(), i - 1);
        }
    } else {
        lemma_count_prefix(fs.drop_last(), i);
        assert(fs.drop_last().subrange(0, i) =~= fs.subrange(0, i));
    }
}

/// What [`build`] needs to know of a field, found once by [`check_field`]:
/// where its name ends, whether there is a newline in its value, and then
/// the bytes of the value's size, which are a piece of the message.
#[derive(Clone, Copy)]
pub struct Shape {
    pub eq: usize,
    pub framed: bool,
    pub size: [u8; 8],
}

pub open spec fn shape_of(s: Shape, f: Seq<u8>) -> bool {
    &&& field_ok(f)
    &&& s.eq == eq_at(f)
    &&& s.framed == (nl_at(f) >= 0)
    &&& s.framed ==> s.size@ == le(pair(f).1.len(), 8)
}

/// `None` for a field upstream answers with `-EINVAL`.
// port: src/libsystemd/sd-journal/journal-send.c sd_journal_sendv tested=journal_send_differential
pub fn check_field(f: &[u8]) -> (r: Option<Shape>)
    ensures
        r.is_some() == field_ok(f@),
        r matches Some(s) ==> shape_of(s, f@),
{
    proof {
        assert(f@.subrange(0, f@.len() as int) =~= f@);
        lemma_index(f@, b'=');
        lemma_index(f@, b'\n');
    }
    if f.len() <= 1 {
        return None;
    }
    let eq = match find_first(f, f.len(), b'=') {
        Some(eq) if eq > 0 => eq,
        _ => return None,
    };
    match find_first(f, f.len(), b'\n') {
        None => Some(Shape { eq, framed: false, size: [0; 8] }),
        Some(nl) => {
            if nl < eq {
                return None;
            }
            Some(Shape { eq, framed: true, size: le64((f.len() - eq - 1) as u64) })
        },
    }
}

/// The fields of a message, looked at.
pub struct Measured {
    /// How many pieces upstream makes of them, without the program's name.
    pub pieces: usize,
    /// One of them is a `SYSLOG_IDENTIFIER`.
    pub identified: bool,
}

/// Looks at every field and notes its shape. `EINVAL` if one is refused:
/// then nothing is sent.
// port: src/libsystemd/sd-journal/journal-send.c sd_journal_sendv tested=journal_send_differential
pub fn measure(fields: &[&[u8]], shapes: &mut [Shape]) -> (r: Result<Measured, i32>)
    requires
        fields.len() <= old(shapes).len(),
        fields.len() <= 1024,
    ensures
        final(shapes).len() == old(shapes).len(),
        match r {
            Ok(m) => {
                &&& forall|i: int| 0 <= i < fields.len() ==> shape_of(#[trigger] final(shapes)[i], fields[i]@)
                &&& m.pieces == pieces_count(contents(fields@))
                &&& m.identified == any_identifier(contents(fields@))
            },
            Err(e) => e == EINVAL && exists|i: int| 0 <= i < fields.len() && !field_ok(#[trigger] fields[i]@),
        },
{
    let ghost fs = contents(fields@);
    let mut pieces: usize = 0;
    let mut identified = false;
    let mut i: usize = 0;
    while i < fields.len()
        invariant
            i <= fields.len() <= shapes.len(),
            fields.len() <= 1024,
            shapes.len() == old(shapes).len(),
            fs == contents(fields@),
            forall|j: int| 0 <= j < i ==> shape_of(#[trigger] shapes[j], fields[j]@),
            pieces == pieces_count(fs.subrange(0, i as int)),
            pieces <= 5 * i,
            identified == any_identifier(fs.subrange(0, i as int)),
        decreases fields.len() - i,
    {
        let f = fields[i];
        let s = match check_field(f) {
            Some(s) => s,
            None => return Err(EINVAL),
        };
        shapes[i] = s;
        let this = starts_with(f, 0, &IDENTIFIER);
        proof {
            let before = fs.subrange(0, i as int);
            let now = fs.subrange(0, i + 1);
            assert(now.drop_last() =~= before);
            assert(now.last() == f@);
            assert forall|j: int| 0 <= j < before.len() implies now[j] == #[trigger] before[j] by {}
            if this {
                assert(is_identifier(now[i as int]));
            }
            if any_identifier(before) {
                let j = choose|j: int| 0 <= j < before.len() && is_identifier(#[trigger] before[j]);
                assert(is_identifier(now[j]));
            }
            if any_identifier(now) {
                let j = choose|j: int| 0 <= j < now.len() && is_identifier(#[trigger] now[j]);
                if j < i {
                    assert(is_identifier(before[j]));
                }
            }
        }
        identified = identified || this;
        pieces += if s.framed { 5 } else { 2 };
        i += 1;
    }
    proof {
        assert(fs.subrange(0, i as int) =~= fs);
    }
    Ok(Measured { pieces, identified })
}

/// The pieces of the message for `fields`, whose shapes [`measure`] found.
/// `prog` is the program's name if it may be used. `false` if they are more
/// than `out` holds.
// port: src/libsystemd/sd-journal/journal-send.c sd_journal_sendv tested=journal_send_differential
pub fn build<'a, const N: usize>(
    fields: &[&'a [u8]],
    shapes: &'a [Shape],
    m: &Measured,
    prog: Option<&'a [u8]>,
    out: &mut Iovs<'a, N>,
) -> (r: bool)
    requires
        fields.len() <= shapes.len(),
        fields.len() <= 1024,
        forall|i: int| 0 <= i < fields.len() ==> shape_of(#[trigger] shapes[i], fields[i]@),
        m.pieces == pieces_count(contents(fields@)),
        m.identified == any_identifier(contents(fields@)),
        old(out)@.len() == 0,
        prog matches Some(name) ==> !name@.contains(b'\n'),
    ensures
        r == (pieces_count(contents(fields@)) + if m.identified || prog.is_none() {
            0int
        } else {
            3
        } <= N),
        r ==> joined(final(out)@) == message_spec(
            contents(fields@),
            match prog {
                Some(name) => Some(name@),
                None => None,
            },
        ),
{
    let ghost fs = contents(fields@);
    proof {
        lemma_count_prefix(fs, 0);
    }
    let name = if m.identified { None } else { prog };
    if m.pieces + (if name.is_some() { 3usize } else { 0 }) > N {
        return false;
    }
    let mut i: usize = 0;
    assert(joined(out@) =~= fields_spec(fs.subrange(0, 0)));
    while i < fields.len()
        invariant
            i <= fields.len() <= shapes.len(),
            fs == contents(fields@),
            forall|j: int| 0 <= j < fields.len() ==> shape_of(#[trigger] shapes[j], fields[j]@),
            out@.len() == pieces_count(fs.subrange(0, i as int)),
            pieces_count(fs) <= N,
            joined(out@) == fields_spec(fs.subrange(0, i as int)),
        decreases fields.len() - i,
    {
        let f = fields[i];
        let s = &shapes[i];
        let ghost before = joined(out@);
        proof {
            assert(shape_of(shapes[i as int], fields[i as int]@));
            let now = fs.subrange(0, i + 1);
            assert(now.drop_last() =~= fs.subrange(0, i as int));
            assert(now =~= fs.subrange(0, i as int).push(f@));
            lemma_fields_push(fs.subrange(0, i as int), f@);
            lemma_count_prefix(fs, i + 1);
            lemma_index(f@, b'=');
            assert(s.eq < f.len());
        }
        if s.framed {
            let name = slice_subrange(f, 0, s.eq);
            let value = slice_subrange(f, s.eq + 1, f.len());
            let ghost p0 = out@;
            let _ = out.push(name);
            let _ = out.push(&NEWLINE);
            let _ = out.push(&s.size);
            let _ = out.push(value);
            let _ = out.push(&NEWLINE);
            proof {
                lemma_joined_push(p0, name@);
                let p1 = p0.push(name@);
                lemma_joined_push(p1, NEWLINE@);
                let p2 = p1.push(NEWLINE@);
                lemma_joined_push(p2, s.size@);
                let p3 = p2.push(s.size@);
                lemma_joined_push(p3, value@);
                let p4 = p3.push(value@);
                lemma_joined_push(p4, NEWLINE@);
                assert(joined(out@) =~= before.add(field_spec(f@)));
            }
        } else {
            let ghost p0 = out@;
            let _ = out.push(f);
            let _ = out.push(&NEWLINE);
            proof {
                lemma_joined_push(p0, f@);
                lemma_joined_push(p0.push(f@), NEWLINE@);
                assert(joined(out@) =~= before.add(field_spec(f@)));
            }
        }
        i += 1;
    }
    assert(fs.subrange(0, i as int) =~= fs);
    if let Some(name) = name {
        let ghost p0 = out@;
        let _ = out.push(&IDENTIFIER);
        let _ = out.push(name);
        let _ = out.push(&NEWLINE);
        proof {
            let f = IDENTIFIER@.add(name@);
            lemma_joined_push(p0, IDENTIFIER@);
            lemma_joined_push(p0.push(IDENTIFIER@), name@);
            lemma_joined_push(p0.push(IDENTIFIER@).push(name@), NEWLINE@);
            lemma_fields_push(fs, f);
            lemma_index(f, b'\n');
            assert(nl_at(f) < 0) by {
                if nl_at(f) >= 0 {
                    let j = nl_at(f);
                    if j >= 18 {
                        assert(name@.contains(name@[j - 18]));
                    }
                }
            }
            assert(joined(out@) =~= fields_spec(fs).add(field_spec(f)));
        }
    }
    true
}

} // verus!

#[cfg(test)]
mod tests {
    #![allow(clippy::unwrap_used)]
    use super::*;

    fn message(fields: &[&[u8]], prog: Option<&[u8]>) -> Result<Vec<u8>, i32> {
        let mut shapes = [Shape { eq: 0, framed: false, size: [0; 8] }; 8];
        let m = measure(fields, &mut shapes)?;
        let mut out = Iovs::<43>::new();
        assert!(build(fields, &shapes, &m, prog, &mut out));
        Ok(out.to_vec())
    }

    #[test]
    fn plain_and_framed_fields() {
        assert_eq!(message(&[b"MESSAGE=hi"], None).unwrap(), b"MESSAGE=hi\n");
        // The example of docs/JOURNAL_NATIVE_PROTOCOL.md.
        assert_eq!(
            message(&[b"CODE_LINE=77", b"BINARY_BLOB=xx\nx", b"CODE_FUNC=some_func"], None).unwrap(),
            b"CODE_LINE=77\nBINARY_BLOB\n\x04\0\0\0\0\0\0\0xx\nx\nCODE_FUNC=some_func\n"
        );
        assert_eq!(message(&[b"A=\n"], None).unwrap(), b"A\n\x01\0\0\0\0\0\0\0\n\n");
        assert_eq!(message(&[b"A="], None).unwrap(), b"A=\n");
    }

    #[test]
    fn sizes_are_little_endian() {
        assert_eq!(le64(0x0123_4567_89ab_cdef), 0x0123_4567_89ab_cdef_u64.to_le_bytes());
        assert_eq!(le64(u64::MAX), [0xff; 8]);
    }

    #[test]
    fn the_program_name_is_added_once() {
        assert_eq!(message(&[b"A=b"], Some(b"prog")).unwrap(), b"A=b\nSYSLOG_IDENTIFIER=prog\n");
        assert_eq!(message(&[b"SYSLOG_IDENTIFIER=x"], Some(b"prog")).unwrap(), b"SYSLOG_IDENTIFIER=x\n");
        assert_eq!(
            message(&[b"SYSLOG_IDENTIFIERS=x"], Some(b"prog")).unwrap(),
            b"SYSLOG_IDENTIFIERS=x\nSYSLOG_IDENTIFIER=prog\n"
        );
    }

    #[test]
    fn malformed_fields() {
        for f in [&b""[..], b"x", b"=", b"noeq", b"=v", b"a\nb=c", b"a\nb"] {
            assert_eq!(message(&[b"A=b", f], None), Err(EINVAL), "{f:?}");
        }
    }

    #[test]
    fn a_list_too_short_is_refused() {
        let fields: [&[u8]; 2] = [b"A=b", b"C=\n"];
        let mut shapes = [Shape { eq: 0, framed: false, size: [0; 8] }; 2];
        let m = measure(&fields, &mut shapes).unwrap();
        assert_eq!((m.pieces, m.identified), (7, false));
        assert!(build(&fields, &shapes, &m, None, &mut Iovs::<7>::new()));
        assert!(!build(&fields, &shapes, &m, None, &mut Iovs::<6>::new()));
        assert!(!build(&fields, &shapes, &m, Some(b"p"), &mut Iovs::<9>::new()));
    }
}
