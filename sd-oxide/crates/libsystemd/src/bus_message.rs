// SPDX-License-Identifier: LGPL-2.1-or-later
//! A received D-Bus message: the parser and the reader of systemd v263's
//! `src/libsystemd/sd-bus/bus-message.c`, as functions of the bytes.
//!
//! [`parse`] is `bus_message_from_malloc()`: `message_from_header()` and
//! `message_parse_fields()` with `message_skip_fields()`. It takes the
//! whole message as it came off the wire and checks the fixed header, the
//! sizes and every header field. Like upstream it does not look at the
//! body: the body is checked value by value as it is read.
//!
//! The reader is the part of [`Message`] that follows
//! `sd_bus_message_read_basic()`, `_enter_container()`,
//! `_exit_container()`, `_peek_type()`, `_skip()`, `_rewind()` and
//! `_at_end()`. A value read is a number or, for a string, an object path
//! or a signature, a [`Span`] of the body; nothing is copied but the
//! signatures of the containers that are open.
//!
//! Errors are upstream's `errno` values, positive. Where upstream returns
//! 0 for "nothing here" (the end of an array) the functions return
//! `Ok(None)` or `Ok(false)`.
//!
//! The code sits in `verus!` and is checked by [Verus]. Verus proves, for
//! every sequence of bytes and every sequence of calls:
//!
//! - nothing here panics: every index into the message is in bounds, no
//!   length or offset arithmetic overflows, every loop ends and the
//!   recursion of [`Message::skip`] and of the header fields is bounded
//!   by the 128 containers upstream allows;
//! - a message that [`parse`] accepts keeps the invariant
//!   [`Message::wf`] through every call: the body is the rest of the
//!   message after the header fields padded to 8 bytes, the read position
//!   is inside it, at most 128 containers are open;
//! - what [`parse`] promises about an accepted header (see its `ensures`):
//!   the names it gives are valid names of their kind, each followed by
//!   its NUL inside the header fields, the signature is a valid
//!   signature, and the fields each message type requires are there;
//! - a string, object path or signature that is read lies inside the
//!   body with its NUL, has no NUL in it and is valid UTF-8, a valid
//!   object path or a valid signature; an array that is entered declares
//!   at most 64 MiB.
//!
//! What follows v263 where it is not the D-Bus specification:
//!
//! - the protocol version may be 2 as well as 1;
//! - a boolean is true for any value that is not 0;
//! - a header field that is not known may have any valid signature, and
//!   inside it a variant may hold no value or several; its arrays are
//!   skipped by their length, without a look at the elements;
//! - a message may have a body and no signature field; then nothing can
//!   be read from it;
//! - the elements of an array may run past the length the array
//!   declares; leaving the array then fails with `EBUSY`;
//! - the limit of 128 MiB on a message is not checked here.
//!
//! One runtime check has no counterpart upstream: [`Message::skip`]
//! stops with `EBADMSG` if an array element was skipped without the read
//! position moving. Every type takes at least one byte, so this cannot
//! happen; it is there because that is not proved, and the loop over an
//! array has to be shown to end.
//!
//! To check: `tools/verus.sh`.
//!
//! [Verus]: https://github.com/verus-lang/verus
#![forbid(unsafe_code)]
#![allow(
    clippy::indexing_slicing,
    clippy::manual_range_contains,
    clippy::collapsible_else_if,
    clippy::collapsible_if,
    clippy::nonminimal_bool,
    clippy::needless_return,
    clippy::question_mark,
    clippy::len_zero,
    clippy::manual_map,
    clippy::single_match,
    clippy::byte_char_slices,
    clippy::needless_bool,
    clippy::if_same_then_else,
    clippy::collapsible_match,
    clippy::assign_op_pattern,
    clippy::type_complexity,
    clippy::needless_late_init,
    clippy::manual_unwrap_or_default
)]

use sd_verified::bus_signature::{
    alignment, element_length_at, is_basic, is_container, is_pair, is_single, is_trivial, is_valid, is_valid_type, size,
};
#[cfg(verus_keep_ghost)]
use sd_verified::bus_signature::valid_spec;
use sd_verified::bus_wire::{align_to, get_u16, get_u32, get_u64, peek, signature_at, string_at, Kind};
#[cfg(verus_keep_ghost)]
use sd_verified::bus_wire::{c_string_at, kind_spec, u32_at};
use sd_verified::bytes::{bytes_eq, range_eq, to_vec};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

pub const ENXIO: i32 = 6;

pub const EBUSY: i32 = 16;

pub const EINVAL: i32 = 22;

pub const ERANGE: i32 = 34;

pub const EBADMSG: i32 = 74;

pub const EOPNOTSUPP: i32 = 95;

/// `sizeof(BusMessageHeader)`.
pub const HEADER_SIZE: usize = 16;

/// `BUS_CONTAINER_DEPTH`.
pub const CONTAINER_DEPTH: usize = 128;

/// `BUS_ARRAY_MAX_SIZE`.
pub const ARRAY_MAX_SIZE: u32 = 67108864;

pub const METHOD_CALL: u8 = 1;

pub const METHOD_RETURN: u8 = 2;

pub const METHOD_ERROR: u8 = 3;

pub const SIGNAL: u8 = 4;

/// `SD_BUS_TYPE_STRUCT` and `SD_BUS_TYPE_DICT_ENTRY`: what a container is
/// called when it is entered, where the signature has `(` and `{`.
pub const TYPE_STRUCT: u8 = b'r';

pub const TYPE_DICT_ENTRY: u8 = b'e';

/// Where a string lies: its first byte and its length. (A pair and not
/// a struct with names: Verus's checks of this crate do not get along
/// with a derived `Clone`.)
pub type Span = (usize, usize);

/// A basic value as it is read. Signed integers and doubles are their
/// bits; a string, an object path or a signature is where it lies in the
/// body; a file descriptor is its index into the descriptors that came
/// with the message.
pub enum Basic {
    Byte(u8),
    Bool(bool),
    U16(u16),
    U32(u32),
    U64(u64),
    Str(Span),
    Fd(u32),
}

/// `BusMessageContainer`, as far as reading needs it.
pub struct Container {
    /// 0 for the message itself, `a`, `v`, `r` or `e`.
    pub enclosing: u8,
    /// What the container holds; for an array the type of one element.
    pub signature: Vec<u8>,
    /// How far in `signature` reading is. Stays 0 in an array.
    pub index: usize,
    /// Where in the body the contents begin.
    pub begin: usize,
    /// For an array: where in the body its length is.
    pub array_at: usize,
}

pub struct Message {
    /// The message as it came: header, fields, padding, body.
    pub blob: Vec<u8>,
    /// Big endian.
    pub big: bool,
    pub kind: u8,
    pub flags: u8,
    pub version: u8,
    pub serial: u32,
    /// 0: none.
    pub reply_serial: u32,
    pub fields_size: usize,
    pub body_start: usize,
    pub body_size: usize,
    pub n_fds: usize,
    /// Spans of `blob`.
    pub path: Option<Span>,
    pub interface: Option<Span>,
    pub member: Option<Span>,
    pub error_name: Option<Span>,
    pub destination: Option<Span>,
    pub sender: Option<Span>,
    /// A span of the body: the first string of an error message.
    pub error_message: Option<Span>,
    /// Whether there is a signature field; without one `top.signature`
    /// is empty.
    pub has_signature: bool,
    pub rindex: usize,
    /// The container reading is in.
    pub top: Container,
    /// The containers around it, the message itself first.
    pub stack: Vec<Container>,
}

pub open spec fn container_wf(c: Container, body_size: usize) -> bool {
    &&& c.index <= c.signature.len()
    &&& c.begin <= body_size
    &&& c.enclosing == b'a' ==> c.array_at + 4 <= body_size
}

/// `sp` is a name of kind `kind` in the header fields of `data`, with
/// its NUL.
pub open spec fn name_ok(data: Seq<u8>, fields_size: usize, sp: Option<Span>, kind: Kind) -> bool {
    sp matches Some(p) ==> {
        &&& HEADER_SIZE <= p.0
        &&& p.0 + p.1 < HEADER_SIZE + fields_size <= data.len()
        &&& data[p.0 + p.1] == 0
        &&& kind_spec(kind, data.subrange(p.0 as int, p.0 + p.1))
    }
}

fn sig_is(fields: &[u8], start: usize, len: usize, c: u8) -> (r: bool)
    requires
        start + len <= fields.len(),
{
    len == 1 && fields[start] == c
}

/// Whether `contents` is at `at` in `sig`.
fn starts_with_at(sig: &[u8], at: usize, contents: &[u8]) -> (r: bool)
    ensures
        r ==> at + contents.len() <= sig.len(),
{
    if at > sig.len() || contents.len() > sig.len() - at {
        return false;
    }
    range_eq(sig, at, contents, 0, contents.len())
}

fn span_is(data: &[u8], sp: Option<Span>, what: &[u8]) -> (r: bool)
    requires
        sp matches Some(p) ==> p.0 + p.1 <= data.len(),
{
    match sp {
        Some(p) => bytes_eq(slice_subrange(data, p.0, p.0 + p.1), what),
        None => false,
    }
}

/// The value of a header field that is not known, skipped by its
/// signature. Gives the offset after it.
// port: src/libsystemd/sd-bus/bus-message.c message_skip_fields tested=bus_message_differential
fn skip_fields(fields: &[u8], from: usize, big: bool, sig: &[u8], depth: usize) -> (r: Result<usize, i32>)
    requires
        from <= fields.len(),
        depth <= CONTAINER_DEPTH,
    ensures
        r matches Ok(n) ==> from <= n <= fields.len(),
    decreases CONTAINER_DEPTH - depth,
{
    if depth >= CONTAINER_DEPTH {
        return Err(EBADMSG);
    }
    let limit = fields.len();
    let mut ri = from;
    let mut i: usize = 0;
    while i < sig.len()
        invariant
            i <= sig.len(),
            ri <= fields.len(),
            from <= ri,
            limit == fields.len(),
            depth < CONTAINER_DEPTH,
        decreases sig.len() - i,
    {
        let t = sig[i];
        if t == b's' || t == b'o' {
            let kind = if t == b's' {
                Kind::Utf8
            } else {
                Kind::ObjectPath
            };
            match string_at(fields, limit, ri, big, kind) {
                Some((_, _, next)) => {
                    ri = next;
                },
                None => {
                    return Err(EBADMSG);
                },
            }
            i += 1;
        } else if t == b'g' {
            match signature_at(fields, limit, ri) {
                Some((_, _, next)) => {
                    ri = next;
                },
                None => {
                    return Err(EBADMSG);
                },
            }
            i += 1;
        } else if is_basic(t) {
            let a = match alignment(t) {
                Some(a) => a,
                None => {
                    return Err(EINVAL);
                },
            };
            let k = match size(t) {
                Some(k) => k,
                None => {
                    return Err(EINVAL);
                },
            };
            match peek(fields, limit, ri, a, k) {
                Some((_, end)) => {
                    ri = end;
                },
                None => {
                    return Err(EBADMSG);
                },
            }
            i += 1;
        } else if t == b'a' {
            let l = match element_length_at(sig, i + 1, true, 0, 0) {
                Some(l) => l,
                None => {
                    return Err(EINVAL);
                },
            };
            let et = sig[i + 1];
            let a = match alignment(et) {
                Some(a) => a,
                None => {
                    return Err(EINVAL);
                },
            };
            let (at, after) = match peek(fields, limit, ri, 4, 4) {
                Some(v) => v,
                None => {
                    return Err(EBADMSG);
                },
            };
            let nas = get_u32(fields, at, big);
            if nas > ARRAY_MAX_SIZE {
                return Err(EBADMSG);
            }
            let (_, first) = match peek(fields, limit, after, a, 0) {
                Some(v) => v,
                None => {
                    return Err(EBADMSG);
                },
            };
            // For elements of fixed size, the array must consist of
            // whole elements.
            match size(et) {
                Some(k) => {
                    if nas as usize % k != 0 {
                        return Err(EBADMSG);
                    }
                },
                None => {},
            }
            // The array is skipped in one go, without a look at the
            // elements.
            match peek(fields, limit, first, 1, nas as usize) {
                Some((_, end)) => {
                    ri = end;
                },
                None => {
                    return Err(EBADMSG);
                },
            }
            i += 1 + l;
        } else if t == b'v' {
            let (start, len, next) = match signature_at(fields, limit, ri) {
                Some(v) => v,
                None => {
                    return Err(EBADMSG);
                },
            };
            let inner = slice_subrange(fields, start, start + len);
            match skip_fields(fields, next, big, inner, depth + 1) {
                Ok(n) => {
                    ri = n;
                },
                Err(e) => {
                    return Err(e);
                },
            }
            i += 1;
        } else if t == b'(' {
            // The members follow inline, after padding to the alignment
            // of a struct.
            match peek(fields, limit, ri, 8, 0) {
                Some((_, end)) => {
                    ri = end;
                },
                None => {
                    return Err(EBADMSG);
                },
            }
            i += 1;
        } else if t == b')' {
            i += 1;
        } else {
            return Err(EBADMSG);
        }
    }
    Ok(ri)
}

/// A string of a header field: `message_peek_field_string()` with the
/// validator of `kind`. Gives its span in the whole message and the
/// offset in the fields after its NUL.
#[allow(unused_variables)]
fn field_string(data: &[u8], fields: &[u8], ri: usize, big: bool, kind: Kind) -> (r: Result<(Span, usize), i32>)
    requires
        HEADER_SIZE + fields.len() <= data.len(),
        fields@ == data@.subrange(HEADER_SIZE as int, HEADER_SIZE + fields.len()),
    ensures
        r matches Ok((sp, next)) ==> {
            &&& ri < next <= fields.len()
            &&& name_ok(data@, fields.len(), Some(sp), kind)
        },
{
    match string_at(fields, fields.len(), ri, big, kind) {
        Some((start, len, next)) => {
            proof {
                assert(fields@.subrange(start as int, start + len) =~= data@.subrange(
                    HEADER_SIZE + start,
                    HEADER_SIZE + start + len,
                ));
                assert(fields@[start + len] == data@[HEADER_SIZE + start + len]);
            }
            Ok(((HEADER_SIZE + start, len), next))
        },
        None => Err(EBADMSG),
    }
}

/// A 32-bit header field.
// port: src/libsystemd/sd-bus/bus-message.c message_peek_field_uint32 tested=bus_message_differential
fn field_u32(fields: &[u8], ri: usize, big: bool) -> (r: Result<(u32, usize), i32>)
    ensures
        r matches Ok((_, next)) ==> ri < next <= fields.len(),
{
    match peek(fields, fields.len(), ri, 4, 4) {
        Some((at, end)) => Ok((get_u32(fields, at, big), end)),
        None => Err(EBADMSG),
    }
}

/// The variable arguments a read by a type string consumes, in place of
/// the C `va_list` that `sd_bus_message_read()` and `_readv()` take.
/// Walking the type string, the reader asks for one `count` where C would
/// `va_arg(ap, unsigned)` the number of array elements to read, and one
/// `variant` where C would `va_arg(ap, const char*)` the contents of a
/// variant; the output pointers of C become the [`Basic`] values the
/// reader collects. The counts and the variants are taken in the order
/// the reader meets arrays and variants.
pub struct ReadArgs {
    pub counts: Vec<u32>,
    pub ci: usize,
    pub variants: Vec<Vec<u8>>,
    pub vi: usize,
}

impl ReadArgs {
    pub fn new(counts: Vec<u32>, variants: Vec<Vec<u8>>) -> ReadArgs {
        ReadArgs { counts, ci: 0, variants, vi: 0 }
    }

    /// The count for the next array; `EINVAL` if the plan runs out (a C
    /// caller would read undefined bytes off the stack).
    fn next_count(&mut self) -> (r: Result<u32, i32>) {
        if self.ci < self.counts.len() {
            let v = self.counts[self.ci];
            self.ci = self.ci + 1;
            Ok(v)
        } else {
            Err(EINVAL)
        }
    }

    /// The contents signature for the next variant.
    fn next_variant(&mut self) -> (r: Result<Vec<u8>, i32>) {
        if self.vi < self.variants.len() {
            let v = to_vec(self.variants[self.vi].as_slice());
            self.vi = self.vi + 1;
            Ok(v)
        } else {
            Err(EINVAL)
        }
    }
}

impl Message {
    /// The body: what follows the header fields and their padding.
    pub open spec fn body(&self) -> Seq<u8> {
        self.blob@.subrange(self.body_start as int, self.body_start + self.body_size)
    }

    /// What holds for every message between calls.
    pub open spec fn wf(&self) -> bool {
        &&& self.body_start + self.body_size == self.blob.len()
        &&& self.rindex <= self.body_size
        &&& self.stack.len() <= CONTAINER_DEPTH
        &&& container_wf(self.top, self.body_size)
        &&& forall|i: int| 0 <= i < self.stack.len() ==> container_wf(#[trigger] self.stack[i], self.body_size)
    }

    /// What [`parse`] has checked of the header.
    pub open spec fn header_ok(&self) -> bool {
        &&& self.serial != 0
        &&& self.version == 1 || self.version == 2
        &&& self.kind != 0
        &&& self.body_start % 8 == 0
        &&& HEADER_SIZE + self.fields_size <= self.body_start < HEADER_SIZE + self.fields_size + 8
        &&& self.body_start + self.body_size == self.blob.len()
        &&& name_ok(self.blob@, self.fields_size, self.path, Kind::ObjectPath)
        &&& name_ok(self.blob@, self.fields_size, self.interface, Kind::Interface)
        &&& name_ok(self.blob@, self.fields_size, self.member, Kind::Member)
        &&& name_ok(self.blob@, self.fields_size, self.error_name, Kind::Interface)
        &&& name_ok(self.blob@, self.fields_size, self.destination, Kind::Service)
        &&& name_ok(self.blob@, self.fields_size, self.sender, Kind::Service)
        &&& self.kind == METHOD_CALL ==> self.path.is_some() && self.member.is_some() && self.reply_serial == 0
        &&& self.kind == SIGNAL ==> self.path.is_some() && self.interface.is_some() && self.member.is_some()
            && self.reply_serial == 0
        &&& self.kind == METHOD_RETURN ==> self.reply_serial != 0
        &&& self.kind == METHOD_ERROR ==> self.reply_serial != 0 && self.error_name.is_some()
    }

    /// Reading changes the read position and the containers and nothing
    /// else.
    pub open spec fn same_header(&self, o: &Message) -> bool {
        &&& self.blob@ == o.blob@
        &&& self.big == o.big
        &&& self.kind == o.kind
        &&& self.flags == o.flags
        &&& self.version == o.version
        &&& self.serial == o.serial
        &&& self.reply_serial == o.reply_serial
        &&& self.fields_size == o.fields_size
        &&& self.body_start == o.body_start
        &&& self.body_size == o.body_size
        &&& self.n_fds == o.n_fds
        &&& self.path == o.path
        &&& self.interface == o.interface
        &&& self.member == o.member
        &&& self.error_name == o.error_name
        &&& self.destination == o.destination
        &&& self.sender == o.sender
        &&& self.has_signature == o.has_signature
    }

    // port: src/libsystemd/sd-bus/bus-message.c message_end_of_signature tested=bus_message_differential
    fn end_of_signature(&self) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == (self.top.index >= self.top.signature.len()),
    {
        self.top.index >= self.top.signature.len()
    }

    /// The length an array declares.
    fn array_len(&self) -> (r: u32)
        requires
            self.wf(),
            self.top.enclosing == b'a',
    {
        let body = slice_subrange(self.blob.as_slice(), self.body_start, self.body_start + self.body_size);
        get_u32(body, self.top.array_at, self.big)
    }

    // port: src/libsystemd/sd-bus/bus-message.c message_end_of_array tested=bus_message_differential
    fn end_of_array(&self, index: usize) -> (r: bool)
        requires
            self.wf(),
        ensures
            r ==> self.top.enclosing == b'a',
    {
        if self.top.enclosing != b'a' {
            return false;
        }
        let l = self.array_len();
        match (self.top.begin as u64).checked_add(l as u64) {
            Some(end) => index as u64 >= end,
            None => false,
        }
    }

    /// `sd_bus_message_at_end()`.
    // port: src/libsystemd/sd-bus/bus-message.c sd_bus_message_at_end partial
    pub fn at_end(&self, complete: bool) -> (r: bool)
        requires
            self.wf(),
    {
        if complete && self.stack.len() > 0 {
            return false;
        }
        self.end_of_signature() || self.end_of_array(self.rindex)
    }

    /// `sd_bus_message_read_basic()`: the next value, which has to be of
    /// type `t`. `Ok(None)` at the end of an array.
    // port: src/libsystemd/sd-bus/bus-message.c sd_bus_message_read_basic partial
    pub fn read_basic(&mut self, t: u8) -> (r: Result<Option<Basic>, i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).same_header(old(self)),
            final(self).error_message == old(self).error_message,
            final(self).stack@ == old(self).stack@,
            final(self).top.signature == old(self).top.signature,
            final(self).top.enclosing == old(self).top.enclosing,
            final(self).top.begin == old(self).top.begin,
            final(self).top.array_at == old(self).top.array_at,
            r matches Ok(Some(_)) ==> final(self).rindex > old(self).rindex,
            !(r matches Ok(Some(_))) ==> final(self).rindex == old(self).rindex && final(self).top.index == old(
                self,
            ).top.index,
            r matches Ok(Some(Basic::Str(sp))) ==> {
                &&& c_string_at(final(self).body(), final(self).body_size as int, sp.0 as int, sp.1 as int)
                &&& t == b's' ==> kind_spec(Kind::Utf8, final(self).body().subrange(sp.0 as int, sp.0 + sp.1))
                &&& t == b'o' ==> kind_spec(Kind::ObjectPath, final(self).body().subrange(sp.0 as int, sp.0 + sp.1))
                &&& t == b'g' ==> valid_spec(final(self).body().subrange(sp.0 as int, sp.0 + sp.1), true)
            },
            r matches Ok(Some(Basic::Fd(j))) ==> j < final(self).n_fds,
    {
        if !is_basic(t) {
            return Err(EINVAL);
        }
        if self.end_of_signature() {
            return Err(ENXIO);
        }
        if self.end_of_array(self.rindex) {
            return Ok(None);
        }
        if self.top.signature[self.top.index] != t {
            return Err(ENXIO);
        }
        let body = slice_subrange(self.blob.as_slice(), self.body_start, self.body_start + self.body_size);
        let limit = self.body_size;
        let value: Basic;
        let next: usize;
        if t == b's' || t == b'o' {
            let kind = if t == b's' {
                Kind::Utf8
            } else {
                Kind::ObjectPath
            };
            match string_at(body, limit, self.rindex, self.big, kind) {
                Some((start, len, n)) => {
                    value = Basic::Str((start, len));
                    next = n;
                },
                None => {
                    return Err(EBADMSG);
                },
            }
        } else if t == b'g' {
            match signature_at(body, limit, self.rindex) {
                Some((start, len, n)) => {
                    value = Basic::Str((start, len));
                    next = n;
                },
                None => {
                    return Err(EBADMSG);
                },
            }
        } else {
            let a = match alignment(t) {
                Some(a) => a,
                None => {
                    return Err(EINVAL);
                },
            };
            let k = match size(t) {
                Some(k) => k,
                None => {
                    return Err(EINVAL);
                },
            };
            let (at, end) = match peek(body, limit, self.rindex, a, k) {
                Some(v) => v,
                None => {
                    return Err(EBADMSG);
                },
            };
            if t == b'y' {
                value = Basic::Byte(body[at]);
            } else if t == b'b' {
                // Any value but 0 is true.
                value = Basic::Bool(get_u32(body, at, self.big) != 0);
            } else if t == b'n' || t == b'q' {
                value = Basic::U16(get_u16(body, at, self.big));
            } else if t == b'i' || t == b'u' {
                value = Basic::U32(get_u32(body, at, self.big));
            } else if t == b'h' {
                let j = get_u32(body, at, self.big);
                if j as usize >= self.n_fds {
                    return Err(EBADMSG);
                }
                value = Basic::Fd(j);
            } else {
                value = Basic::U64(get_u64(body, at, self.big));
            }
            next = end;
        }
        self.rindex = next;
        if self.top.enclosing != b'a' {
            self.top.index = self.top.index + 1;
        }
        Ok(Some(value))
    }

    /// `sd_bus_message_peek_type()` asked for both the type and the
    /// contents: the type of the next value, and for a container what it
    /// holds. `Ok(None)` at the end of the container.
    // port: src/libsystemd/sd-bus/bus-message.c sd_bus_message_peek_type partial
    pub fn peek_type(&self) -> (r: Result<Option<(u8, Option<Vec<u8>>)>, i32>)
        requires
            self.wf(),
        ensures
            r matches Ok(None) ==> self.top.index >= self.top.signature.len() || self.top.enclosing == b'a',
            r matches Ok(Some((t, c))) ==> self.top.index < self.top.signature.len(),
    {
        if self.end_of_signature() {
            return Ok(None);
        }
        if self.end_of_array(self.rindex) {
            return Ok(None);
        }
        let sig = self.top.signature.as_slice();
        let index = self.top.index;
        let c = sig[index];
        if is_basic(c) {
            return Ok(Some((c, None)));
        }
        if c == b'a' {
            let l = match element_length_at(sig, index + 1, true, 0, 0) {
                Some(l) => l,
                None => {
                    return Err(EINVAL);
                },
            };
            return Ok(Some((b'a', Some(to_vec(slice_subrange(sig, index + 1, index + 1 + l))))));
        }
        if c == b'(' || c == b'{' {
            let l = match element_length_at(sig, index, true, 0, 0) {
                Some(l) => l,
                None => {
                    return Err(EINVAL);
                },
            };
            if l < 2 {
                return Err(EINVAL);
            }
            let t = if c == b'(' {
                TYPE_STRUCT
            } else {
                TYPE_DICT_ENTRY
            };
            return Ok(Some((t, Some(to_vec(slice_subrange(sig, index + 1, index + l - 1))))));
        }
        if c == b'v' {
            let body = slice_subrange(self.blob.as_slice(), self.body_start, self.body_start + self.body_size);
            return match signature_at(body, self.body_size, self.rindex) {
                Some((start, len, _)) => Ok(Some((b'v', Some(to_vec(slice_subrange(body, start, start + len)))))),
                None => Err(EBADMSG),
            };
        }
        Err(EINVAL)
    }

    /// `sd_bus_message_enter_container()`. `t` is `a`, `v`, `r` (a
    /// struct) or `e` (a dict entry), and `contents` what it has to hold;
    /// with `t` 0 or without `contents` whatever container is next is
    /// entered. `Ok(false)` at the end of an array.
    // port: src/libsystemd/sd-bus/bus-message.c sd_bus_message_enter_container partial
    // port: src/libsystemd/sd-bus/bus-message.c bus_message_enter_array tested=bus_message_differential
    // port: src/libsystemd/sd-bus/bus-message.c bus_message_enter_variant tested=bus_message_differential
    // port: src/libsystemd/sd-bus/bus-message.c bus_message_enter_struct tested=bus_message_differential
    // port: src/libsystemd/sd-bus/bus-message.c bus_message_enter_dict_entry tested=bus_message_differential
    pub fn enter_container(&mut self, t: u8, contents: Option<&[u8]>) -> (r: Result<bool, i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).same_header(old(self)),
            final(self).error_message == old(self).error_message,
            r matches Ok(true) ==> {
                &&& final(self).stack.len() == old(self).stack.len() + 1
                &&& final(self).rindex >= old(self).rindex
                &&& final(self).top.enclosing == b'a' ==> final(self).rindex >= old(self).rindex + 4 && u32_at(
                    final(self).body(),
                    final(self).top.array_at as int,
                    final(self).big,
                ) <= ARRAY_MAX_SIZE
            },
            !(r matches Ok(true)) ==> final(self).stack.len() == old(self).stack.len() && final(self).rindex == old(
                self,
            ).rindex,
    {
        if t == 0 && contents.is_some() {
            return Err(EINVAL);
        }
        let mut t = t;
        let what: Vec<u8>;
        match contents {
            Some(c) if t != 0 => {
                what = to_vec(c);
            },
            _ => {
                // Whatever container is next.
                match self.peek_type() {
                    Err(e) => {
                        return Err(e);
                    },
                    Ok(None) => {
                        if t != 0 {
                            return Err(ENXIO);
                        }
                        if self.stack.len() >= CONTAINER_DEPTH {
                            return Err(EBADMSG);
                        }
                        if self.end_of_signature() {
                            return Err(ENXIO);
                        }
                        return Ok(false);
                    },
                    Ok(Some((tt, cc))) => {
                        if t != 0 && t != tt {
                            return Err(ENXIO);
                        }
                        t = tt;
                        match cc {
                            Some(c) => {
                                what = c;
                            },
                            None => {
                                // A basic type is next, and that is no
                                // container. Upstream does not define
                                // this case.
                                return Err(EINVAL);
                            },
                        }
                    },
                }
            },
        }
        if self.stack.len() >= CONTAINER_DEPTH {
            return Err(EBADMSG);
        }
        if self.end_of_signature() {
            return Err(ENXIO);
        }
        if self.end_of_array(self.rindex) {
            return Ok(false);
        }
        let body = slice_subrange(self.blob.as_slice(), self.body_start, self.body_start + self.body_size);
        let limit = self.body_size;
        let sig = self.top.signature.as_slice();
        let index = self.top.index;
        let in_array = self.top.enclosing == b'a';
        let contents = what.as_slice();
        let l = contents.len();
        let mut array_at: usize = 0;
        if t == b'a' {
            if !is_single(contents, true) {
                return Err(EINVAL);
            }
            if sig[index] != b'a' {
                return Err(ENXIO);
            }
            if !starts_with_at(sig, index + 1, contents) {
                return Err(ENXIO);
            }
            let (at, after) = match peek(body, limit, self.rindex, 4, 4) {
                Some(v) => v,
                None => {
                    return Err(EBADMSG);
                },
            };
            if get_u32(body, at, self.big) > ARRAY_MAX_SIZE {
                return Err(EBADMSG);
            }
            if l == 0 {
                return Err(EINVAL);
            }
            let a = match alignment(contents[0]) {
                Some(a) => a,
                None => {
                    return Err(EINVAL);
                },
            };
            let (_, first) = match peek(body, limit, after, a, 0) {
                Some(v) => v,
                None => {
                    return Err(EBADMSG);
                },
            };
            array_at = at;
            self.rindex = first;
            if !in_array {
                self.top.index = index + 1 + l;
            }
        } else if t == b'v' {
            if !is_single(contents, false) {
                return Err(EINVAL);
            }
            if l > 0 && contents[0] == b'{' {
                return Err(EINVAL);
            }
            if sig[index] != b'v' {
                return Err(ENXIO);
            }
            let (start, len, next) = match signature_at(body, limit, self.rindex) {
                Some(v) => v,
                None => {
                    return Err(EBADMSG);
                },
            };
            if !bytes_eq(slice_subrange(body, start, start + len), contents) {
                return Err(ENXIO);
            }
            self.rindex = next;
            if !in_array {
                self.top.index = index + 1;
            }
        } else if t == TYPE_STRUCT || t == TYPE_DICT_ENTRY {
            let (open, close) = if t == TYPE_STRUCT {
                (b'(', b')')
            } else {
                (b'{', b'}')
            };
            if t == TYPE_STRUCT {
                if !is_valid(contents, false) {
                    return Err(EINVAL);
                }
            } else {
                if !is_pair(contents) {
                    return Err(EINVAL);
                }
                if !in_array {
                    return Err(ENXIO);
                }
            }
            if sig[index] != open || !starts_with_at(sig, index + 1, contents) {
                return Err(ENXIO);
            }
            if index + 1 + l >= sig.len() || sig[index + 1 + l] != close {
                return Err(ENXIO);
            }
            match peek(body, limit, self.rindex, 8, 0) {
                Some((_, end)) => {
                    self.rindex = end;
                },
                None => {
                    return Err(EBADMSG);
                },
            }
            if !in_array {
                self.top.index = index + 1 + l + 1;
            }
        } else {
            return Err(EINVAL);
        }
        let inner = Container { enclosing: t, signature: what, index: 0, begin: self.rindex, array_at };
        let mut outer = inner;
        core::mem::swap(&mut self.top, &mut outer);
        self.stack.push(outer);
        Ok(true)
    }

    /// `sd_bus_message_exit_container()`: `EBUSY` unless everything in
    /// the container was read, and for an array unless reading stopped
    /// where the array says it ends.
    // port: src/libsystemd/sd-bus/bus-message.c sd_bus_message_exit_container partial
    pub fn exit_container(&mut self) -> (r: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).same_header(old(self)),
            final(self).error_message == old(self).error_message,
            final(self).rindex == old(self).rindex,
            r.is_ok() ==> final(self).stack.len() + 1 == old(self).stack.len(),
            r.is_err() ==> final(self).stack.len() == old(self).stack.len(),
    {
        if self.stack.len() == 0 {
            return Err(ENXIO);
        }
        if self.top.enclosing != b'a' {
            if self.top.index < self.top.signature.len() {
                return Err(EBUSY);
            }
        } else {
            let l = self.array_len();
            match (self.top.begin as u64).checked_add(l as u64) {
                Some(end) => {
                    if end != self.rindex as u64 {
                        return Err(EBUSY);
                    }
                },
                None => {
                    return Err(EBUSY);
                },
            }
        }
        match self.stack.pop() {
            Some(c) => {
                self.top = c;
            },
            None => {},
        }
        Ok(())
    }

    /// `sd_bus_message_rewind()`: back to the start of the container,
    /// or with `complete` of the message. Whether there is anything to
    /// read there.
    // port: src/libsystemd/sd-bus/bus-message.c sd_bus_message_rewind partial
    pub fn rewind(&mut self, complete: bool) -> (r: bool)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).same_header(old(self)),
            final(self).error_message == old(self).error_message,
            complete ==> final(self).stack.len() == 0 && final(self).rindex == 0,
            !complete ==> final(self).stack.len() == old(self).stack.len(),
    {
        if complete {
            while self.stack.len() > 0
                invariant
                    self.wf(),
                    self.same_header(old(self)),
                    self.error_message == old(self).error_message,
                decreases self.stack.len(),
            {
                match self.stack.pop() {
                    Some(c) => {
                        self.top = c;
                    },
                    None => {},
                }
            }
            self.rindex = 0;
            self.top.index = 0;
        } else {
            self.top.index = 0;
            self.rindex = self.top.begin;
        }
        self.top.signature.len() > 0
    }

    /// `sd_bus_message_skip()`: with `None` the next value whatever it
    /// is, else the values of these types. `Ok(false)` if there was
    /// nothing to skip.
    // port: src/libsystemd/sd-bus/bus-message.c sd_bus_message_skip partial
    pub fn skip(&mut self, types: Option<&[u8]>) -> (r: Result<bool, i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).same_header(old(self)),
            final(self).error_message == old(self).error_message,
            r.is_ok() ==> final(self).stack.len() == old(self).stack.len(),
    {
        match types {
            Some(t) => self.skip_types(t),
            None => {
                if self.end_of_signature() {
                    return Err(ENXIO);
                }
                if self.end_of_array(self.rindex) {
                    return Ok(false);
                }
                let sig = self.top.signature.as_slice();
                let l = match element_length_at(sig, self.top.index, true, 0, 0) {
                    Some(l) => l,
                    None => {
                        return Err(EINVAL);
                    },
                };
                let one = to_vec(slice_subrange(sig, self.top.index, self.top.index + l));
                self.skip_types(one.as_slice())
            },
        }
    }

    fn skip_types(&mut self, types: &[u8]) -> (r: Result<bool, i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).same_header(old(self)),
            final(self).error_message == old(self).error_message,
            r.is_ok() ==> final(self).stack.len() == old(self).stack.len(),
        decreases CONTAINER_DEPTH - old(self).stack.len(),
    {
        let mut i: usize = 0;
        let mut first = true;
        while i < types.len()
            invariant
                i <= types.len(),
                self.wf(),
                self.same_header(old(self)),
                self.error_message == old(self).error_message,
                self.stack.len() == old(self).stack.len(),
            decreases types.len() - i,
        {
            let t = types[i];
            let step: usize;
            if is_basic(t) {
                match self.read_basic(t) {
                    Err(e) => {
                        return Err(e);
                    },
                    Ok(None) => {
                        return Ok(!first);
                    },
                    Ok(Some(_)) => {},
                }
                step = 1;
            } else if t == b'a' {
                let k = match element_length_at(types, i + 1, true, 0, 0) {
                    Some(k) => k,
                    None => {
                        return Err(EINVAL);
                    },
                };
                let s = slice_subrange(types, i + 1, i + 1 + k);
                match self.enter_container(b'a', Some(s)) {
                    Err(e) => {
                        return Err(e);
                    },
                    Ok(false) => {
                        return Ok(!first);
                    },
                    Ok(true) => {},
                }
                loop
                    invariant
                        self.wf(),
                        self.same_header(old(self)),
                        self.error_message == old(self).error_message,
                        self.stack.len() == old(self).stack.len() + 1,
                    decreases self.body_size - self.rindex,
                {
                    let before = self.rindex;
                    match self.skip_types(s) {
                        Err(e) => {
                            return Err(e);
                        },
                        Ok(false) => {
                            break;
                        },
                        Ok(true) => {
                            // Every type takes at least one byte. This
                            // is not proved, so it is checked.
                            if self.rindex <= before {
                                return Err(EBADMSG);
                            }
                        },
                    }
                }
                match self.exit_container() {
                    Err(e) => {
                        return Err(e);
                    },
                    Ok(()) => {},
                }
                step = 1 + k;
            } else if t == b'v' {
                let contents = match self.peek_type() {
                    Err(e) => {
                        return Err(e);
                    },
                    Ok(None) => {
                        return Ok(!first);
                    },
                    Ok(Some((x, c))) => {
                        if x != b'v' {
                            return Err(ENXIO);
                        }
                        match c {
                            Some(c) => c,
                            None => {
                                return Err(EINVAL);
                            },
                        }
                    },
                };
                match self.enter_container(b'v', Some(contents.as_slice())) {
                    Err(e) => {
                        return Err(e);
                    },
                    Ok(false) => {
                        return Ok(!first);
                    },
                    Ok(true) => {},
                }
                match self.skip_types(contents.as_slice()) {
                    Err(e) => {
                        return Err(e);
                    },
                    Ok(_) => {},
                }
                match self.exit_container() {
                    Err(e) => {
                        return Err(e);
                    },
                    Ok(()) => {},
                }
                step = 1;
            } else if t == b'(' || t == b'{' {
                let k = match element_length_at(types, i, true, 0, 0) {
                    Some(k) => k,
                    None => {
                        return Err(EINVAL);
                    },
                };
                if k < 2 {
                    return Err(ERANGE);
                }
                let s = slice_subrange(types, i + 1, i + k - 1);
                let x = if t == b'(' {
                    TYPE_STRUCT
                } else {
                    TYPE_DICT_ENTRY
                };
                match self.enter_container(x, Some(s)) {
                    Err(e) => {
                        return Err(e);
                    },
                    Ok(false) => {
                        return Ok(!first);
                    },
                    Ok(true) => {},
                }
                match self.skip_types(s) {
                    Err(e) => {
                        return Err(e);
                    },
                    Ok(_) => {},
                }
                match self.exit_container() {
                    Err(e) => {
                        return Err(e);
                    },
                    Ok(()) => {},
                }
                step = k;
            } else {
                return Err(EINVAL);
            }
            i += step;
            first = false;
        }
        Ok(!first)
    }

    /// `sd_bus_message_read()` and `sd_bus_message_readv()`: read the
    /// sequence of values that the type string `types` describes, in place
    /// of the variable argument list with [`ReadArgs`] (see there), each
    /// basic value appended to `out`. Returns 1 when the whole type string
    /// was read, 0 for an empty type string, or an `errno`.
    ///
    /// Upstream decodes the `va_list` in one stack frame with a home-grown
    /// stack because the state of a `va_list` is undefined once a function
    /// it was passed to returns. With the arguments in hand there is no
    /// such limit, so this recurses on the complex types, with the depth
    /// bounded as everywhere by the 128 open containers. The calls it makes
    /// on the message, their order and their results are upstream's.
    ///
    /// Upstream's `n_loop <= 1` case, which returns 0 when the very first
    /// value of the whole read is the end of a container, cannot be reached
    /// here or there when the read starts outside an array (where a
    /// `read_basic` or an `enter_container` of a named container never
    /// returns 0); the differential starts every read at the message root.
    // port: src/libsystemd/sd-bus/bus-message.c sd_bus_message_read tested=bus_message_differential
    // port: src/libsystemd/sd-bus/bus-message.c sd_bus_message_readv tested=bus_message_differential
    pub fn readv(&mut self, types: &[u8], args: &mut ReadArgs, out: &mut Vec<Basic>) -> (r: Result<i32, i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).same_header(old(self)),
            final(self).error_message == old(self).error_message,
    {
        if types.len() == 0 {
            return Ok(0);
        }
        match self.read_seq(types, args, out) {
            Ok(()) => Ok(1),
            Err(e) => Err(e),
        }
    }

    /// The body of [`Message::readv`] on one struct-contents signature:
    /// each complete type of `types` read in turn, a container descended
    /// into and left around its contents. A value that is not there (the
    /// end of an array when more was asked for) is `ENXIO`, as upstream
    /// returns after its first loop.
    fn read_seq(&mut self, types: &[u8], args: &mut ReadArgs, out: &mut Vec<Basic>) -> (r: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).same_header(old(self)),
            final(self).error_message == old(self).error_message,
            r.is_ok() ==> final(self).stack.len() == old(self).stack.len(),
        decreases CONTAINER_DEPTH - old(self).stack.len(),
    {
        let mut i: usize = 0;
        while i < types.len()
            invariant
                i <= types.len(),
                self.wf(),
                self.same_header(old(self)),
                self.error_message == old(self).error_message,
                self.stack.len() == old(self).stack.len(),
            decreases types.len() - i,
        {
            let t = types[i];
            let step: usize;
            if is_basic(t) {
                match self.read_basic(t) {
                    Err(e) => {
                        return Err(e);
                    },
                    Ok(None) => {
                        return Err(ENXIO);
                    },
                    Ok(Some(v)) => {
                        out.push(v);
                    },
                }
                step = 1;
            } else if t == b'a' {
                let k = match element_length_at(types, i + 1, true, 0, 0) {
                    Some(k) => k,
                    None => {
                        return Err(EINVAL);
                    },
                };
                let s = slice_subrange(types, i + 1, i + 1 + k);
                let count = match args.next_count() {
                    Ok(c) => c,
                    Err(e) => {
                        return Err(e);
                    },
                };
                match self.enter_container(b'a', Some(s)) {
                    Err(e) => {
                        return Err(e);
                    },
                    Ok(false) => {
                        return Err(ENXIO);
                    },
                    Ok(true) => {},
                }
                let mut j: u32 = 0;
                while j < count
                    invariant
                        self.wf(),
                        self.same_header(old(self)),
                        self.error_message == old(self).error_message,
                        self.stack.len() == old(self).stack.len() + 1,
                    decreases count - j,
                {
                    match self.read_seq(s, args, out) {
                        Err(e) => {
                            return Err(e);
                        },
                        Ok(()) => {},
                    }
                    j = j + 1;
                }
                match self.exit_container() {
                    Err(e) => {
                        return Err(e);
                    },
                    Ok(()) => {},
                }
                step = 1 + k;
            } else if t == b'v' {
                let s = match args.next_variant() {
                    Ok(s) => s,
                    Err(e) => {
                        return Err(e);
                    },
                };
                match self.enter_container(b'v', Some(s.as_slice())) {
                    Err(e) => {
                        return Err(e);
                    },
                    Ok(false) => {
                        return Err(ENXIO);
                    },
                    Ok(true) => {},
                }
                match self.read_seq(s.as_slice(), args, out) {
                    Err(e) => {
                        return Err(e);
                    },
                    Ok(()) => {},
                }
                match self.exit_container() {
                    Err(e) => {
                        return Err(e);
                    },
                    Ok(()) => {},
                }
                step = 1;
            } else if t == b'(' || t == b'{' {
                let k = match element_length_at(types, i, true, 0, 0) {
                    Some(k) => k,
                    None => {
                        return Err(EINVAL);
                    },
                };
                if k < 2 {
                    return Err(ERANGE);
                }
                let s = slice_subrange(types, i + 1, i + k - 1);
                let x = if t == b'(' {
                    TYPE_STRUCT
                } else {
                    TYPE_DICT_ENTRY
                };
                match self.enter_container(x, Some(s)) {
                    Err(e) => {
                        return Err(e);
                    },
                    Ok(false) => {
                        return Err(ENXIO);
                    },
                    Ok(true) => {},
                }
                match self.read_seq(s, args, out) {
                    Err(e) => {
                        return Err(e);
                    },
                    Ok(()) => {},
                }
                match self.exit_container() {
                    Err(e) => {
                        return Err(e);
                    },
                    Ok(()) => {},
                }
                step = k;
            } else {
                return Err(EINVAL);
            }
            i += step;
        }
        Ok(())
    }

    /// `sd_bus_message_read_array()`: a fixed-type array read in one block.
    /// `type` has to be trivial (a fixed-size basic type that needs no
    /// conversion), and the message's byte order has to be the host's, or
    /// the bytes could not be handed out as they are (`EOPNOTSUPP`). Gives
    /// the span of the body the array covers and its size, or `Ok(None)` at
    /// the end of the enclosing array, where upstream returns 0.
    // port: src/libsystemd/sd-bus/bus-message.c sd_bus_message_read_array tested=bus_message_differential
    pub fn read_array(&mut self, t: u8) -> (r: Result<Option<(Span, usize)>, i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).same_header(old(self)),
            final(self).error_message == old(self).error_message,
    {
        if !is_trivial(t) {
            return Err(EINVAL);
        }
        let host_big = cfg!(target_endian = "big");
        if self.big != host_big {
            return Err(EOPNOTSUPP);
        }
        let single = [t];
        match self.enter_container(b'a', Some(single.as_slice())) {
            Err(e) => {
                return Err(e);
            },
            Ok(false) => {
                return Ok(None);
            },
            Ok(true) => {},
        }
        // The container just entered is the array; the check never fails.
        if self.top.enclosing != b'a' {
            return Err(EBADMSG);
        }
        let sz = self.array_len() as usize;
        let a = match alignment(t) {
            Some(a) => a,
            None => {
                return Err(EINVAL);
            },
        };
        if sz == 0 {
            let sp: Span = (self.rindex, 0);
            match self.exit_container() {
                Err(e) => {
                    return Err(e);
                },
                Ok(()) => {},
            }
            return Ok(Some((sp, 0)));
        }
        let body = slice_subrange(self.blob.as_slice(), self.body_start, self.body_start + self.body_size);
        let (at, end) = match peek(body, self.body_size, self.rindex, a, sz) {
            Some(v) => v,
            None => {
                return Err(EBADMSG);
            },
        };
        self.rindex = end;
        let sp: Span = (at, sz);
        match self.exit_container() {
            Err(e) => {
                return Err(e);
            },
            Ok(()) => {},
        }
        Ok(Some((sp, sz)))
    }

    /// `sd_bus_message_read_strv_extend()` and `sd_bus_message_read_strv()`:
    /// an array of strings, object paths or signatures read as a list of
    /// their spans. `ENXIO` unless the next value is such an array.
    /// `Ok(None)` at the end of the enclosing array.
    // port: src/libsystemd/sd-bus/bus-message.c sd_bus_message_read_strv tested=bus_message_differential
    // port: src/libsystemd/sd-bus/bus-message.c sd_bus_message_read_strv_extend tested=bus_message_differential
    pub fn read_strv(&mut self) -> (r: Result<Option<Vec<Span>>, i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).same_header(old(self)),
            final(self).error_message == old(self).error_message,
    {
        let (ty, contents) = match self.peek_type() {
            Err(e) => {
                return Err(e);
            },
            Ok(None) => (0u8, None),
            Ok(Some(v)) => v,
        };
        let elem: u8 = match contents {
            Some(c) => {
                if ty == b'a' && c.len() == 1 && (c[0] == b's' || c[0] == b'o' || c[0] == b'g') {
                    c[0]
                } else {
                    return Err(ENXIO);
                }
            },
            None => {
                return Err(ENXIO);
            },
        };
        match self.enter_container(b'a', None) {
            Err(e) => {
                return Err(e);
            },
            Ok(false) => {
                return Ok(None);
            },
            Ok(true) => {},
        }
        let mut out: Vec<Span> = Vec::new();
        loop
            invariant
                self.wf(),
                self.same_header(old(self)),
                self.error_message == old(self).error_message,
                self.stack.len() == old(self).stack.len() + 1,
            decreases self.body_size - self.rindex,
        {
            match self.read_basic(elem) {
                Err(e) => {
                    return Err(e);
                },
                Ok(None) => {
                    break;
                },
                Ok(Some(Basic::Str(sp))) => {
                    out.push(sp);
                },
                Ok(Some(_)) => {
                    return Err(EBADMSG);
                },
            }
        }
        match self.exit_container() {
            Err(e) => {
                return Err(e);
            },
            Ok(()) => {},
        }
        Ok(Some(out))
    }

    /// `sd_bus_message_verify_type()`: 1 if the next value has this type
    /// and, where given, these contents, 0 if it does not, or an `errno`.
    // port: src/libsystemd/sd-bus/bus-message.c sd_bus_message_verify_type tested=bus_message_differential
    pub fn verify_type(&self, t: u8, contents: Option<&[u8]>) -> (r: Result<i32, i32>)
        requires
            self.wf(),
    {
        if t != 0 && !is_valid_type(t) {
            return Err(EINVAL);
        }
        match contents {
            Some(c) => {
                if !is_valid(c, true) {
                    return Err(EINVAL);
                }
            },
            None => {},
        }
        if t == 0 && contents.is_none() {
            return Err(EINVAL);
        }
        match contents {
            Some(_) => {
                if t != 0 && !is_container(t) {
                    return Err(EINVAL);
                }
            },
            None => {},
        }
        let (tt, cc) = match self.peek_type() {
            Err(e) => {
                return Err(e);
            },
            Ok(None) => {
                return Ok(0);
            },
            Ok(Some(v)) => v,
        };
        if t != 0 && t != tt {
            return Ok(0);
        }
        match contents {
            Some(c) => {
                match cc {
                    Some(cv) => {
                        if !bytes_eq(cv.as_slice(), c) {
                            return Ok(0);
                        }
                    },
                    None => {
                        return Ok(0);
                    },
                }
            },
            None => {},
        }
        Ok(1)
    }

    /// `bus_message_get_arg_skip()`: rewind, then the type and contents of
    /// the `i`th argument, skipping those before it, as long as every
    /// argument up to it is a string kind or an array of one. `ENXIO` at
    /// the first argument that is neither, or past the last.
    // port: src/libsystemd/sd-bus/bus-message.c bus_message_get_arg_skip tested=bus_message_differential
    fn get_arg_skip(&mut self, i: usize) -> (r: Result<(u8, Option<Vec<u8>>), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).same_header(old(self)),
            final(self).error_message == old(self).error_message,
    {
        self.rewind(true);
        let mut j: usize = 0;
        loop
            invariant
                self.wf(),
                self.same_header(old(self)),
                self.error_message == old(self).error_message,
                self.stack.len() == 0,
            decreases self.body_size - self.rindex,
        {
            let (t, c) = match self.peek_type() {
                Err(e) => {
                    return Err(e);
                },
                Ok(None) => {
                    return Err(ENXIO);
                },
                Ok(Some(v)) => v,
            };
            let understood = (t == b's' || t == b'o' || t == b'g') || (t == b'a' && (match &c {
                Some(cv) => cv.len() == 1 && (cv[0] == b's' || cv[0] == b'o' || cv[0] == b'g'),
                None => false,
            }));
            if !understood {
                return Err(ENXIO);
            }
            if j >= i {
                return Ok((t, c));
            }
            let before = self.rindex;
            match self.skip(None) {
                Err(e) => {
                    return Err(e);
                },
                Ok(_) => {},
            }
            // Every argument takes at least one byte; the check is there so
            // the loop is shown to end, as in `skip`.
            if self.rindex <= before {
                return Err(EBADMSG);
            }
            j = j + 1;
        }
    }

    /// `bus_message_get_arg()`: the span of the `i`th argument, which has
    /// to be a string, an object path or a signature.
    // port: src/libsystemd/sd-bus/bus-message.c bus_message_get_arg tested=bus_message_differential
    pub fn get_arg(&mut self, i: usize) -> (r: Result<Option<Span>, i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).same_header(old(self)),
            final(self).error_message == old(self).error_message,
    {
        let (t, _c) = match self.get_arg_skip(i) {
            Ok(v) => v,
            Err(e) => {
                return Err(e);
            },
        };
        if !(t == b's' || t == b'o' || t == b'g') {
            return Err(ENXIO);
        }
        match self.read_basic(t) {
            Ok(Some(Basic::Str(sp))) => Ok(Some(sp)),
            Ok(Some(_)) => Err(EBADMSG),
            Ok(None) => Err(ENXIO),
            Err(e) => Err(e),
        }
    }

    /// `bus_message_get_arg_strv()`: the strings of the `i`th argument,
    /// which has to be an array of strings, object paths or signatures.
    // port: src/libsystemd/sd-bus/bus-message.c bus_message_get_arg_strv tested=bus_message_differential
    pub fn get_arg_strv(&mut self, i: usize) -> (r: Result<Option<Vec<Span>>, i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).same_header(old(self)),
            final(self).error_message == old(self).error_message,
    {
        let (t, c) = match self.get_arg_skip(i) {
            Ok(v) => v,
            Err(e) => {
                return Err(e);
            },
        };
        if t != b'a' {
            return Err(ENXIO);
        }
        match c {
            Some(cv) => {
                if !(cv.len() == 1 && (cv[0] == b's' || cv[0] == b'o' || cv[0] == b'g')) {
                    return Err(ENXIO);
                }
            },
            None => {
                return Err(ENXIO);
            },
        }
        self.read_strv()
    }
}

/// The fixed header and the header fields.
// port: src/libsystemd/sd-bus/bus-message.c message_from_header tested=bus_message_differential
// port: src/libsystemd/sd-bus/bus-message.c message_parse_fields tested=bus_message_differential
fn parse_header(blob: Vec<u8>, n_fds: usize, got_ctrunc: bool) -> (r: Result<Message, i32>)
    ensures
        r matches Ok(m) ==> {
            &&& m.wf()
            &&& m.header_ok()
            &&& m.blob@ == blob@
            &&& m.n_fds == n_fds
            &&& m.rindex == 0
            &&& m.stack.len() == 0
            &&& m.top.enclosing == 0
            &&& m.top.index == 0
            &&& valid_spec(m.top.signature@, true)
            &&& m.error_message.is_none()
        },
{
    let size = blob.len();
    if size < HEADER_SIZE {
        return Err(EBADMSG);
    }
    let data = blob.as_slice();
    let endian = data[0];
    let kind = data[1];
    let flags = data[2];
    let version = data[3];
    if version != 1 && version != 2 {
        return Err(EBADMSG);
    }
    if kind == 0 {
        return Err(EBADMSG);
    }
    if endian != b'l' && endian != b'B' {
        return Err(EBADMSG);
    }
    // Unknown flags are fine.
    let big = endian == b'B';
    let serial = get_u32(data, 8, big);
    if serial == 0 {
        return Err(EBADMSG);
    }
    let body_size = get_u32(data, 4, big) as usize;
    let fields_size = get_u32(data, 12, big) as usize;
    let rest = size - HEADER_SIZE;
    let padded = match align_to(fields_size, 8) {
        Some(v) => v,
        None => {
            return Err(EBADMSG);
        },
    };
    if padded > rest || body_size != rest - padded {
        return Err(EBADMSG);
    }
    let body_start = HEADER_SIZE + padded;
    let fields = slice_subrange(data, HEADER_SIZE, HEADER_SIZE + fields_size);

    let mut path: Option<Span> = None;
    let mut interface: Option<Span> = None;
    let mut member: Option<Span> = None;
    let mut error_name: Option<Span> = None;
    let mut destination: Option<Span> = None;
    let mut sender: Option<Span> = None;
    let mut signature: Option<Vec<u8>> = None;
    let mut reply_serial: u32 = 0;
    let mut unix_fds: Option<u32> = None;
    let mut ri: usize = 0;
    while ri < fields_size
        invariant
            ri <= fields_size,
            fields.len() == fields_size,
            HEADER_SIZE + fields_size <= data.len(),
            fields@ == data@.subrange(HEADER_SIZE as int, HEADER_SIZE + fields_size),
            name_ok(data@, fields_size, path, Kind::ObjectPath),
            name_ok(data@, fields_size, interface, Kind::Interface),
            name_ok(data@, fields_size, member, Kind::Member),
            name_ok(data@, fields_size, error_name, Kind::Interface),
            name_ok(data@, fields_size, destination, Kind::Service),
            name_ok(data@, fields_size, sender, Kind::Service),
            signature matches Some(v) ==> valid_spec(v@, true),
        decreases fields_size - ri,
    {
        // Each field is a struct of a code and a variant: aligned to 8,
        // a byte, a signature, the value.
        let (at, after) = match peek(fields, fields_size, ri, 8, 1) {
            Some(v) => v,
            None => {
                return Err(EBADMSG);
            },
        };
        let code = fields[at];
        let (ss, sl, sn) = match signature_at(fields, fields_size, after) {
            Some(v) => v,
            None => {
                return Err(EBADMSG);
            },
        };
        if code == 0 {
            return Err(EBADMSG);
        } else if code == 1 {
            if path.is_some() || !sig_is(fields, ss, sl, b'o') {
                return Err(EBADMSG);
            }
            match field_string(data, fields, sn, big, Kind::ObjectPath) {
                Ok((sp, n)) => {
                    path = Some(sp);
                    ri = n;
                },
                Err(e) => {
                    return Err(e);
                },
            }
        } else if code == 2 {
            if interface.is_some() || !sig_is(fields, ss, sl, b's') {
                return Err(EBADMSG);
            }
            match field_string(data, fields, sn, big, Kind::Interface) {
                Ok((sp, n)) => {
                    interface = Some(sp);
                    ri = n;
                },
                Err(e) => {
                    return Err(e);
                },
            }
        } else if code == 3 {
            if member.is_some() || !sig_is(fields, ss, sl, b's') {
                return Err(EBADMSG);
            }
            match field_string(data, fields, sn, big, Kind::Member) {
                Ok((sp, n)) => {
                    member = Some(sp);
                    ri = n;
                },
                Err(e) => {
                    return Err(e);
                },
            }
        } else if code == 4 {
            if error_name.is_some() || !sig_is(fields, ss, sl, b's') {
                return Err(EBADMSG);
            }
            match field_string(data, fields, sn, big, Kind::Interface) {
                Ok((sp, n)) => {
                    error_name = Some(sp);
                    ri = n;
                },
                Err(e) => {
                    return Err(e);
                },
            }
        } else if code == 6 {
            if destination.is_some() || !sig_is(fields, ss, sl, b's') {
                return Err(EBADMSG);
            }
            match field_string(data, fields, sn, big, Kind::Service) {
                Ok((sp, n)) => {
                    destination = Some(sp);
                    ri = n;
                },
                Err(e) => {
                    return Err(e);
                },
            }
        } else if code == 7 {
            if sender.is_some() || !sig_is(fields, ss, sl, b's') {
                return Err(EBADMSG);
            }
            match field_string(data, fields, sn, big, Kind::Service) {
                Ok((sp, n)) => {
                    sender = Some(sp);
                    ri = n;
                },
                Err(e) => {
                    return Err(e);
                },
            }
        } else if code == 8 {
            if signature.is_some() || !sig_is(fields, ss, sl, b'g') {
                return Err(EBADMSG);
            }
            match signature_at(fields, fields_size, sn) {
                Some((start, len, n)) => {
                    signature = Some(to_vec(slice_subrange(fields, start, start + len)));
                    ri = n;
                },
                None => {
                    return Err(EBADMSG);
                },
            }
        } else if code == 5 {
            if reply_serial != 0 || !sig_is(fields, ss, sl, b'u') {
                return Err(EBADMSG);
            }
            match field_u32(fields, sn, big) {
                Ok((v, n)) => {
                    if v == 0 {
                        return Err(EBADMSG);
                    }
                    reply_serial = v;
                    ri = n;
                },
                Err(e) => {
                    return Err(e);
                },
            }
        } else if code == 9 {
            if unix_fds.is_some() || !sig_is(fields, ss, sl, b'u') {
                return Err(EBADMSG);
            }
            match field_u32(fields, sn, big) {
                Ok((v, n)) => {
                    unix_fds = Some(v);
                    ri = n;
                },
                Err(e) => {
                    return Err(e);
                },
            }
        } else {
            match skip_fields(fields, sn, big, slice_subrange(fields, ss, ss + sl), 0) {
                Ok(n) => {
                    ri = n;
                },
                Err(e) => {
                    return Err(e);
                },
            }
        }
    }

    // The descriptors that came with the message are those the header
    // declares; fewer only if the kernel said it dropped some.
    let declared = match unix_fds {
        Some(v) => v as usize,
        None => 0,
    };
    if n_fds > declared {
        return Err(EBADMSG);
    }
    if n_fds < declared {
        if !got_ctrunc {
            return Err(EBADMSG);
        }
    } else if got_ctrunc {
        return Err(EBADMSG);
    }
    if kind == SIGNAL {
        if path.is_none() || interface.is_none() || member.is_none() {
            return Err(EBADMSG);
        }
        if reply_serial != 0 {
            return Err(EBADMSG);
        }
    } else if kind == METHOD_CALL {
        if path.is_none() || member.is_none() {
            return Err(EBADMSG);
        }
        if reply_serial != 0 {
            return Err(EBADMSG);
        }
    } else if kind == METHOD_RETURN {
        if reply_serial == 0 {
            return Err(EBADMSG);
        }
    } else if kind == METHOD_ERROR {
        if reply_serial == 0 || error_name.is_none() {
            return Err(EBADMSG);
        }
    }
    // Messages that claim to be local are refused.
    let local_path = [b'/', b'o', b'r', b'g', b'/', b'f', b'r', b'e', b'e', b'd', b'e', b's', b'k', b't', b'o', b'p', b'/', b'D', b'B', b'u', b's', b'/', b'L', b'o', b'c', b'a', b'l'];
    let local_name = [b'o', b'r', b'g', b'.', b'f', b'r', b'e', b'e', b'd', b'e', b's', b'k', b't', b'o', b'p', b'.', b'D', b'B', b'u', b's', b'.', b'L', b'o', b'c', b'a', b'l'];
    if span_is(data, path, local_path.as_slice()) {
        return Err(EBADMSG);
    }
    if span_is(data, interface, local_name.as_slice()) {
        return Err(EBADMSG);
    }
    if span_is(data, sender, local_name.as_slice()) {
        return Err(EBADMSG);
    }
    let has_signature = signature.is_some();
    let root = match signature {
        Some(v) => v,
        None => Vec::new(),
    };
    Ok(
        Message {
            blob,
            big,
            kind,
            flags,
            version,
            serial,
            reply_serial,
            fields_size,
            body_start,
            body_size,
            n_fds,
            path,
            interface,
            member,
            error_name,
            destination,
            sender,
            error_message: None,
            has_signature,
            rindex: 0,
            top: Container { enclosing: 0, signature: root, index: 0, begin: 0, array_at: 0 },
            stack: Vec::new(),
        },
    )
}

/// `bus_message_from_malloc()`: the message in `blob`, which came with
/// `n_fds` file descriptors, and with `got_ctrunc` if the kernel reported
/// that it dropped control data. `EBADMSG` if the header or a header
/// field is not valid.
///
/// As upstream does, this reads the first string of an error message, if
/// there is one, and leaves the read position after it.
// port: src/libsystemd/sd-bus/bus-message.c bus_message_from_malloc tested=bus_message_differential
pub fn parse(blob: Vec<u8>, n_fds: usize, got_ctrunc: bool) -> (r: Result<Message, i32>)
    ensures
        r matches Ok(m) ==> {
            &&& m.wf()
            &&& m.header_ok()
            &&& m.blob@ == blob@
            &&& m.n_fds == n_fds
            &&& m.stack.len() == 0
            &&& valid_spec(m.top.signature@, true)
        },
{
    let mut m = match parse_header(blob, n_fds, got_ctrunc) {
        Ok(m) => m,
        Err(e) => {
            return Err(e);
        },
    };
    if m.kind == METHOD_ERROR {
        // If it cannot be read it is a non-issue.
        match m.read_basic(b's') {
            Ok(Some(Basic::Str(sp))) => {
                m.error_message = Some(sp);
            },
            _ => {},
        }
    }
    Ok(m)
}

} // verus!

// What follows only hands out what the verified code found; none of it
// decides anything.
impl Message {
    /// The body.
    pub fn body_bytes(&self) -> &[u8] {
        self.blob.get(self.body_start..).unwrap_or(&[])
    }

    /// The bytes of a span of the body, as [`Message::read_basic`] and
    /// `error_message` give it.
    pub fn body_span(&self, sp: Span) -> &[u8] {
        self.body_bytes().get(sp.0..sp.0.saturating_add(sp.1)).unwrap_or(&[])
    }

    /// The bytes of a span of the message, as `path`, `interface`,
    /// `member`, `error_name`, `destination` and `sender` are.
    pub fn header_span(&self, sp: Option<Span>) -> Option<&[u8]> {
        let sp = sp?;
        self.blob.get(sp.0..sp.0.saturating_add(sp.1))
    }

    /// How many containers are open.
    pub fn depth(&self) -> usize {
        self.stack.len()
    }

    /// `sd_bus_message_get_signature()`: the signature of the message
    /// with `complete`, else of the container reading is in.
    // port: src/libsystemd/sd-bus/bus-message.c sd_bus_message_get_signature partial
    pub fn signature(&self, complete: bool) -> &[u8] {
        match self.stack.first() {
            Some(root) if complete => &root.signature,
            _ => &self.top.signature,
        }
    }
}

impl core::fmt::Debug for Basic {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Basic::Byte(v) => write!(f, "Byte({v})"),
            Basic::Bool(v) => write!(f, "Bool({v})"),
            Basic::U16(v) => write!(f, "U16({v})"),
            Basic::U32(v) => write!(f, "U32({v})"),
            Basic::U64(v) => write!(f, "U64({v})"),
            Basic::Str(v) => write!(f, "Str({}, {})", v.0, v.1),
            Basic::Fd(v) => write!(f, "Fd({v})"),
        }
    }
}

impl PartialEq for Basic {
    fn eq(&self, other: &Basic) -> bool {
        match (self, other) {
            (Basic::Byte(a), Basic::Byte(b)) => a == b,
            (Basic::Bool(a), Basic::Bool(b)) => a == b,
            (Basic::U16(a), Basic::U16(b)) => a == b,
            (Basic::U32(a), Basic::U32(b)) => a == b,
            (Basic::U64(a), Basic::U64(b)) => a == b,
            (Basic::Str(a), Basic::Str(b)) => a == b,
            (Basic::Fd(a), Basic::Fd(b)) => a == b,
            _ => false,
        }
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::indexing_slicing, clippy::panic)]
mod tests {
    use super::*;

    /// A little-endian method call to path `/a`, member `m`, with this
    /// signature and body.
    fn call(signature: &[u8], body: &[u8]) -> Vec<u8> {
        let mut fields = vec![1, 1, b'o', 0, 2, 0, 0, 0, b'/', b'a', 0, 0, 0, 0, 0, 0];
        fields.extend_from_slice(&[3, 1, b's', 0, 1, 0, 0, 0, b'm', 0, 0, 0, 0, 0, 0, 0]);
        fields.extend_from_slice(&[8, 1, b'g', 0, signature.len() as u8]);
        fields.extend_from_slice(signature);
        fields.push(0);
        let mut m = vec![b'l', 1, 0, 1];
        m.extend_from_slice(&(body.len() as u32).to_le_bytes());
        m.extend_from_slice(&1u32.to_le_bytes());
        m.extend_from_slice(&(fields.len() as u32).to_le_bytes());
        m.extend_from_slice(&fields);
        while m.len() % 8 != 0 {
            m.push(0);
        }
        m.extend_from_slice(body);
        m
    }

    #[test]
    fn a_method_call_is_parsed_and_read() {
        let blob = call(b"sa(yu)v", &[
            1, 0, 0, 0, b'x', 0, 0, 0, // "x"
            16, 0, 0, 0, 0, 0, 0, 0, // 16 bytes of (yu), padded to 8
            7, 0, 0, 0, 1, 0, 0, 0, // (7, 1)
            8, 0, 0, 0, 2, 0, 0, 0, // (8, 2)
            1, b'b', 0, 0, 5, 0, 0, 0, // variant b: true, as 5
        ]);
        let mut m = parse(blob, 0, false).unwrap();
        assert_eq!(m.kind, METHOD_CALL);
        assert_eq!(m.header_span(m.path), Some(&b"/a"[..]));
        assert_eq!(m.header_span(m.member), Some(&b"m"[..]));
        assert_eq!(m.header_span(m.interface), None);
        assert_eq!(m.signature(true), b"sa(yu)v");
        assert_eq!(m.body_start % 8, 0);

        assert_eq!(m.peek_type(), Ok(Some((b's', None))));
        assert_eq!(m.read_basic(b'u'), Err(ENXIO));
        let Ok(Some(Basic::Str(sp))) = m.read_basic(b's') else { panic!() };
        assert_eq!(m.body_span(sp), b"x");
        assert_eq!(m.peek_type(), Ok(Some((b'a', Some(b"(yu)".to_vec())))));
        assert_eq!(m.enter_container(b'a', Some(b"(yu)")), Ok(true));
        for (y, u) in [(7, 1), (8, 2)] {
            assert_eq!(m.enter_container(TYPE_STRUCT, Some(b"yu")), Ok(true));
            assert_eq!(m.exit_container(), Err(EBUSY));
            assert_eq!(m.read_basic(b'y'), Ok(Some(Basic::Byte(y))));
            assert_eq!(m.read_basic(b'u'), Ok(Some(Basic::U32(u))));
            assert_eq!(m.read_basic(b'u'), Err(ENXIO));
            assert_eq!(m.exit_container(), Ok(()));
        }
        assert!(m.at_end(false) && !m.at_end(true));
        assert_eq!(m.enter_container(TYPE_STRUCT, Some(b"yu")), Ok(false));
        assert_eq!(m.read_basic(b'y'), Ok(None));
        assert_eq!(m.exit_container(), Ok(()));
        assert_eq!(m.enter_container(b'v', Some(b"u")), Err(ENXIO));
        assert_eq!(m.enter_container(b'v', None), Ok(true));
        assert_eq!(m.signature(false), b"b");
        assert_eq!(m.read_basic(b'b'), Ok(Some(Basic::Bool(true))));
        assert_eq!(m.exit_container(), Ok(()));
        assert_eq!(m.exit_container(), Err(ENXIO));
        assert!(m.at_end(true));
        assert_eq!(m.read_basic(b'y'), Err(ENXIO));

        assert!(m.rewind(true));
        assert_eq!(m.skip(Some(b"sa(yu)")), Ok(true));
        assert_eq!(m.skip(None), Ok(true));
        assert_eq!(m.skip(None), Err(ENXIO));
        assert_eq!(m.rindex, m.body_size);
    }

    #[test]
    fn what_the_header_has_to_be() {
        let good = call(b"", &[]);
        assert!(parse(good.clone(), 0, false).is_ok());
        assert_eq!(parse(good[..15].to_vec(), 0, false).err(), Some(EBADMSG));
        for (at, value, ok) in [(0, b'B', false), (0, b'x', false), (1, 0, false), (1, 9, true), (2, 0xff, true), (3, 2, true), (3, 3, false), (3, 0, false), (8, 0, false)] {
            let mut blob = good.clone();
            blob[at] = value;
            assert_eq!(parse(blob, 0, false).is_ok(), ok, "byte {at} as {value}");
        }
        // The sizes have to add up to the message.
        let mut blob = good.clone();
        blob.push(0);
        assert_eq!(parse(blob, 0, false).err(), Some(EBADMSG));
        // A method call needs a path and a member; a signal an interface too.
        let mut blob = good.clone();
        blob[1] = SIGNAL;
        assert_eq!(parse(blob, 0, false).err(), Some(EBADMSG));
        // File descriptors that came and are not declared.
        assert_eq!(parse(good.clone(), 1, false).err(), Some(EBADMSG));
        assert_eq!(parse(good, 0, true).err(), Some(EBADMSG));
    }

    #[test]
    fn values_are_checked_when_they_are_read() {
        // Padding that is not zero, a string without its NUL, UTF-8, a path.
        for (signature, body) in [
            (&b"yu"[..], &[1u8, 1, 0, 0, 2, 0, 0, 0][..]),
            (b"s", &[1, 0, 0, 0, b'x', 1]),
            (b"s", &[1, 0, 0, 0, 0xff, 0]),
            (b"s", &[2, 0, 0, 0, b'x', 0]),
            (b"o", &[1, 0, 0, 0, b'x', 0]),
            (b"g", &[1, b'a', 0]),
            (b"h", &[0, 0, 0, 0]),
            (b"ay", &[1, 0, 0, 4, 0]),
            (b"v", &[2, b'y', b'y', 0, 1, 1]),
        ] {
            let mut m = parse(call(signature, body), 0, false).unwrap();
            assert!(matches!(m.skip(Some(signature)), Err(EBADMSG) | Err(EINVAL)), "{:?}", core::str::from_utf8(signature));
        }
        // An array whose elements run past its length is read, and
        // cannot be left.
        let mut m = parse(call(b"au", &[2, 0, 0, 0, 7, 0, 0, 0]), 0, false).unwrap();
        assert_eq!(m.enter_container(b'a', Some(b"u")), Ok(true));
        assert_eq!(m.read_basic(b'u'), Ok(Some(Basic::U32(7))));
        assert_eq!(m.read_basic(b'u'), Ok(None));
        assert_eq!(m.exit_container(), Err(EBUSY));
    }

    #[test]
    fn at_most_128_containers() {
        // Variants in variants: v holding v holding ... holding y.
        let mut body = Vec::new();
        for _ in 0..130 {
            body.extend_from_slice(&[1, b'v', 0]);
        }
        body.extend_from_slice(&[1, b'y', 0, 9]);
        let mut m = parse(call(b"v", &body), 0, false).unwrap();
        for _ in 0..CONTAINER_DEPTH {
            assert_eq!(m.enter_container(b'v', Some(b"v")), Ok(true));
        }
        assert_eq!(m.enter_container(b'v', Some(b"v")), Err(EBADMSG));
        assert_eq!(m.depth(), CONTAINER_DEPTH);
        assert!(m.rewind(true));
        assert_eq!(m.skip(None), Err(EBADMSG));
    }

    #[test]
    fn read_by_a_type_string() {
        let blob = call(b"sa(yu)v", &[
            1, 0, 0, 0, b'x', 0, 0, 0, // "x"
            16, 0, 0, 0, 0, 0, 0, 0, // 16 bytes of (yu), padded to 8
            7, 0, 0, 0, 1, 0, 0, 0, // (7, 1)
            8, 0, 0, 0, 2, 0, 0, 0, // (8, 2)
            1, b'b', 0, 0, 5, 0, 0, 0, // variant b: true, as 5
        ]);
        let mut m = parse(blob, 0, false).unwrap();
        // The whole message, read by its own signature.
        let mut args = ReadArgs::new(vec![2], vec![b"b".to_vec()]);
        let mut out = Vec::new();
        assert_eq!(m.readv(b"sa(yu)v", &mut args, &mut out), Ok(1));
        assert_eq!(out.len(), 6);
        let Basic::Str(sp) = out[0] else { panic!() };
        assert_eq!(m.body_span(sp), b"x");
        assert_eq!(out[1..], [Basic::Byte(7), Basic::U32(1), Basic::Byte(8), Basic::U32(2), Basic::Bool(true)]);

        // An empty type string reads nothing and returns 0.
        m.rewind(true);
        let mut args = ReadArgs::new(vec![], vec![]);
        let mut out = Vec::new();
        assert_eq!(m.readv(b"", &mut args, &mut out), Ok(0));
        assert!(out.is_empty());

        // Asking for one array element where two are present leaves the
        // array unread and fails to leave it, as upstream does.
        m.rewind(true);
        let mut args = ReadArgs::new(vec![1], vec![]);
        let mut out = Vec::new();
        assert_eq!(m.readv(b"sa(yu)", &mut args, &mut out), Err(EBUSY));

        // verify_type at the start.
        m.rewind(true);
        assert_eq!(m.verify_type(b's', None), Ok(1));
        assert_eq!(m.verify_type(b'u', None), Ok(0));
        assert_eq!(m.verify_type(b'a', Some(b"(yu)")), Ok(0)); // an array is not next, the s is
    }

    #[test]
    fn read_an_array_and_strings() {
        // A fixed-type array read as a block.
        let mut m = parse(call(b"au", &[8, 0, 0, 0, 7, 0, 0, 0, 42, 0, 0, 0]), 0, false).unwrap();
        let Ok(Some((sp, sz))) = m.read_array(b'u') else { panic!() };
        assert_eq!(sz, 8);
        assert_eq!(m.body_span(sp), &[7, 0, 0, 0, 42, 0, 0, 0]);
        assert!(m.at_end(true));

        // An array of strings as a list, and the first argument by index.
        let mut m = parse(call(b"as", &[
            14, 0, 0, 0, // 14 bytes
            1, 0, 0, 0, b'a', 0, 0, 0, // "a"
            1, 0, 0, 0, b'b', 0, // "b"
        ]), 0, false).unwrap();
        assert_eq!(m.verify_type(b'a', Some(b"s")), Ok(1));
        let Ok(Some(v)) = m.read_strv() else { panic!() };
        assert_eq!(v.iter().map(|sp| m.body_span(*sp).to_vec()).collect::<Vec<_>>(), [b"a".to_vec(), b"b".to_vec()]);
        let Ok(Some(v)) = m.get_arg_strv(0) else { panic!() };
        assert_eq!(v.len(), 2);
        assert_eq!(m.get_arg(0), Err(ENXIO)); // the first argument is an array, not a string
    }

    #[test]
    fn an_error_message_is_read_while_parsing() {
        let mut fields = vec![5, 1, b'u', 0, 7, 0, 0, 0];
        fields.extend_from_slice(&[4, 1, b's', 0, 3, 0, 0, 0, b'a', b'.', b'b', 0, 0, 0, 0, 0]);
        fields.extend_from_slice(&[8, 1, b'g', 0, 1, b's', 0]);
        let body = [2, 0, 0, 0, b'n', b'o', 0];
        let mut blob = vec![b'l', METHOD_ERROR, 0, 1, body.len() as u8, 0, 0, 0, 1, 0, 0, 0, fields.len() as u8, 0, 0, 0];
        blob.extend_from_slice(&fields);
        blob.push(0);
        blob.extend_from_slice(&body);
        let mut m = parse(blob, 0, false).unwrap();
        assert_eq!(m.reply_serial, 7);
        assert_eq!(m.header_span(m.error_name), Some(&b"a.b"[..]));
        assert_eq!(m.error_message.map(|sp| m.body_span(sp).to_vec()), Some(b"no".to_vec()));
        // The read position stays after it.
        assert!(m.at_end(true));
        assert!(m.rewind(true));
        assert!(!m.at_end(true));
    }
}
