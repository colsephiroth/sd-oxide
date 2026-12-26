// SPDX-License-Identifier: LGPL-2.1-or-later
//! Building a D-Bus message: the builder of systemd v263's
//! `src/libsystemd/sd-bus/bus-message.c`, as functions of the bytes it
//! lays out. The counterpart of [`crate::bus_message`], which parses and
//! reads; what this builds, that parses, and the values read back are the
//! ones put in.
//!
//! A [`Builder`] is made with one of [`Builder::new_method_call`],
//! [`Builder::new_method_return`], [`Builder::new_method_error`],
//! [`Builder::new_signal`] and [`Builder::new_signal_to`], which set the
//! header fields each message type carries (`sd_bus_message_new_*`). Then
//! [`Builder::append_basic`] writes a value of a basic type into the body,
//! [`Builder::open_container`] and [`Builder::close_container`] an array,
//! struct, variant or dict entry around values,
//! [`Builder::append_array`] a block of fixed-size values as an array, and
//! [`Builder::append_strv`] an array of strings. [`Builder::seal`] writes
//! the signature field and fixes the sizes, and [`Builder::into_blob`]
//! hands out the bytes, which are what the wire carries: 16-byte header,
//! the header fields padded to 8 bytes, then the body.
//!
//! The bytes are native-endian (little-endian here, as upstream uses
//! `BUS_NATIVE_ENDIAN` for a message it builds). The body of a message
//! this builds has one contiguous run of bytes; upstream keeps it in
//! parts with zero-fill padding parts, but `bus_message_get_blob()`
//! concatenates them to the same bytes.
//!
//! The code sits in `verus!` and is checked by [Verus]. Verus proves, for
//! every sequence of calls:
//!
//! - nothing here panics: every index into the buffers is in bounds, no
//!   length or offset arithmetic overflows, and the recursion-free loops
//!   end; a body or header-fields section that would pass `UINT32_MAX` is
//!   refused (`-ENOMEM`, upstream's "poisoned");
//! - the invariant [`Builder::wf`] holds through every call: at most 128
//!   containers are open, each array's 4-byte length and its first element
//!   lie inside the body, and neither the body nor the header fields
//!   exceed `UINT32_MAX`.
//!
//! What follows v263 and not the D-Bus specification is the same as for the
//! reader; see [`crate::bus_message`]. This builder is partial: it writes
//! native-endian messages without file descriptors; the errno-formatting
//! constructors, `bus_message_remarshal()`, the file-descriptor type and
//! the memfd and iovec array paths are not here.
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
    clippy::vec_init_then_push,
    clippy::manual_unwrap_or_default
)]

use sd_verified::bus_names::{interface_name_is_valid, member_name_is_valid, object_path_is_valid, service_name_is_valid};
use sd_verified::bus_signature::{alignment, is_pair, is_single, is_valid, size};
use sd_verified::bus_wire::{align_to, pad_to, push_u16, push_u32, push_u64};
#[cfg(verus_keep_ghost)]
use sd_verified::bus_wire::is_align;
use sd_verified::bytes::{append, range_eq, to_vec};
use sd_verified::utf8::utf8_valid;
use vstd::prelude::*;

verus! {

pub const EPERM: i32 = 1;

pub const ENXIO: i32 = 6;

pub const ENOMEM: i32 = 12;

pub const EINVAL: i32 = 22;

pub const EBADMSG: i32 = 74;

pub const EOPNOTSUPP: i32 = 95;

/// `sizeof(BusMessageHeader)`.
pub const HEADER_SIZE: usize = 16;

/// `BUS_CONTAINER_DEPTH`.
pub const CONTAINER_DEPTH: usize = 128;

/// The largest a body or the header fields may be: `UINT32_MAX`.
pub const U32_MAX: usize = 0xffff_ffff;

pub const METHOD_CALL: u8 = 1;

pub const METHOD_RETURN: u8 = 2;

pub const METHOD_ERROR: u8 = 3;

pub const SIGNAL: u8 = 4;

/// `SD_BUS_TYPE_STRUCT`.
pub const TYPE_STRUCT: u8 = b'r';

/// `SD_BUS_TYPE_DICT_ENTRY`.
pub const TYPE_DICT_ENTRY: u8 = b'e';

pub const TYPE_ARRAY: u8 = b'a';

pub const TYPE_VARIANT: u8 = b'v';

/// `BUS_MESSAGE_NO_REPLY_EXPECTED`.
pub const NO_REPLY_EXPECTED: u8 = 1;

/// A value handed to [`Builder::append_basic`]. For a number it is the
/// bits (a boolean is 0 or not 0, a double its bit pattern); for a string,
/// object path or signature the bytes without their NUL.
pub enum Arg<'a> {
    Num(u64),
    Str(&'a [u8]),
}

/// A container being built: the top level (`enclosing` 0, with the
/// signature grown as values are appended) or one opened with
/// [`Builder::open_container`] (with the contents as its signature,
/// walked by `index`).
pub struct BuildContainer {
    /// 0 for the top level, `a`, `v`, `r` or `e`.
    pub enclosing: u8,
    pub signature: Vec<u8>,
    /// How far in `signature` building is. Stays 0 in an array.
    pub index: usize,
    /// For an array: where in the body its 4-byte length is.
    pub array_at: usize,
    /// For an array: where in the body its first element begins.
    pub element_start: usize,
}

/// A message under construction.
pub struct Builder {
    pub kind: u8,
    pub flags: u8,
    pub version: u8,
    /// The serial, set at [`Builder::seal`].
    pub serial: u32,
    /// The header fields, 8-byte aligned field by field; without the
    /// final padding up to the body.
    pub fields: Vec<u8>,
    /// The body.
    pub body: Vec<u8>,
    /// The open containers, the top level first; never empty.
    pub cont: Vec<BuildContainer>,
    pub sealed: bool,
}

impl Builder {
    /// At most 128 containers are open; each array's length word and its
    /// first element lie in the body; the body and the header fields fit
    /// in a `u32`.
    pub open spec fn wf(&self) -> bool {
        &&& self.cont.len() >= 1
        &&& self.cont.len() <= CONTAINER_DEPTH
        &&& self.body.len() <= U32_MAX
        &&& self.fields.len() <= U32_MAX
        &&& forall|i: int|
            0 <= i < self.cont.len() ==> (#[trigger] self.cont[i].enclosing == b'a' ==> self.cont[i].array_at + 4
                <= self.body.len() && self.cont[i].element_start <= self.body.len())
    }

    /// `sd_bus_message_new()`: an empty message of this type, little
    /// endian, version 1, with the top-level container open.
    // port: src/libsystemd/sd-bus/bus-message.c sd_bus_message_new partial
    fn new(kind: u8, flags: u8) -> (r: Builder)
        ensures
            r.wf(),
            r.cont.len() == 1,
            r.kind == kind,
            !r.sealed,
    {
        let mut cont = Vec::new();
        cont.push(BuildContainer { enclosing: 0, signature: Vec::new(), index: 0, array_at: 0, element_start: 0 });
        Builder { kind, flags, version: 1, serial: 0, fields: Vec::new(), body: Vec::new(), cont, sealed: false }
    }

    /// Pads the header fields to 8 bytes before a field, returning its
    /// start, unless the fields would pass `UINT32_MAX`.
    fn fields_align(&mut self, add: usize) -> (r: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).cont@ == old(self).cont@,
            final(self).body@ == old(self).body@,
            final(self).kind == old(self).kind,
            final(self).sealed == old(self).sealed,
            r.is_ok() ==> final(self).fields.len() % 8 == 0 && final(self).fields.len() + add <= U32_MAX,
    {
        let base = match align_to(self.fields.len(), 8) {
            Some(v) => v,
            None => {
                return Err(ENOMEM);
            },
        };
        // `base + add` and `16 + base + add` must stay within a u32.
        if base > U32_MAX || add > U32_MAX - base {
            return Err(ENOMEM);
        }
        pad_to(&mut self.fields, 8);
        Ok(())
    }

    /// `message_append_field_string()`: the field `h`, a variant of type
    /// `t` (`s` or `o`) holding `s`.
    // port: src/libsystemd/sd-bus/bus-message.c message_append_field_string partial
    fn append_field_string(&mut self, h: u8, t: u8, s: &[u8]) -> (r: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).cont@ == old(self).cont@,
            final(self).body@ == old(self).body@,
            final(self).kind == old(self).kind,
            final(self).sealed == old(self).sealed,
    {
        if s.len() > U32_MAX {
            return Err(EINVAL);
        }
        // id byte + sig(1+1+1) + 4-byte length + string + NUL.
        let add = match s.len().checked_add(9) {
            Some(v) => v,
            None => {
                return Err(EINVAL);
            },
        };
        match self.fields_align(add) {
            Ok(()) => {},
            Err(e) => {
                return Err(e);
            },
        }
        self.fields.push(h);
        self.fields.push(1);
        self.fields.push(t);
        self.fields.push(0);
        push_u32(&mut self.fields, s.len() as u32, false);
        append(&mut self.fields, s);
        self.fields.push(0);
        Ok(())
    }

    /// `message_append_field_signature()`: the field `h`, a variant of a
    /// signature holding `s`.
    // port: src/libsystemd/sd-bus/bus-message.c message_append_field_signature partial
    fn append_field_signature(&mut self, h: u8, s: &[u8]) -> (r: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).cont@ == old(self).cont@,
            final(self).body@ == old(self).body@,
            final(self).kind == old(self).kind,
            final(self).sealed == old(self).sealed,
    {
        if s.len() > 255 {
            return Err(EINVAL);
        }
        // id byte + sig(1+1+1) + 1-byte length + signature + NUL.
        let add = s.len() + 6;
        match self.fields_align(add) {
            Ok(()) => {},
            Err(e) => {
                return Err(e);
            },
        }
        self.fields.push(h);
        self.fields.push(1);
        self.fields.push(b'g');
        self.fields.push(0);
        self.fields.push(s.len() as u8);
        append(&mut self.fields, s);
        self.fields.push(0);
        Ok(())
    }

    /// `message_append_field_uint32()`: the field `h`, a variant of a
    /// `u` holding `x`.
    // port: src/libsystemd/sd-bus/bus-message.c message_append_field_uint32 tested=bus_message_differential
    // port: src/libsystemd/sd-bus/bus-message.c message_append_reply_cookie partial
    fn append_field_uint32(&mut self, h: u8, x: u32) -> (r: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).cont@ == old(self).cont@,
            final(self).body@ == old(self).body@,
            final(self).kind == old(self).kind,
            final(self).sealed == old(self).sealed,
    {
        match self.fields_align(8) {
            Ok(()) => {},
            Err(e) => {
                return Err(e);
            },
        }
        self.fields.push(h);
        self.fields.push(1);
        self.fields.push(b'u');
        self.fields.push(0);
        push_u32(&mut self.fields, x, false);
        Ok(())
    }

    /// `message_extend_body()` for a flat body: pads to `align` and
    /// refuses to grow past `UINT32_MAX`. The caller then appends exactly
    /// `sz` bytes. The array lengths are not updated here; they are set
    /// from the body when the array closes.
    fn body_align(&mut self, align: usize, sz: usize) -> (r: Result<(), i32>)
        requires
            old(self).wf(),
            is_align(align),
        ensures
            final(self).wf(),
            final(self).cont@ == old(self).cont@,
            final(self).fields@ == old(self).fields@,
            final(self).kind == old(self).kind,
            final(self).sealed == old(self).sealed,
            final(self).body.len() >= old(self).body.len(),
            final(self).body@.subrange(0, old(self).body.len() as int) == old(self).body@,
            r.is_ok() ==> final(self).body.len() % align == 0 && final(self).body.len() + sz <= U32_MAX,
    {
        let base = match align_to(self.body.len(), align) {
            Some(v) => v,
            None => {
                return Err(ENOMEM);
            },
        };
        if base > U32_MAX || sz > U32_MAX - base {
            return Err(ENOMEM);
        }
        let ghost before = self.body@;
        pad_to(&mut self.body, align);
        assert(self.body@.subrange(0, before.len() as int) =~= before);
        Ok(())
    }

    /// The last (innermost) open container's index into `cont`.
    fn last(&self) -> (r: usize)
        requires
            self.wf(),
        ensures
            r < self.cont.len(),
            r == self.cont.len() - 1,
    {
        self.cont.len() - 1
    }

    /// `message_append_basic()`: a value of a basic type. The signature of
    /// the enclosing container is verified, or at the top level grown.
    // port: src/libsystemd/sd-bus/bus-message.c message_append_basic partial
    // port: src/libsystemd/sd-bus/bus-message.c sd_bus_message_append_basic partial
    pub fn append_basic(&mut self, t: u8, v: Arg) -> (r: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).kind == old(self).kind,
            final(self).sealed == old(self).sealed,
            final(self).cont.len() == old(self).cont.len(),
    {
        if self.sealed {
            return Err(EPERM);
        }
        // The type and the enclosing container's signature.
        let li = self.last();
        let in_array = self.cont[li].enclosing == b'a';
        if self.cont[li].index < self.cont[li].signature.len() {
            if self.cont[li].signature[self.cont[li].index] != t {
                return Err(ENXIO);
            }
        } else {
            if self.cont[li].enclosing != 0 {
                return Err(ENXIO);
            }
            self.cont[li].signature.push(t);
        }
        // The alignment, size and bytes of the value.
        match v {
            Arg::Str(s) => {
                if t == b's' {
                    if !utf8_valid(s) {
                        return Err(EINVAL);
                    }
                    let sz = match s.len().checked_add(5) {
                        Some(v) => v,
                        None => {
                            return Err(EINVAL);
                        },
                    };
                    if sz > U32_MAX {
                        return Err(EINVAL);
                    }
                    match self.body_align(4, sz) {
                        Ok(()) => {},
                        Err(e) => {
                            return Err(e);
                        },
                    }
                    push_u32(&mut self.body, s.len() as u32, false);
                    append(&mut self.body, s);
                    self.body.push(0);
                } else if t == b'o' {
                    if !object_path_is_valid(s) {
                        return Err(EINVAL);
                    }
                    let sz = match s.len().checked_add(5) {
                        Some(v) => v,
                        None => {
                            return Err(EINVAL);
                        },
                    };
                    if sz > U32_MAX {
                        return Err(EINVAL);
                    }
                    match self.body_align(4, sz) {
                        Ok(()) => {},
                        Err(e) => {
                            return Err(e);
                        },
                    }
                    push_u32(&mut self.body, s.len() as u32, false);
                    append(&mut self.body, s);
                    self.body.push(0);
                } else if t == b'g' {
                    if !is_valid(s, true) {
                        return Err(EINVAL);
                    }
                    if s.len() > 255 {
                        return Err(EINVAL);
                    }
                    match self.body_align(1, s.len() + 2) {
                        Ok(()) => {},
                        Err(e) => {
                            return Err(e);
                        },
                    }
                    self.body.push(s.len() as u8);
                    append(&mut self.body, s);
                    self.body.push(0);
                } else {
                    return Err(EINVAL);
                }
            },
            Arg::Num(n) => {
                if t == b'y' {
                    match self.body_align(1, 1) {
                        Ok(()) => {},
                        Err(e) => {
                            return Err(e);
                        },
                    }
                    self.body.push((n & 0xff) as u8);
                } else if t == b'b' {
                    match self.body_align(4, 4) {
                        Ok(()) => {},
                        Err(e) => {
                            return Err(e);
                        },
                    }
                    push_u32(&mut self.body, if n != 0 {
                        1
                    } else {
                        0
                    }, false);
                } else if t == b'n' || t == b'q' {
                    match self.body_align(2, 2) {
                        Ok(()) => {},
                        Err(e) => {
                            return Err(e);
                        },
                    }
                    push_u16(&mut self.body, (n & 0xffff) as u16, false);
                } else if t == b'i' || t == b'u' {
                    match self.body_align(4, 4) {
                        Ok(()) => {},
                        Err(e) => {
                            return Err(e);
                        },
                    }
                    push_u32(&mut self.body, (n & 0xffff_ffff) as u32, false);
                } else if t == b'x' || t == b't' || t == b'd' {
                    match self.body_align(8, 8) {
                        Ok(()) => {},
                        Err(e) => {
                            return Err(e);
                        },
                    }
                    push_u64(&mut self.body, n, false);
                } else {
                    // `h` (a file descriptor) and any invalid type.
                    return Err(EINVAL);
                }
            },
        }
        if !in_array {
            let li = self.last();
            match self.cont[li].index.checked_add(1) {
                Some(v) => {
                    self.cont[li].index = v;
                },
                None => {
                    return Err(ENOMEM);
                },
            }
        }
        Ok(())
    }

    /// Whether `contents` sits at `at` in `sig`.
    fn starts_with_at(sig: &[u8], at: usize, contents: &[u8]) -> (r: bool)
        ensures
            r ==> at + contents.len() <= sig.len(),
    {
        if at > sig.len() || contents.len() > sig.len() - at {
            return false;
        }
        range_eq(sig, at, contents, 0, contents.len())
    }

    /// `sd_bus_message_open_container()`: an array (`a`), variant (`v`),
    /// struct (`r`) or dict entry (`e`) holding `contents`.
    // port: src/libsystemd/sd-bus/bus-message.c sd_bus_message_open_container partial
    // port: src/libsystemd/sd-bus/bus-message.c bus_message_open_array partial
    // port: src/libsystemd/sd-bus/bus-message.c bus_message_open_variant partial
    // port: src/libsystemd/sd-bus/bus-message.c bus_message_open_struct partial
    // port: src/libsystemd/sd-bus/bus-message.c bus_message_open_dict_entry partial
    pub fn open_container(&mut self, t: u8, contents: &[u8]) -> (r: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).kind == old(self).kind,
            r.is_ok() ==> final(self).cont.len() == old(self).cont.len() + 1,
            r.is_err() ==> final(self).cont.len() == old(self).cont.len(),
    {
        if self.sealed {
            return Err(EPERM);
        }
        if self.cont.len() >= CONTAINER_DEPTH {
            return Err(ENOMEM);
        }
        let li = self.last();
        let in_array = self.cont[li].enclosing == b'a';
        let l = contents.len();
        let mut array_at: usize = 0;
        let mut element_start: usize = 0;
        // Verify or grow the enclosing signature, and lay out the body.
        if t == TYPE_ARRAY {
            if !is_single(contents, true) {
                return Err(EINVAL);
            }
            if l == 0 {
                return Err(EINVAL);
            }
            if self.cont[li].index < self.cont[li].signature.len() {
                if self.cont[li].signature[self.cont[li].index] != b'a' {
                    return Err(ENXIO);
                }
                if !Self::starts_with_at(self.cont[li].signature.as_slice(), self.cont[li].index + 1, contents) {
                    return Err(ENXIO);
                }
            } else {
                if self.cont[li].enclosing != 0 {
                    return Err(ENXIO);
                }
                self.cont[li].signature.push(b'a');
                append(&mut self.cont[li].signature, contents);
            }
            let a = match alignment(contents[0]) {
                Some(a) => a,
                None => {
                    return Err(EINVAL);
                },
            };
            // The 4-byte length, then padding to the element alignment.
            match self.body_align(4, 4) {
                Ok(()) => {},
                Err(e) => {
                    return Err(e);
                },
            }
            array_at = self.body.len();
            push_u32(&mut self.body, 0, false);
            match self.body_align(a, 0) {
                Ok(()) => {},
                Err(e) => {
                    return Err(e);
                },
            }
            element_start = self.body.len();
        } else if t == TYPE_VARIANT {
            if !is_single(contents, false) {
                return Err(EINVAL);
            }
            if l > 0 && contents[0] == b'{' {
                return Err(EINVAL);
            }
            if self.cont[li].index < self.cont[li].signature.len() {
                if self.cont[li].signature[self.cont[li].index] != b'v' {
                    return Err(ENXIO);
                }
            } else {
                if self.cont[li].enclosing != 0 {
                    return Err(ENXIO);
                }
                self.cont[li].signature.push(b'v');
            }
            // A length byte, the signature and a NUL.
            if l > 255 {
                return Err(EINVAL);
            }
            match self.body_align(1, l + 2) {
                Ok(()) => {},
                Err(e) => {
                    return Err(e);
                },
            }
            self.body.push(l as u8);
            append(&mut self.body, contents);
            self.body.push(0);
        } else if t == TYPE_STRUCT || t == TYPE_DICT_ENTRY {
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
            let (open, close) = if t == TYPE_STRUCT {
                (b'(', b')')
            } else {
                (b'{', b'}')
            };
            if self.cont[li].index < self.cont[li].signature.len() {
                if self.cont[li].signature[self.cont[li].index] != open {
                    return Err(ENXIO);
                }
                if !Self::starts_with_at(self.cont[li].signature.as_slice(), self.cont[li].index + 1, contents) {
                    return Err(ENXIO);
                }
                if self.cont[li].index + 1 + l >= self.cont[li].signature.len() || self.cont[li].signature[self.cont[li].index
                    + 1 + l] != close {
                    return Err(ENXIO);
                }
            } else {
                if self.cont[li].enclosing != 0 {
                    return Err(ENXIO);
                }
                self.cont[li].signature.push(open);
                append(&mut self.cont[li].signature, contents);
                self.cont[li].signature.push(close);
            }
            match self.body_align(8, 0) {
                Ok(()) => {},
                Err(e) => {
                    return Err(e);
                },
            }
        } else {
            return Err(EINVAL);
        }
        // Advance the enclosing signature, unless it is an array.
        if !in_array {
            let li = self.last();
            let step = if t == TYPE_ARRAY {
                match 1usize.checked_add(l) {
                    Some(v) => v,
                    None => {
                        return Err(ENOMEM);
                    },
                }
            } else if t == TYPE_VARIANT {
                1
            } else {
                match 2usize.checked_add(l) {
                    Some(v) => v,
                    None => {
                        return Err(ENOMEM);
                    },
                }
            };
            match self.cont[li].index.checked_add(step) {
                Some(v) => {
                    self.cont[li].index = v;
                },
                None => {
                    return Err(ENOMEM);
                },
            }
        }
        let inner = BuildContainer {
            enclosing: t,
            signature: to_vec(contents),
            index: 0,
            array_at,
            element_start,
        };
        self.cont.push(inner);
        Ok(())
    }

    /// `sd_bus_message_close_container()`: the innermost container. For an
    /// array its declared length is written from the body.
    // port: src/libsystemd/sd-bus/bus-message.c sd_bus_message_close_container partial
    pub fn close_container(&mut self) -> (r: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).kind == old(self).kind,
            r.is_ok() ==> final(self).cont.len() + 1 == old(self).cont.len(),
            r.is_err() ==> final(self).cont.len() == old(self).cont.len(),
    {
        if self.sealed {
            return Err(EPERM);
        }
        if self.cont.len() <= 1 {
            return Err(EINVAL);
        }
        let li = self.last();
        if self.cont[li].enclosing != b'a' {
            if self.cont[li].index < self.cont[li].signature.len() {
                return Err(EINVAL);
            }
        } else {
            // The array's length is the bytes of its elements.
            let at = self.cont[li].array_at;
            let start = self.cont[li].element_start;
            // `wf` gives `at + 4 <= body.len()` and `start <= body.len()`.
            let len = self.body.len() - start;
            if len > U32_MAX {
                return Err(ENOMEM);
            }
            set_u32_at(&mut self.body, at, len as u32);
        }
        let _popped = self.cont.pop();
        Ok(())
    }

    /// `sd_bus_message_append_array()`: a block of fixed-size trivial
    /// values (`y`, `n`, `q`, `i`, `u`, `x`, `t`, `d`), already laid out
    /// in `data`, as an array. `data` must be whole elements.
    // port: src/libsystemd/sd-bus/bus-message.c sd_bus_message_append_array partial
    // port: src/libsystemd/sd-bus/bus-message.c sd_bus_message_append_array_space partial
    pub fn append_array(&mut self, t: u8, data: &[u8]) -> (r: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).kind == old(self).kind,
    {
        if self.sealed {
            return Err(EPERM);
        }
        // Trivial types but not boolean.
        let k = match size(t) {
            Some(k) => k,
            None => {
                return Err(EINVAL);
            },
        };
        if t == b'b' || t == b's' || t == b'o' || t == b'g' || t == b'h' || t == b'v' {
            return Err(EINVAL);
        }
        if k == 0 || data.len() % k != 0 {
            return Err(EINVAL);
        }
        let one = [t];
        match self.open_container(TYPE_ARRAY, one.as_slice()) {
            Ok(()) => {},
            Err(e) => {
                return Err(e);
            },
        }
        let a = match alignment(t) {
            Some(a) => a,
            None => {
                return Err(EINVAL);
            },
        };
        match self.body_align(a, data.len()) {
            Ok(()) => {},
            Err(e) => {
                // A container is open; leave it so and report.
                return Err(e);
            },
        }
        append(&mut self.body, data);
        self.close_container()
    }

    /// `sd_bus_message_append_strv()`: an array of strings.
    // port: src/libsystemd/sd-bus/bus-message.c sd_bus_message_append_strv partial
    pub fn append_strv(&mut self, list: &[Vec<u8>]) -> (r: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).kind == old(self).kind,
    {
        if self.sealed {
            return Err(EPERM);
        }
        let s = [b's'];
        match self.open_container(TYPE_ARRAY, s.as_slice()) {
            Ok(()) => {},
            Err(e) => {
                return Err(e);
            },
        }
        let mut i: usize = 0;
        while i < list.len()
            invariant
                self.wf(),
                self.kind == old(self).kind,
                i <= list.len(),
            decreases list.len() - i,
        {
            match self.append_basic(b's', Arg::Str(list[i].as_slice())) {
                Ok(()) => {},
                Err(e) => {
                    return Err(e);
                },
            }
            i += 1;
        }
        self.close_container()
    }

    /// `sd_bus_message_seal()`: write the signature field (and, with file
    /// descriptors, the count — none here), then set the serial. No
    /// container may be open.
    // port: src/libsystemd/sd-bus/bus-message.c sd_bus_message_seal partial
    // port: src/libsystemd/sd-bus/bus-message.c bus_message_close_header partial
    pub fn seal(&mut self, cookie: u32) -> (r: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).kind == old(self).kind,
    {
        if self.sealed {
            return Err(EPERM);
        }
        if self.cont.len() != 1 {
            return Err(EBADMSG);
        }
        if cookie == 0 {
            // v263 allows a 0 cookie here; its callers pass non-zero.
        }
        // The root signature, if any, as the signature field.
        if self.cont[0].signature.len() > 0 {
            let sig = to_vec(self.cont[0].signature.as_slice());
            match self.append_field_signature(8, sig.as_slice()) {
                Ok(()) => {},
                Err(e) => {
                    return Err(e);
                },
            }
        }
        self.serial = cookie;
        self.sealed = true;
        Ok(())
    }

    /// `sd_bus_message_new_method_call()`.
    // port: src/libsystemd/sd-bus/bus-message.c sd_bus_message_new_method_call partial
    pub fn new_method_call(dest: Option<&[u8]>, path: &[u8], iface: Option<&[u8]>, member: &[u8]) -> (r: Result<
        Builder,
        i32,
    >)
        ensures
            r matches Ok(b) ==> b.wf() && b.kind == METHOD_CALL && !b.sealed,
    {
        match dest {
            Some(d) => {
                if !service_name_is_valid(d) {
                    return Err(EINVAL);
                }
            },
            None => {},
        }
        if !object_path_is_valid(path) {
            return Err(EINVAL);
        }
        match iface {
            Some(f) => {
                if !interface_name_is_valid(f) {
                    return Err(EINVAL);
                }
            },
            None => {},
        }
        if !member_name_is_valid(member) {
            return Err(EINVAL);
        }
        let mut m = Builder::new(METHOD_CALL, 0);
        match m.append_field_string(1, b'o', path) {
            Ok(()) => {},
            Err(e) => {
                return Err(e);
            },
        }
        match m.append_field_string(3, b's', member) {
            Ok(()) => {},
            Err(e) => {
                return Err(e);
            },
        }
        match iface {
            Some(f) => {
                match m.append_field_string(2, b's', f) {
                    Ok(()) => {},
                    Err(e) => {
                        return Err(e);
                    },
                }
            },
            None => {},
        }
        match dest {
            Some(d) => {
                match m.append_field_string(6, b's', d) {
                    Ok(()) => {},
                    Err(e) => {
                        return Err(e);
                    },
                }
            },
            None => {},
        }
        Ok(m)
    }

    /// `sd_bus_message_new_signal_to()`; `sd_bus_message_new_signal()`
    /// passes no destination.
    // port: src/libsystemd/sd-bus/bus-message.c sd_bus_message_new_signal_to partial
    // port: src/libsystemd/sd-bus/bus-message.c sd_bus_message_new_signal partial
    pub fn new_signal_to(dest: Option<&[u8]>, path: &[u8], iface: &[u8], member: &[u8]) -> (r: Result<Builder, i32>)
        ensures
            r matches Ok(b) ==> b.wf() && b.kind == SIGNAL && !b.sealed,
    {
        match dest {
            Some(d) => {
                if !service_name_is_valid(d) {
                    return Err(EINVAL);
                }
            },
            None => {},
        }
        if !object_path_is_valid(path) {
            return Err(EINVAL);
        }
        if !interface_name_is_valid(iface) {
            return Err(EINVAL);
        }
        if !member_name_is_valid(member) {
            return Err(EINVAL);
        }
        let mut m = Builder::new(SIGNAL, NO_REPLY_EXPECTED);
        match m.append_field_string(1, b'o', path) {
            Ok(()) => {},
            Err(e) => {
                return Err(e);
            },
        }
        match m.append_field_string(2, b's', iface) {
            Ok(()) => {},
            Err(e) => {
                return Err(e);
            },
        }
        match m.append_field_string(3, b's', member) {
            Ok(()) => {},
            Err(e) => {
                return Err(e);
            },
        }
        match dest {
            Some(d) => {
                match m.append_field_string(6, b's', d) {
                    Ok(()) => {},
                    Err(e) => {
                        return Err(e);
                    },
                }
            },
            None => {},
        }
        Ok(m)
    }

    /// `sd_bus_message_new_signal()`.
    pub fn new_signal(path: &[u8], iface: &[u8], member: &[u8]) -> (r: Result<Builder, i32>)
        ensures
            r matches Ok(b) ==> b.wf() && b.kind == SIGNAL && !b.sealed,
    {
        Builder::new_signal_to(None, path, iface, member)
    }

    /// `message_new_reply()` with `SD_BUS_MESSAGE_METHOD_RETURN`: the
    /// reply to a call whose cookie is `cookie`. The call's sender is not
    /// modelled, so no destination field is written.
    // port: src/libsystemd/sd-bus/bus-message.c message_new_reply partial
    // port: src/libsystemd/sd-bus/bus-message.c sd_bus_message_new_method_return partial
    pub fn new_method_return(cookie: u32) -> (r: Result<Builder, i32>)
        ensures
            r matches Ok(b) ==> b.wf() && b.kind == METHOD_RETURN && !b.sealed,
    {
        if cookie == 0 {
            return Err(EOPNOTSUPP);
        }
        let mut m = Builder::new(METHOD_RETURN, NO_REPLY_EXPECTED);
        match m.append_field_uint32(5, cookie) {
            Ok(()) => {},
            Err(e) => {
                return Err(e);
            },
        }
        Ok(m)
    }

    /// `sd_bus_message_new_method_error()`: the error reply to a call
    /// whose cookie is `cookie`, with this error name and, if given, this
    /// message (a string written into the body).
    // port: src/libsystemd/sd-bus/bus-message.c sd_bus_message_new_method_error partial
    pub fn new_method_error(cookie: u32, name: &[u8], message: Option<&[u8]>) -> (r: Result<Builder, i32>)
        ensures
            r matches Ok(b) ==> b.wf() && b.kind == METHOD_ERROR && !b.sealed,
    {
        if cookie == 0 {
            return Err(EOPNOTSUPP);
        }
        // sd_bus_error_is_set(): a non-empty name.
        if name.len() == 0 {
            return Err(EINVAL);
        }
        let mut m = Builder::new(METHOD_ERROR, NO_REPLY_EXPECTED);
        match m.append_field_uint32(5, cookie) {
            Ok(()) => {},
            Err(e) => {
                return Err(e);
            },
        }
        match m.append_field_string(4, b's', name) {
            Ok(()) => {},
            Err(e) => {
                return Err(e);
            },
        }
        match message {
            Some(msg) => {
                match m.append_basic(b's', Arg::Str(msg)) {
                    Ok(()) => {},
                    Err(e) => {
                        return Err(e);
                    },
                }
            },
            None => {},
        }
        Ok(m)
    }
}

/// Overwrites the little-endian 32-bit integer at `at`.
fn set_u32_at(buf: &mut Vec<u8>, at: usize, v: u32)
    requires
        at + 4 <= old(buf).len(),
    ensures
        final(buf).len() == old(buf).len(),
{
    buf.set(at, (v & 0xff) as u8);
    buf.set(at + 1, ((v >> 8) & 0xff) as u8);
    buf.set(at + 2, ((v >> 16) & 0xff) as u8);
    buf.set(at + 3, (v >> 24) as u8);
}

} // verus!

// The final assembly only concatenates the buffers the verified code
// built; it decides nothing.
impl Builder {
    /// The bytes on the wire: the 16-byte header, the header fields padded
    /// to 8 bytes, then the body. Call after [`Builder::seal`].
    pub fn into_blob(self) -> Vec<u8> {
        let fields_size = self.fields.len() as u32;
        let body_size = self.body.len() as u32;
        let mut out = Vec::with_capacity(HEADER_SIZE + self.fields.len() + 8 + self.body.len());
        out.push(b'l');
        out.push(self.kind);
        out.push(self.flags);
        out.push(self.version);
        out.extend_from_slice(&body_size.to_le_bytes());
        out.extend_from_slice(&self.serial.to_le_bytes());
        out.extend_from_slice(&fields_size.to_le_bytes());
        out.extend_from_slice(&self.fields);
        while out.len() % 8 != 0 {
            out.push(0);
        }
        out.extend_from_slice(&self.body);
        out
    }

    /// The root signature built so far.
    pub fn signature(&self) -> &[u8] {
        match self.cont.first() {
            Some(root) => &root.signature,
            None => &[],
        }
    }

    /// How many containers are open (the top level included).
    pub fn depth(&self) -> usize {
        self.cont.len()
    }
}
