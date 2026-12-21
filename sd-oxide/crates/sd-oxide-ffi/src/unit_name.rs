// SPDX-License-Identifier: LGPL-2.1-or-later
//! The functions of systemd v263's `src/basic/unit-name.c` that the build
//! takes from here with `-Dsd-oxide=true`, under upstream's names and
//! prototypes (`src/basic/unit-name.h`).
//!
//! Each is a `shim!`: the arguments arrive converted by `cmem` (a string
//! as a slice, an out-parameter as an `OutStr`), the body calls the port in
//! `sd_unit_file::name` or `::escape`, and a `cmem` function ends it
//! (`ret_str()` and friends). The bodies are safe Rust; `shim!` forbids
//! `unsafe` in them.
//!
//! What is proved here, by Verus: [`errno`] maps every error of the ports
//! to a positive errno value, `ENAMETOOLONG` and `EMSGSIZE` for the two
//! errors upstream gives those and `EINVAL` for the rest; [`type_index`]
//! and [`type_at`] are inverse to each other on upstream's `UnitType`
//! values. Together with `cmem`'s contracts that gives: a failure returns
//! a negative errno value and leaves `*ret` alone.
//!
//! Not proved: the bodies themselves. They are a few lines each and plain
//! Rust; `tests/unit_name.rs` runs them against the expectations of
//! upstream's `src/test/test-unit-name.c`, and upstream's own test runs
//! against them in the swapped build.
//!
//! Behaviour at the edges, compared with the C code:
//!
//! - where upstream has `assert(x)` for an argument (a NULL string or
//!   `ret`, flags outside the enum), the process is stopped with `abort()`,
//!   as an assertion does;
//! - `-ENOMEM` is returned when `malloc()` for the result fails. Memory the
//!   port needs on the way comes from Rust's allocator, which stops the
//!   process when it has none, where upstream would return `-ENOMEM`;
//! - not swapped, and still C: `unit_name_mangle_with_suffix()` and
//!   `unit_name_from_path()`, which log, and `unit_name_to_app_id()` and
//!   `xdg_app_id_is_valid()`, which have no port. They call the functions
//!   here.

use crate::cmem::{
    into_ptr, out_put_null, ret_code, ret_opt_str, ret_ptr, ret_str, OptOut, OptStr, Out, Str, EINVAL, EMSGSIZE,
    ENAMETOOLONG,
};
#[cfg(verus_keep_ghost)]
use crate::cmem::is_errno;
use crate::shim;
use core::ffi::{c_char, c_int};
use sd_unit_file::escape::{self, EscapeError};
use sd_unit_file::name::{self, NameError, NameFlags, NameKind};
use sd_unit_file::resolve::Ty;
use vstd::prelude::*;

/// `UNIT_NAME_PLAIN`, `UNIT_NAME_TEMPLATE`, `UNIT_NAME_INSTANCE`.
const PLAIN: c_int = 1;
const TEMPLATE: c_int = 2;
const INSTANCE: c_int = 4;

verus! {

/// The errno value upstream returns where the port returns `e`.
pub fn errno(e: NameError) -> (r: i32)
    ensures
        is_errno(r),
        r == match e {
            NameError::NameTooLong => ENAMETOOLONG,
            NameError::HashNotNeeded => EMSGSIZE,
            _ => EINVAL,
        },
{
    match e {
        NameError::NameTooLong => ENAMETOOLONG,
        NameError::HashNotNeeded => EMSGSIZE,
        _ => EINVAL,
    }
}

/// The position of a type in upstream's `enum UnitType`
/// (`src/basic/unit-def.h`).
pub open spec fn type_index_spec(t: Ty) -> i32 {
    match t {
        Ty::Service => 0,
        Ty::Mount => 1,
        Ty::Swap => 2,
        Ty::Socket => 3,
        Ty::Target => 4,
        Ty::Device => 5,
        Ty::Automount => 6,
        Ty::Timer => 7,
        Ty::Path => 8,
        Ty::Slice => 9,
        Ty::Scope => 10,
    }
}

pub fn type_index(t: Ty) -> (r: i32)
    ensures
        r == type_index_spec(t),
        0 <= r < 11,
{
    match t {
        Ty::Service => 0,
        Ty::Mount => 1,
        Ty::Swap => 2,
        Ty::Socket => 3,
        Ty::Target => 4,
        Ty::Device => 5,
        Ty::Automount => 6,
        Ty::Timer => 7,
        Ty::Path => 8,
        Ty::Slice => 9,
        Ty::Scope => 10,
    }
}

/// The type at a position of `enum UnitType`: `None` outside 0 to 10.
pub fn type_at(i: i32) -> (r: Option<Ty>)
    ensures
        match r {
            Some(t) => type_index_spec(t) == i,
            None => !(0 <= i < 11),
        },
{
    match i {
        0 => Some(Ty::Service),
        1 => Some(Ty::Mount),
        2 => Some(Ty::Swap),
        3 => Some(Ty::Socket),
        4 => Some(Ty::Target),
        5 => Some(Ty::Device),
        6 => Some(Ty::Automount),
        7 => Some(Ty::Timer),
        8 => Some(Ty::Path),
        9 => Some(Ty::Slice),
        10 => Some(Ty::Scope),
        _ => None,
    }
}

} // verus!
/// `unit_type_to_string()` with a dot in front: the suffix of a type.
fn type_suffix(t: Ty) -> &'static [u8] {
    match t {
        Ty::Service => b".service",
        Ty::Mount => b".mount",
        Ty::Swap => b".swap",
        Ty::Socket => b".socket",
        Ty::Target => b".target",
        Ty::Device => b".device",
        Ty::Automount => b".automount",
        Ty::Timer => b".timer",
        Ty::Path => b".path",
        Ty::Slice => b".slice",
        Ty::Scope => b".scope",
    }
}

fn name_err<T>(r: Result<T, NameError>) -> Result<T, i32> {
    r.map_err(errno)
}

/// Every failure of escaping and unescaping is `-EINVAL` upstream.
fn escape_err<T>(r: Result<T, EscapeError>) -> Result<T, i32> {
    r.map_err(|_| EINVAL)
}

/// `n[..end]`, for an `end` the port found inside `n`.
fn head(n: &[u8], end: Option<usize>) -> Result<Vec<u8>, i32> {
    end.and_then(|e| n.get(..e)).map(<[u8]>::to_vec).ok_or(EINVAL)
}

shim! {
    /// `bool unit_name_is_valid(const char *n, UnitNameFlags flags)`
    fn unit_name_is_valid<'a>(n: OptStr<'a>, flags: c_int) -> bool {
        // assert((flags & ~(UNIT_NAME_PLAIN|UNIT_NAME_INSTANCE|UNIT_NAME_TEMPLATE)) == 0);
        if flags & !(PLAIN | TEMPLATE | INSTANCE) != 0 {
            std::process::abort();
        }
        let flags = NameFlags::new(flags & PLAIN != 0, flags & TEMPLATE != 0, flags & INSTANCE != 0);
        // With no flag set nothing is valid, and neither is NULL.
        n.is_some_and(|n| name::is_valid_bytes(n, flags))
    }
}

shim! {
    /// `bool unit_prefix_is_valid(const char *p)`
    fn unit_prefix_is_valid<'a>(p: OptStr<'a>) -> bool {
        p.is_some_and(name::prefix_is_valid_bytes)
    }
}

shim! {
    /// `bool unit_instance_is_valid(const char *i)`
    fn unit_instance_is_valid<'a>(i: OptStr<'a>) -> bool {
        i.is_some_and(name::instance_is_valid_bytes)
    }
}

shim! {
    /// `bool unit_suffix_is_valid(const char *s)`
    fn unit_suffix_is_valid<'a>(s: OptStr<'a>) -> bool {
        s.is_some_and(name::suffix_is_valid_bytes)
    }
}

shim! {
    /// `int unit_name_to_prefix(const char *n, char **ret)`
    fn unit_name_to_prefix<'a>(n: Str<'a>, ret: Out<'a>) -> c_int {
        let mut ret = ret;
        ret_str(0, head(n, name::prefix_end(n)), &mut ret)
    }
}

shim! {
    /// `UnitNameFlags unit_name_to_instance(const char *n, char **ret)`:
    /// the kind of name, and the instance if `ret` is not NULL (NULL for a
    /// plain name).
    fn unit_name_to_instance<'a>(n: Str<'a>, ret: OptOut<'a>) -> c_int {
        match name::instance_range(n) {
            None => -EINVAL,
            Some((NameKind::Plain, _)) | Some((_, None)) => {
                if let Some(mut ret) = ret {
                    out_put_null(&mut ret);
                }
                PLAIN
            }
            Some((kind, Some((start, end)))) => {
                let code = if kind == NameKind::Instance { INSTANCE } else { TEMPLATE };
                ret_opt_str(code, n.get(start..end).map(<[u8]>::to_vec).ok_or(EINVAL), ret)
            }
        }
    }
}

shim! {
    /// `int unit_name_to_prefix_and_instance(const char *n, char **ret)`
    fn unit_name_to_prefix_and_instance<'a>(n: Str<'a>, ret: Out<'a>) -> c_int {
        let mut ret = ret;
        ret_str(0, head(n, name::prefix_and_instance_end(n)), &mut ret)
    }
}

shim! {
    /// `UnitType unit_name_to_type(const char *n)`: the type's place in
    /// `enum UnitType`, or `_UNIT_TYPE_INVALID`, which is `-EINVAL`.
    fn unit_name_to_type<'a>(n: Str<'a>) -> c_int {
        name::type_of_name(n).map_or(-EINVAL, type_index)
    }
}

shim! {
    /// `int unit_name_change_suffix(const char *n, const char *suffix, char **ret)`
    fn unit_name_change_suffix<'a>(n: Str<'a>, suffix: Str<'a>, ret: Out<'a>) -> c_int {
        let mut ret = ret;
        ret_str(0, name_err(name::change_suffix_bytes(n, suffix)), &mut ret)
    }
}

shim! {
    /// `int unit_name_build(const char *prefix, const char *instance, const char *suffix, char **ret)`
    fn unit_name_build<'a>(prefix: Str<'a>, instance: OptStr<'a>, suffix: Str<'a>, ret: Out<'a>) -> c_int {
        let mut ret = ret;
        ret_str(0, name_err(name::build_bytes(prefix, instance, suffix)), &mut ret)
    }
}

shim! {
    /// `int unit_name_build_from_type(const char *prefix, const char *instance, UnitType type, char **ret)`
    fn unit_name_build_from_type<'a>(prefix: Str<'a>, instance: OptStr<'a>, ty: c_int, ret: Out<'a>) -> c_int {
        let mut ret = ret;
        // assert(type >= 0); assert(type < _UNIT_TYPE_MAX);
        let Some(ty) = type_at(ty) else {
            std::process::abort();
        };
        ret_str(0, name_err(name::build_bytes(prefix, instance, type_suffix(ty))), &mut ret)
    }
}

shim! {
    /// `char* unit_name_escape(const char *f)`: NULL when out of memory.
    fn unit_name_escape<'a>(f: Str<'a>) -> *mut c_char {
        into_ptr(ret_ptr(&escape::escape(f)))
    }
}

shim! {
    /// `int unit_name_unescape(const char *f, char **ret)`
    fn unit_name_unescape<'a>(f: Str<'a>, ret: Out<'a>) -> c_int {
        let mut ret = ret;
        ret_str(0, escape_err(escape::unescape(f)), &mut ret)
    }
}

shim! {
    /// `int unit_name_path_escape(const char *f, char **ret)`
    fn unit_name_path_escape<'a>(f: Str<'a>, ret: Out<'a>) -> c_int {
        let mut ret = ret;
        ret_str(0, escape_err(escape::path_escape(f)), &mut ret)
    }
}

shim! {
    /// `int unit_name_path_unescape(const char *f, char **ret)`; `ret` may
    /// be NULL.
    fn unit_name_path_unescape<'a>(f: Str<'a>, ret: OptOut<'a>) -> c_int {
        ret_opt_str(0, escape_err(escape::path_unescape(f)), ret)
    }
}

shim! {
    /// `int unit_name_replace_instance_full(const char *original, const char *instance, bool accept_glob, char **ret)`
    fn unit_name_replace_instance_full<'a>(original: Str<'a>, instance: Str<'a>, accept_glob: bool, ret: Out<'a>) -> c_int {
        let mut ret = ret;
        ret_str(0, name_err(name::replace_instance_bytes(original, instance, accept_glob)), &mut ret)
    }
}

shim! {
    /// `int unit_name_template(const char *f, char **ret)`
    fn unit_name_template<'a>(f: Str<'a>, ret: Out<'a>) -> c_int {
        let mut ret = ret;
        ret_str(0, name_err(name::template_bytes(f)), &mut ret)
    }
}

shim! {
    /// `bool unit_name_is_hashed(const char *name)`
    fn unit_name_is_hashed<'a>(n: OptStr<'a>) -> bool {
        n.is_some_and(name::is_hashed_bytes)
    }
}

shim! {
    /// `int unit_name_hash_long(const char *name, char **ret)`
    fn unit_name_hash_long<'a>(n: Str<'a>, ret: Out<'a>) -> c_int {
        let mut ret = ret;
        ret_str(0, name_err(name::hash_long_bytes(n)), &mut ret)
    }
}

shim! {
    /// `int unit_name_from_path_instance(const char *prefix, const char *path, const char *suffix, char **ret)`
    fn unit_name_from_path_instance<'a>(prefix: Str<'a>, path: Str<'a>, suffix: Str<'a>, ret: Out<'a>) -> c_int {
        let mut ret = ret;
        ret_str(0, name_err(name::from_path_instance_bytes(prefix, path, suffix)), &mut ret)
    }
}

shim! {
    /// `int unit_name_to_path(const char *name, char **ret)`; `ret` may be
    /// NULL, as it goes to `unit_name_path_unescape()`.
    fn unit_name_to_path<'a>(n: Str<'a>, ret: OptOut<'a>) -> c_int {
        ret_opt_str(0, name_err(name::to_path_bytes(n)), ret)
    }
}

shim! {
    /// `int slice_build_parent_slice(const char *slice, char **ret)`: 0 and
    /// NULL for the root slice, which has no parent, else 1 and the parent.
    fn slice_build_parent_slice<'a>(slice: Str<'a>, ret: Out<'a>) -> c_int {
        let mut ret = ret;
        match name_err(name::slice_build_parent_bytes(slice)) {
            Ok(None) => {
                out_put_null(&mut ret);
                0
            }
            Ok(Some(parent)) => ret_str(1, Ok(parent), &mut ret),
            Err(e) => ret_code(0, &Err(e)),
        }
    }
}

shim! {
    /// `int slice_build_subslice(const char *slice, const char *name, char **ret)`
    fn slice_build_subslice<'a>(slice: Str<'a>, n: Str<'a>, ret: Out<'a>) -> c_int {
        let mut ret = ret;
        ret_str(0, name_err(name::slice_build_subslice_bytes(slice, n)), &mut ret)
    }
}

shim! {
    /// `bool slice_name_is_valid(const char *name)`
    fn slice_name_is_valid<'a>(n: OptStr<'a>) -> bool {
        n.is_some_and(name::slice_name_is_valid_bytes)
    }
}

shim! {
    /// `bool unit_name_prefix_equal(const char *a, const char *b)`
    fn unit_name_prefix_equal<'a>(a: Str<'a>, b: Str<'a>) -> bool {
        name::prefix_equal_bytes(a, b)
    }
}
