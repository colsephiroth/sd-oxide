// SPDX-License-Identifier: LGPL-2.1-or-later
//! Helpers for the tests of the entry points: the `test_..._one()`
//! functions of systemd v263's `src/test/test-unit-name.c`, written after
//! upstream's, and wrappers that call an entry point the way C does, with
//! NUL-terminated strings and an out-parameter.
#![allow(dead_code, non_snake_case, clippy::unwrap_used)]

use sd_oxide_ffi::cmem::{OptOut, OptStr, Out, RetSlot, Str};
use sd_oxide_ffi::unit_name as ffi;
use std::ffi::{c_int, CString};

pub type S = Option<&'static [u8]>;

/// A C string literal; `None` is NULL.
pub fn S(b: &'static [u8]) -> S {
    Some(b)
}

pub const EINVAL: c_int = 22;
pub const ENAMETOOLONG: c_int = 36;
pub const EMSGSIZE: c_int = 90;
pub const PLAIN: c_int = 1;
pub const TEMPLATE: c_int = 2;
pub const INSTANCE: c_int = 4;
pub const ANY: c_int = 7;

pub fn c(s: &[u8]) -> CString {
    CString::new(s).unwrap()
}

fn opt(s: S) -> Option<CString> {
    s.map(c)
}

/// `f(a, &ret)` for a function with one string and an out-parameter: the
/// return value and what was written to `ret`, which starts out NULL.
pub fn with_ret(f: impl FnOnce(Out<'_>) -> c_int) -> (c_int, Option<Vec<u8>>) {
    let mut slot = RetSlot::new();
    let r = f(Out::from_slot(&mut slot));
    (r, slot.take())
}

pub fn with_opt_ret(f: impl FnOnce(OptOut<'_>) -> c_int) -> (c_int, Option<Vec<u8>>) {
    let mut slot = RetSlot::new();
    let r = f(OptOut::from_slot(Some(&mut slot)));
    (r, slot.take())
}

fn bytes(s: S) -> Option<Vec<u8>> {
    s.map(<[u8]>::to_vec)
}

pub fn unit_name_is_valid(n: S, flags: c_int) -> bool {
    let n = opt(n);
    ffi::unit_name_is_valid(OptStr::from_cstr(n.as_deref()), flags)
}

pub fn unit_instance_is_valid(i: S) -> bool {
    let i = opt(i);
    ffi::unit_instance_is_valid(OptStr::from_cstr(i.as_deref()))
}

pub fn unit_prefix_is_valid(p: S) -> bool {
    let p = opt(p);
    ffi::unit_prefix_is_valid(OptStr::from_cstr(p.as_deref()))
}

pub fn unit_suffix_is_valid(s: S) -> bool {
    let s = opt(s);
    ffi::unit_suffix_is_valid(OptStr::from_cstr(s.as_deref()))
}

pub fn unit_name_is_hashed(n: S) -> bool {
    let n = opt(n);
    ffi::unit_name_is_hashed(OptStr::from_cstr(n.as_deref()))
}

pub fn slice_name_is_valid(n: S) -> bool {
    let n = opt(n);
    ffi::slice_name_is_valid(OptStr::from_cstr(n.as_deref()))
}

pub fn unit_name_prefix_equal(a: S, b: S) -> bool {
    let (a, b) = (c(a.unwrap()), c(b.unwrap()));
    ffi::unit_name_prefix_equal(Str::from_cstr(&a), Str::from_cstr(&b))
}

pub fn unit_name_to_instance(n: &[u8]) -> (c_int, Option<Vec<u8>>) {
    let n = c(n);
    with_opt_ret(|ret| ffi::unit_name_to_instance(Str::from_cstr(&n), ret))
}

pub fn unit_name_path_unescape(f: &[u8]) -> (c_int, Option<Vec<u8>>) {
    let f = c(f);
    with_opt_ret(|ret| ffi::unit_name_path_unescape(Str::from_cstr(&f), ret))
}

pub fn unit_name_to_path(n: &[u8]) -> (c_int, Option<Vec<u8>>) {
    let n = c(n);
    with_opt_ret(|ret| ffi::unit_name_to_path(Str::from_cstr(&n), ret))
}

/// `empty_to_root()` and `path_equal()` as far as the cases need them.
fn path_eq(a: &[u8], b: &[u8]) -> bool {
    let parts = |p: &[u8]| p.split(|&c| c == b'/').filter(|c| !c.is_empty()).map(<[u8]>::to_vec).collect::<Vec<_>>();
    parts(a) == parts(b)
}

// The helpers of upstream's test, argument for argument.

pub fn test_unit_name_is_valid_one(name: S, flags: c_int, expected: bool) {
    assert_eq!(unit_name_is_valid(name, flags), expected, "{name:?} {flags}");
}

pub fn test_unit_name_replace_instance_one(pattern: S, repl: S, expected: S, ret: c_int) {
    let (pattern, repl) = (c(pattern.unwrap()), c(repl.unwrap()));
    // unit_name_replace_instance() is the inline wrapper of the header.
    let (r, t) = with_ret(|out| {
        ffi::unit_name_replace_instance_full(Str::from_cstr(&pattern), Str::from_cstr(&repl), false, out)
    });
    assert_eq!((r, t), (ret, bytes(expected)), "{pattern:?} {repl:?}");
}

pub fn test_unit_name_from_path_instance_one(pattern: S, path: S, suffix: S, expected: S, ret: c_int) {
    let (cp, cpath, csuffix) = (c(pattern.unwrap()), c(path.unwrap()), c(suffix.unwrap()));
    let (r, t) = with_ret(|out| {
        ffi::unit_name_from_path_instance(Str::from_cstr(&cp), Str::from_cstr(&cpath), Str::from_cstr(&csuffix), out)
    });
    assert_eq!((r, t.clone()), (ret, bytes(expected)), "{cp:?} {cpath:?} {csuffix:?}");
    if let Some(t) = t {
        let (r, k) = unit_name_to_instance(&t);
        assert!(r > 0);
        let (r, v) = unit_name_path_unescape(&k.unwrap());
        assert_eq!(r, 0);
        assert!(path_eq(&v.unwrap(), path.unwrap()));
    }
}

pub fn test_unit_name_to_path_one(unit: S, path: S, ret: c_int) {
    assert_eq!(unit_name_to_path(unit.unwrap()), (ret, bytes(path)), "{unit:?}");
}

pub fn test_build_parent_slice_one(name: S, expect: S, ret: c_int) {
    let n = c(name.unwrap());
    let got = with_ret(|out| ffi::slice_build_parent_slice(Str::from_cstr(&n), out));
    assert_eq!(got, (ret, bytes(expect)), "{name:?}");
}

pub fn test_u_n_t_one(name: S, expected: S, ret: c_int) {
    let n = c(name.unwrap());
    let got = with_ret(|out| ffi::unit_name_template(Str::from_cstr(&n), out));
    assert_eq!(got, (ret, bytes(expected)), "{name:?}");
}

pub fn test_unit_name_path_unescape_one(name: S, path: S, ret: c_int) {
    assert_eq!(unit_name_path_unescape(name.unwrap()), (ret, bytes(path)), "{name:?}");
}

pub fn test_unit_name_to_prefix_one(input: S, ret: c_int, output: S) {
    let n = c(input.unwrap());
    let got = with_ret(|out| ffi::unit_name_to_prefix(Str::from_cstr(&n), out));
    assert_eq!(got, (ret, bytes(output)), "{input:?}");
}
