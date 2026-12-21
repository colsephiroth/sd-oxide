// SPDX-License-Identifier: LGPL-2.1-or-later
//! Tests of the entry points for `src/basic/unit-name.c` that
//! `unit_name_upstream.rs` does not have: the TEST() bodies of upstream's
//! `src/test/test-unit-name.c` that are code and not lists of cases
//! (rewritten by hand, the expectations are upstream's), the functions
//! upstream's test does not call directly, and the edges of the C
//! interface: NULL where it is allowed, error values, and `*ret` left
//! alone on failure.
#![deny(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::panic)]

mod common;
use common::*;
use sd_oxide_ffi::cmem::{OptOut, OptStr, Out, RetSlot, Str};
use sd_oxide_ffi::unit_name as ffi;
use std::ffi::{c_char, c_int, CStr};

extern "C" {
    fn free(p: *mut std::ffi::c_void);
}

/// The bytes of a string an entry point returned, which is freed.
#[allow(unsafe_code)]
fn returned(f: impl FnOnce() -> *mut c_char) -> Option<Vec<u8>> {
    let p = f();
    if p.is_null() {
        return None;
    }
    // SAFETY: `p` was just returned by unit_name_escape(), the only entry
    // point that returns a string: NUL-terminated, from malloc(), and
    // nothing else holds it.
    let bytes = unsafe { CStr::from_ptr(p) }.to_bytes().to_vec();
    // SAFETY: as above, and it is not used after this.
    unsafe { free(p.cast()) };
    Some(bytes)
}

fn ok(s: &[u8]) -> (c_int, Option<Vec<u8>>) {
    (0, Some(s.to_vec()))
}

fn two(f: for<'a> extern "C" fn(Str<'a>, Str<'a>, Out<'a>) -> c_int, a: &[u8], b: &[u8]) -> (c_int, Option<Vec<u8>>) {
    let (a, b) = (c(a), c(b));
    with_ret(|out| f(Str::from_cstr(&a), Str::from_cstr(&b), out))
}

fn one(f: for<'a> extern "C" fn(Str<'a>, Out<'a>) -> c_int, a: &[u8]) -> (c_int, Option<Vec<u8>>) {
    let a = c(a);
    with_ret(|out| f(Str::from_cstr(&a), out))
}

fn build(prefix: &[u8], instance: Option<&[u8]>, suffix: &[u8]) -> (c_int, Option<Vec<u8>>) {
    let (p, i, s) = (c(prefix), instance.map(c), c(suffix));
    with_ret(|out| ffi::unit_name_build(Str::from_cstr(&p), OptStr::from_cstr(i.as_deref()), Str::from_cstr(&s), out))
}

// TEST(unit_name_change_suffix)
#[test]
fn change_suffix() {
    assert_eq!(two(ffi::unit_name_change_suffix, b"foo.mount", b".service"), ok(b"foo.service"));
    assert_eq!(two(ffi::unit_name_change_suffix, b"foo@stuff.service", b".socket"), ok(b"foo@stuff.socket"));
    assert_eq!(two(ffi::unit_name_change_suffix, b"foo", b".socket"), (-EINVAL, None));
    assert_eq!(two(ffi::unit_name_change_suffix, b"foo.mount", b".waldo"), (-EINVAL, None));
    // The longer suffix makes the name too long.
    let long = [&[b'a'; 250][..], b".path"].concat();
    assert_eq!(two(ffi::unit_name_change_suffix, &long, b".automount"), (-EINVAL, None));
}

// TEST(unit_name_build)
#[test]
fn build_names() {
    assert_eq!(build(b"foo", Some(b"bar"), b".service"), ok(b"foo@bar.service"));
    assert_eq!(build(b"fo0-stUff_b", Some(b"bar"), b".mount"), ok(b"fo0-stUff_b@bar.mount"));
    assert_eq!(build(b"foo", None, b".service"), ok(b"foo.service"));
    assert_eq!(build(b"foo", None, b"service"), (-EINVAL, None));
    assert_eq!(build(b"foo", None, b".waldo"), (-EINVAL, None));
    assert_eq!(build(b"fo@o", None, b".service"), (-EINVAL, None));
    assert_eq!(build(b"foo", Some(b""), b".service"), (-EINVAL, None));
}

#[test]
fn build_from_type() {
    // The order of enum UnitType in src/basic/unit-def.h.
    let types: [&[u8]; 11] =
        [b"service", b"mount", b"swap", b"socket", b"target", b"device", b"automount", b"timer", b"path", b"slice", b"scope"];
    for (i, t) in types.iter().enumerate() {
        let (p, inst) = (c(b"foo"), c(b"bar"));
        let plain = with_ret(|out| ffi::unit_name_build_from_type(Str::from_cstr(&p), OptStr::from_cstr(None), i as c_int, out));
        let name = [b"foo.", *t].concat();
        assert_eq!(plain, ok(&name));
        let instance = with_ret(|out| {
            ffi::unit_name_build_from_type(Str::from_cstr(&p), OptStr::from_cstr(Some(&inst)), i as c_int, out)
        });
        assert_eq!(instance, ok(&[b"foo@bar.", *t].concat()));
        // And back: unit_name_to_type() gives the same number.
        let n = c(&name);
        assert_eq!(ffi::unit_name_to_type(Str::from_cstr(&n)), i as c_int);
    }
    let bad = c(b"foo.waldo");
    assert_eq!(ffi::unit_name_to_type(Str::from_cstr(&bad)), -EINVAL);
}

// TEST(build_subslice)
#[test]
fn build_subslice() {
    let (_, a) = two(ffi::slice_build_subslice, b"-.slice", b"foo");
    let (_, b) = two(ffi::slice_build_subslice, &a.unwrap(), b"bar");
    let (_, a) = two(ffi::slice_build_subslice, &b.unwrap(), b"barfoo");
    assert_eq!(two(ffi::slice_build_subslice, &a.unwrap(), b"foobar"), ok(b"foo-bar-barfoo-foobar.slice"));
    assert_eq!(two(ffi::slice_build_subslice, b"foo.service", b"bar"), (-EINVAL, None));
    assert_eq!(two(ffi::slice_build_subslice, b"foo", b"bar"), (-EINVAL, None));
    assert_eq!(two(ffi::slice_build_subslice, b"foo.slice", b"b@r"), (-EINVAL, None));
}

// TEST(unit_name_to_instance)
#[test]
fn to_instance() {
    assert_eq!(unit_name_to_instance(b"foo@bar.service"), (INSTANCE, Some(b"bar".to_vec())));
    assert_eq!(unit_name_to_instance(b"foo@.service"), (TEMPLATE, Some(b"".to_vec())));
    assert_eq!(unit_name_to_instance(b"fo0-stUff_b@b.service"), (INSTANCE, Some(b"b".to_vec())));
    assert_eq!(unit_name_to_instance(b"foo.service"), (PLAIN, None));
    assert_eq!(unit_name_to_instance(b"fooj@unk"), (-EINVAL, None));
    assert_eq!(unit_name_to_instance(b"foo@"), (-EINVAL, None));
    // unit_name_classify(): the same with ret == NULL.
    for (name, kind) in [(&b"foo@bar.service"[..], INSTANCE), (b"foo@.service", TEMPLATE), (b"foo.service", PLAIN), (b"foo", -EINVAL)] {
        let n = c(name);
        assert_eq!(ffi::unit_name_to_instance(Str::from_cstr(&n), OptOut::from_slot(None)), kind);
    }
}

#[test]
fn a_plain_name_sets_the_instance_to_null() {
    // "*ret = NULL" for a plain name: a string that is there is replaced.
    // Upstream's caller would have leaked it; RetSlot cannot show that, so
    // this only checks that NULL is what ends up there.
    let n = c(b"foo.service");
    let mut slot = RetSlot::new();
    assert_eq!(ffi::unit_name_to_instance(Str::from_cstr(&n), OptOut::from_slot(Some(&mut slot))), PLAIN);
    assert!(slot.is_null());
}

// TEST(unit_name_escape), and the examples of systemd.unit(5) and
// systemd-escape(1).
#[test]
fn escape() {
    let esc = |s: &[u8]| {
        let s = c(s);
        returned(|| ffi::unit_name_escape(Str::from_cstr(&s))).unwrap()
    };
    assert_eq!(esc(b"ab+-c.a/bc@foo.service"), b"ab\\x2b\\x2dc.a-bc\\x40foo.service");
    assert_eq!(esc(b""), b"");
    assert_eq!(esc(b".hidden"), b"\\x2ehidden");
    assert_eq!(esc(b"Hall\xc3\xb6chen, Meister"), b"Hall\\xc3\\xb6chen\\x2c\\x20Meister");
    for s in [&b"ab+-c.a/bc@foo.service"[..], b".hidden", b"/dev/sda", b"\xff\x01 x"] {
        assert_eq!(one(ffi::unit_name_unescape, &esc(s)), ok(s));
    }
}

#[test]
fn unescape() {
    assert_eq!(one(ffi::unit_name_unescape, b"foo-bar\\x2dbaz"), ok(b"foo/bar-baz"));
    assert_eq!(one(ffi::unit_name_unescape, b"\\x41\\x4A\\x4a"), ok(b"AJJ"));
    for bad in [&b"foo\\"[..], b"foo\\y41", b"foo\\x4", b"foo\\x4g", b"foo\\x00bar"] {
        assert_eq!(one(ffi::unit_name_unescape, bad), (-EINVAL, None), "{bad:?}");
    }
}

#[test]
fn path_escape() {
    assert_eq!(one(ffi::unit_name_path_escape, b"/foo/bar"), ok(b"foo-bar"));
    assert_eq!(one(ffi::unit_name_path_escape, b"/foo//bar/./baz/"), ok(b"foo-bar-baz"));
    assert_eq!(one(ffi::unit_name_path_escape, b"/"), ok(b"-"));
    assert_eq!(one(ffi::unit_name_path_escape, b""), ok(b"-"));
    assert_eq!(one(ffi::unit_name_path_escape, b"/.foo"), ok(b"\\x2efoo"));
    assert_eq!(one(ffi::unit_name_path_escape, b"/foo/../bar"), (-EINVAL, None));
    assert_eq!(one(ffi::unit_name_path_escape, b".."), (-EINVAL, None));
}

#[test]
fn prefix_and_instance() {
    assert_eq!(one(ffi::unit_name_to_prefix_and_instance, b"foo@bar.service"), ok(b"foo@bar"));
    assert_eq!(one(ffi::unit_name_to_prefix_and_instance, b"foo@.service"), ok(b"foo@"));
    assert_eq!(one(ffi::unit_name_to_prefix_and_instance, b"foo.service"), ok(b"foo"));
    assert_eq!(one(ffi::unit_name_to_prefix_and_instance, b"foo"), (-EINVAL, None));
}

#[test]
fn suffix_is_valid() {
    assert!(unit_suffix_is_valid(S(b".service")));
    assert!(unit_suffix_is_valid(S(b".automount")));
    assert!(!unit_suffix_is_valid(S(b"service")));
    assert!(!unit_suffix_is_valid(S(b".waldo")));
    assert!(!unit_suffix_is_valid(S(b"")));
}

#[test]
fn hash_long() {
    // The name upstream's TEST(unit_name_is_hashed) takes for hashed, and
    // the path TEST(unit_name_from_path) derives it from.
    let hashed = [&b"waldo"[..], &[b'a'; 227], b"_7736d9ed33c2ec55.mount"].concat();
    assert_eq!(hashed.len(), 255);
    let long = [&b"waldo"[..], &[b'a'; 246], b".mount"].concat();
    assert_eq!(one(ffi::unit_name_hash_long, &long), ok(&hashed));
    let c = std::ffi::CString::new(hashed.clone()).unwrap();
    assert!(ffi::unit_name_is_hashed(OptStr::from_cstr(Some(&c))));
    // Short enough as it is.
    assert_eq!(one(ffi::unit_name_hash_long, b"foo.mount"), (-EMSGSIZE, None));
    // No type to keep.
    assert_eq!(one(ffi::unit_name_hash_long, &[b'a'; 300]), (-EINVAL, None));
    assert_eq!(one(ffi::unit_name_hash_long, &[&[b'a'; 300][..], b".waldo"].concat()), (-EINVAL, None));
    // A hashed name has no path.
    assert_eq!(unit_name_to_path(&hashed), (-ENAMETOOLONG, None));
}

#[test]
fn from_path_instance_too_long() {
    let path = [&b"/"[..], &[b'a'; 250]].concat();
    let (p, path, s) = (c(b"waldo"), c(&path), c(b".mount"));
    let r = with_ret(|out| {
        ffi::unit_name_from_path_instance(Str::from_cstr(&p), Str::from_cstr(&path), Str::from_cstr(&s), out)
    });
    assert_eq!(r, (-ENAMETOOLONG, None));
}

#[test]
fn replace_instance_with_a_glob() {
    let (o, i) = (c(b"foo@.service"), c(b"ba*[rz]?"));
    let glob = |accept| {
        with_ret(|out| ffi::unit_name_replace_instance_full(Str::from_cstr(&o), Str::from_cstr(&i), accept, out))
    };
    assert_eq!(glob(true), ok(b"foo@ba*[rz]?.service"));
    assert_eq!(glob(false), (-EINVAL, None));
}

#[test]
fn null_where_upstream_allows_it() {
    // isempty() takes NULL: not valid, not hashed, no slice.
    assert!(!unit_name_is_valid(None, ANY));
    assert!(!unit_prefix_is_valid(None));
    assert!(!unit_instance_is_valid(None));
    assert!(!unit_suffix_is_valid(None));
    assert!(!unit_name_is_hashed(None));
    assert!(!slice_name_is_valid(None));
    // No flags: nothing is valid.
    assert!(!unit_name_is_valid(S(b"foo.service"), 0));
    // ret == NULL: the value and the errors are the same, nothing is stored.
    let (good, bad) = (c(b"foo-bar"), c(b"foo--bar"));
    assert_eq!(ffi::unit_name_path_unescape(Str::from_cstr(&good), OptOut::from_slot(None)), 0);
    assert_eq!(ffi::unit_name_path_unescape(Str::from_cstr(&bad), OptOut::from_slot(None)), -EINVAL);
    let (mount, hashed_not) = (c(b"home-lennart.mount"), c(b"-home.mount"));
    assert_eq!(ffi::unit_name_to_path(Str::from_cstr(&mount), OptOut::from_slot(None)), 0);
    assert_eq!(ffi::unit_name_to_path(Str::from_cstr(&hashed_not), OptOut::from_slot(None)), -EINVAL);
}

#[test]
fn a_failure_leaves_ret_alone() {
    // First a success, so that the slot holds a string; then failures of
    // every function with an out-parameter must not touch it.
    let mut slot = RetSlot::new();
    let (good, bad, suffix) = (c(b"foo@bar.service"), c(b"not a name"), c(b".mount"));
    assert_eq!(ffi::unit_name_to_prefix(Str::from_cstr(&good), Out::from_slot(&mut slot)), 0);
    fn s(x: &std::ffi::CString) -> Str<'_> {
        Str::from_cstr(x)
    }
    let mut codes = vec![
        ffi::unit_name_to_prefix(s(&bad), Out::from_slot(&mut slot)),
        ffi::unit_name_to_instance(s(&bad), OptOut::from_slot(Some(&mut slot))),
        ffi::unit_name_to_prefix_and_instance(s(&bad), Out::from_slot(&mut slot)),
        ffi::unit_name_change_suffix(s(&bad), s(&suffix), Out::from_slot(&mut slot)),
        ffi::unit_name_build(s(&bad), OptStr::from_cstr(None), s(&suffix), Out::from_slot(&mut slot)),
        ffi::unit_name_build_from_type(s(&bad), OptStr::from_cstr(None), 0, Out::from_slot(&mut slot)),
        ffi::unit_name_replace_instance_full(s(&bad), s(&bad), false, Out::from_slot(&mut slot)),
        ffi::unit_name_template(s(&bad), Out::from_slot(&mut slot)),
        ffi::unit_name_from_path_instance(s(&bad), s(&bad), s(&suffix), Out::from_slot(&mut slot)),
        ffi::unit_name_to_path(s(&bad), OptOut::from_slot(Some(&mut slot))),
        ffi::slice_build_parent_slice(s(&bad), Out::from_slot(&mut slot)),
        ffi::slice_build_subslice(s(&bad), s(&bad), Out::from_slot(&mut slot)),
    ];
    let (backslash, dots, short) = (c(b"foo\\"), c(b"/a/../b"), c(b"foo.mount"));
    codes.push(ffi::unit_name_unescape(s(&backslash), Out::from_slot(&mut slot)));
    codes.push(ffi::unit_name_path_escape(s(&dots), Out::from_slot(&mut slot)));
    codes.push(ffi::unit_name_path_unescape(s(&backslash), OptOut::from_slot(Some(&mut slot))));
    assert!(codes.iter().all(|&r| r == -EINVAL), "{codes:?}");
    assert_eq!(ffi::unit_name_hash_long(s(&short), Out::from_slot(&mut slot)), -EMSGSIZE);
    assert_eq!(slot.take(), Some(b"foo".to_vec()));
}
