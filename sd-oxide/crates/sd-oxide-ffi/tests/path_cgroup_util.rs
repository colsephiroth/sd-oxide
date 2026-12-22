// SPDX-License-Identifier: LGPL-2.1-or-later
//! The C interface of the swapped predicates of `path-util.c` and the string
//! functions of `cgroup-util.c`: that predicates handle NULL, that a value or
//! string goes out through `*ret`, that a NULL out-parameter where upstream
//! allows one is accepted, and that the two-string functions write both or
//! neither. Values are checked against v263 by upstream's `test-path-util` and
//! `test-cgroup-util` under `-Dsd-oxide=true`; these run under Miri, which
//! checks the out-parameter writes and frees for undefined behaviour and leaks.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used)]

use sd_oxide_ffi::cgroup_util as cg;
use sd_oxide_ffi::cmem::{OptOut, OptStr, Out, OutV, RetSlot, Str};
use sd_oxide_ffi::path_util as pu;
use std::ffi::CString;

fn c(x: &str) -> CString {
    CString::new(x).unwrap()
}

// ---- path-util.c predicates ----

#[test]
fn path_predicates_handle_null_and_values() {
    assert!(pu::filename_is_valid(OptStr::from_cstr(Some(&c("foo")))));
    assert!(!pu::filename_is_valid(OptStr::from_cstr(Some(&c("foo/bar")))));
    assert!(!pu::filename_is_valid(OptStr::from_cstr(None)));

    assert!(pu::hidden_or_backup_file(Str::from_cstr(&c(".foo"))));
    assert!(!pu::hidden_or_backup_file(Str::from_cstr(&c("foo"))));

    assert!(pu::is_device_path(Str::from_cstr(&c("/dev/sda"))));
    assert!(!pu::is_device_path(Str::from_cstr(&c("/foo"))));

    assert!(pu::path_is_normalized(OptStr::from_cstr(Some(&c("/foo/bar")))));
    assert!(!pu::path_is_normalized(OptStr::from_cstr(Some(&c("/foo/../bar")))));
    assert!(!pu::path_is_normalized(OptStr::from_cstr(None)));

    assert!(pu::path_implies_directory(OptStr::from_cstr(Some(&c("/foo/")))));
    assert!(!pu::path_implies_directory(OptStr::from_cstr(Some(&c("/foo")))));
    assert!(!pu::path_implies_directory(OptStr::from_cstr(None)));

    assert!(pu::path_is_valid_full(OptStr::from_cstr(Some(&c("/foo/bar"))), false));
    assert!(!pu::path_is_valid_full(OptStr::from_cstr(Some(&c("/foo/../bar"))), false));
    assert!(pu::path_is_valid_full(OptStr::from_cstr(Some(&c("/foo/../bar"))), true));
    assert!(!pu::path_is_valid_full(OptStr::from_cstr(None), false));
}

// ---- cgroup-util.c ----

#[test]
fn cg_needs_escape_and_escape() {
    assert!(!cg::cg_needs_escape(OptStr::from_cstr(Some(&c("foo")))));
    assert!(cg::cg_needs_escape(OptStr::from_cstr(Some(&c("_foo")))));
    assert!(cg::cg_needs_escape(OptStr::from_cstr(None)));

    let mut slot = RetSlot::new();
    assert_eq!(cg::cg_escape(Str::from_cstr(&c("foo")), Out::from_slot(&mut slot)), 0);
    assert_eq!(slot.take(), Some(b"foo".to_vec()));

    let mut slot = RetSlot::new();
    assert_eq!(cg::cg_escape(Str::from_cstr(&c("_foo")), Out::from_slot(&mut slot)), 0);
    let got = slot.take().unwrap();
    assert!(got.starts_with(b"_"), "an underscore-prefixed name is escaped");
}

#[test]
fn cg_mask_round_trip_and_empty() {
    // Empty mask writes NULL.
    let mut slot = RetSlot::new();
    assert_eq!(cg::cg_mask_to_string(0, Out::from_slot(&mut slot)), 0);
    assert_eq!(slot.take(), None);

    // The empty string parses to the empty mask.
    let mut m: u32 = 0xdead;
    assert_eq!(cg::cg_mask_from_string(Str::from_cstr(&c("")), OutV::from_mut(&mut m)), 0);
    assert_eq!(m, 0);

    // A controller name parses to a non-zero mask and prints back containing it.
    let mut m: u32 = 0;
    assert_eq!(cg::cg_mask_from_string(Str::from_cstr(&c("cpu")), OutV::from_mut(&mut m)), 0);
    assert_ne!(m, 0);
    let mut slot = RetSlot::new();
    assert_eq!(cg::cg_mask_to_string(m, Out::from_slot(&mut slot)), 0);
    let s = slot.take().unwrap();
    assert!(s.windows(3).any(|w| w == b"cpu"), "printed mask names cpu");
}

#[test]
fn cg_split_spec_writes_both_or_neither() {
    // A bare path: no controller (NULL out), the path written.
    let mut cc = RetSlot::new();
    let mut pp = RetSlot::new();
    assert_eq!(
        cg::cg_split_spec(Str::from_cstr(&c("/foo")), OptOut::from_slot(Some(&mut cc)), OptOut::from_slot(Some(&mut pp))),
        0
    );
    assert_eq!(cc.take(), None, "no controller in a bare path");
    assert_eq!(pp.take(), Some(b"/foo".to_vec()));

    // Both out-parameters may be NULL.
    assert_eq!(cg::cg_split_spec(Str::from_cstr(&c("/foo")), OptOut::from_slot(None), OptOut::from_slot(None)), 0);

    // An invalid spec: negative, nothing written.
    let mut cc = RetSlot::new();
    let mut pp = RetSlot::new();
    let r = cg::cg_split_spec(Str::from_cstr(&c("cpu:bar")), OptOut::from_slot(Some(&mut cc)), OptOut::from_slot(Some(&mut pp)));
    assert!(r < 0, "a relative path in a spec is rejected");
    assert_eq!(cc.take(), None);
    assert_eq!(pp.take(), None);
}

#[test]
fn cg_path_get_unit_and_owner() {
    // unit + optional subgroup, both out-params nullable.
    let mut unit = RetSlot::new();
    let mut sub = RetSlot::new();
    let r = cg::cg_path_get_unit_full(
        Str::from_cstr(&c("/system.slice/foo.service")),
        OptOut::from_slot(Some(&mut unit)),
        OptOut::from_slot(Some(&mut sub)),
    );
    assert_eq!(r, 0);
    assert_eq!(unit.take(), Some(b"foo.service".to_vec()));
    assert_eq!(sub.take(), None, "no subgroup here");

    // ret_unit may be NULL (ret_subgroup present).
    let mut sub = RetSlot::new();
    assert_eq!(
        cg::cg_path_get_unit_full(Str::from_cstr(&c("/system.slice/foo.service")), OptOut::from_slot(None), OptOut::from_slot(Some(&mut sub))),
        0
    );
    assert_eq!(sub.take(), None);

    // owner uid out-param (asserted non-NULL).
    let mut uid: u32 = 0;
    let r = cg::cg_path_get_owner_uid(Str::from_cstr(&c("/user.slice/user-1000.slice")), OutV::from_mut(&mut uid));
    assert_eq!(r, 0);
    assert_eq!(uid, 1000);
}
