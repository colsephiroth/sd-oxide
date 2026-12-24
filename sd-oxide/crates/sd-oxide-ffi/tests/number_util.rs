// SPDX-License-Identifier: LGPL-2.1-or-later
//! The C interface of the swapped parsing functions of `parse-util.c`,
//! `time-util.c` and `percent-util.c`: that a value goes out through `*ret`,
//! that a NULL `ret` where upstream allows one is accepted, and that a
//! failure returns a negative errno and writes nothing. The values
//! themselves are checked against v263 by upstream's `test-parse-util`,
//! `test-time-util` and `test-percent-util` under `-Dsd-oxide=true`; these
//! run under Miri, which checks the out-parameter writes for undefined
//! behaviour.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used)]

use sd_oxide_ffi::cmem::{OptOutV, OptStr, OutV, Str, EINVAL};
use sd_oxide_ffi::{parse_util, percent_util, time_util};
use std::ffi::CString;

fn c(x: &str) -> CString {
    CString::new(x).unwrap()
}

const USEC_PER_SEC: u64 = 1_000_000;

#[test]
fn parse_boolean_accepts_null_and_words() {
    assert_eq!(parse_util::parse_boolean(OptStr::from_cstr(Some(&c("yes")))), 1);
    assert_eq!(parse_util::parse_boolean(OptStr::from_cstr(Some(&c("no")))), 0);
    assert_eq!(parse_util::parse_boolean(OptStr::from_cstr(Some(&c("maybe")))), -EINVAL);
    // Upstream returns -EINVAL for NULL rather than asserting.
    assert_eq!(parse_util::parse_boolean(OptStr::from_cstr(None)), -EINVAL);
}

#[test]
fn parse_size_writes_the_value() {
    let mut v: u64 = 0;
    assert_eq!(parse_util::parse_size(Str::from_cstr(&c("1K")), 1024, OutV::from_mut(&mut v)), 0);
    assert_eq!(v, 1024);
    let mut v: u64 = 0;
    assert_eq!(parse_util::parse_size(Str::from_cstr(&c("1K")), 1000, OutV::from_mut(&mut v)), 0);
    assert_eq!(v, 1000);
    let mut v: u64 = 7;
    assert_eq!(parse_util::parse_size(Str::from_cstr(&c("nonsense")), 1024, OutV::from_mut(&mut v)), -EINVAL);
    assert_eq!(v, 7, "*size is left as it was on failure");
}

#[test]
fn safe_atou_and_atoi_and_null_ret() {
    let mut u: u32 = 0;
    assert_eq!(parse_util::safe_atou_full(Str::from_cstr(&c("42")), 0, OptOutV::from_mut(Some(&mut u))), 0);
    assert_eq!(u, 42);
    // ret_u may be NULL: just validates.
    assert_eq!(parse_util::safe_atou_full(Str::from_cstr(&c("42")), 0, OptOutV::<u32>::from_mut(None)), 0);
    assert_eq!(parse_util::safe_atou_full(Str::from_cstr(&c("x")), 0, OptOutV::<u32>::from_mut(None)), -EINVAL);

    let mut llu: u64 = 0;
    assert_eq!(
        parse_util::safe_atollu_full(Str::from_cstr(&c("4294967296")), 0, OptOutV::from_mut(Some(&mut llu))),
        0
    );
    assert_eq!(llu, 4_294_967_296);

    let mut i: i32 = 0;
    assert_eq!(parse_util::safe_atoi(Str::from_cstr(&c("-5")), OptOutV::from_mut(Some(&mut i))), 0);
    assert_eq!(i, -5);
}

#[test]
fn parse_mode_is_octal() {
    let mut m: u32 = 0;
    assert_eq!(parse_util::parse_mode(Str::from_cstr(&c("0644")), OptOutV::from_mut(Some(&mut m))), 0);
    assert_eq!(m, 0o644);
}

#[test]
fn parse_range_single_and_pair() {
    let (mut lo, mut hi): (u32, u32) = (0, 0);
    assert_eq!(parse_util::parse_range(OptStr::from_cstr(Some(&c("2-5"))), OutV::from_mut(&mut lo), OutV::from_mut(&mut hi)), 0);
    assert_eq!((lo, hi), (2, 5));
    let (mut lo, mut hi): (u32, u32) = (9, 9);
    assert_eq!(parse_util::parse_range(OptStr::from_cstr(Some(&c("7"))), OutV::from_mut(&mut lo), OutV::from_mut(&mut hi)), 0);
    assert_eq!((lo, hi), (7, 7), "a single number is both bounds");
    let (mut lo, mut hi): (u32, u32) = (1, 1);
    assert_eq!(parse_util::parse_range(OptStr::from_cstr(None), OutV::from_mut(&mut lo), OutV::from_mut(&mut hi)), -EINVAL);
    assert_eq!((lo, hi), (1, 1), "the bounds are left alone on failure");
}

#[test]
fn parse_sec_and_time_and_null_ret() {
    let mut t: u64 = 0;
    assert_eq!(time_util::parse_sec(Str::from_cstr(&c("1s")), OptOutV::from_mut(Some(&mut t))), 0);
    assert_eq!(t, USEC_PER_SEC);
    // ret may be NULL for parse_time/parse_sec.
    assert_eq!(time_util::parse_sec(Str::from_cstr(&c("1s")), OptOutV::<u64>::from_mut(None)), 0);

    let mut t: u64 = 0;
    assert_eq!(time_util::parse_time(Str::from_cstr(&c("2")), OptOutV::from_mut(Some(&mut t)), USEC_PER_SEC), 0);
    assert_eq!(t, 2 * USEC_PER_SEC, "the default unit is applied to a bare number");

    // parse_sec_def_infinity / parse_sec_fix_0 assert ret non-NULL.
    let mut t: u64 = 0;
    assert_eq!(time_util::parse_sec_def_infinity(Str::from_cstr(&c("1s")), OutV::from_mut(&mut t)), 0);
    assert_eq!(t, USEC_PER_SEC);
    let mut t: u64 = 123;
    assert_eq!(time_util::parse_sec_fix_0(Str::from_cstr(&c("0")), OutV::from_mut(&mut t)), 0);
    assert_eq!(t, u64::MAX, "parse_sec_fix_0 turns 0 into USEC_INFINITY");
}

#[test]
fn parse_gmtoff_null_ret_and_error() {
    // ret may be NULL; a value is checked by the upstream test.
    assert_eq!(time_util::parse_gmtoff(Str::from_cstr(&c("+01:00")), OptOutV::<i64>::from_mut(None)), 0);
    let mut off: i64 = -1;
    assert_eq!(time_util::parse_gmtoff(Str::from_cstr(&c("not a zone")), OptOutV::from_mut(Some(&mut off))), -EINVAL);
    assert_eq!(off, -1, "*ret is left alone on failure");
}

#[test]
fn parse_permyriad_returns_the_value() {
    assert_eq!(percent_util::parse_permyriad(Str::from_cstr(&c("100%"))), 10000);
    assert_eq!(percent_util::parse_permyriad_unbounded(Str::from_cstr(&c("100%"))), 10000);
    assert!(percent_util::parse_permyriad(Str::from_cstr(&c("nonsense"))) < 0);
}
