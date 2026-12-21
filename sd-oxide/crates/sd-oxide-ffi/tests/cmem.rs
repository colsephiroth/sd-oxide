// SPDX-License-Identifier: LGPL-2.1-or-later
//! Tests of the boundary helpers on their own, and of the edges of
//! `extract_first_word()`'s C interface that upstream's test does not
//! reach.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used)]

use sd_oxide_ffi::cmem::{dup, ret_code, ret_opt_str, ret_ptr, ret_str, Arg, CursorArg, CursorSlot, OptStr, Out, RetSlot, EINVAL, ENOMEM};
use sd_oxide_ffi::extract_word::extract_first_word;
use std::ffi::CString;

fn out_of(r: Result<Vec<u8>, i32>, code: i32) -> (i32, Option<Vec<u8>>) {
    let mut slot = RetSlot::new();
    let mut out = Out::from_slot(&mut slot).take();
    let c = ret_str(code, r, &mut out);
    (c, slot.take())
}

#[test]
fn a_string_goes_out_whole() {
    assert_eq!(out_of(Ok(b"foo".to_vec()), 0), (0, Some(b"foo".to_vec())));
    assert_eq!(out_of(Ok(Vec::new()), 1), (1, Some(Vec::new())));
    let all: Vec<u8> = (1..=255).collect();
    assert_eq!(out_of(Ok(all.clone()), 7), (7, Some(all)));
}

#[test]
fn a_result_with_a_nul_is_an_error_not_a_shorter_string() {
    assert_eq!(out_of(Ok(b"foo\0bar".to_vec()), 0), (-EINVAL, None));
    assert_eq!(out_of(Ok(b"\0".to_vec()), 0), (-EINVAL, None));
    assert_eq!(dup(b"a\0").err(), Some(EINVAL));
    assert!(ret_ptr(b"a\0").is_none());
    assert!(ret_ptr(b"a").is_some());
}

#[test]
fn an_error_is_its_negative_errno_and_writes_nothing() {
    assert_eq!(out_of(Err(EINVAL), 0), (-EINVAL, None));
    assert_eq!(out_of(Err(ENOMEM), 1), (-ENOMEM, None));
    assert_eq!(ret_code(3, &Ok(Vec::new())), 3);
    assert_eq!(ret_code(3, &Err(EINVAL)), -EINVAL);
    assert_eq!(ret_opt_str(2, Ok(b"x".to_vec()), None), 2);
    assert_eq!(ret_opt_str(2, Err(EINVAL), None), -EINVAL);
}

#[test]
fn extract_first_word_after_the_last_word() {
    // "Bail early if called after last value or with no input": *p == NULL
    // gives 0, and *ret and *p are NULL.
    let mut cursor = CursorSlot::new(None);
    let mut ret = RetSlot::new();
    let r = extract_first_word(CursorArg::from_slot(&mut cursor), Out::from_slot(&mut ret), OptStr::from_cstr(None), 0);
    assert_eq!((r, cursor.offset(), ret.take()), (0, None, None));
}

#[test]
fn extract_first_word_leaves_the_cursor_at_a_syntax_error() {
    // "When parsing fails (because of an uneven number of quotes or
    // similar), leaves the pointer *p at the first invalid character."
    let input = CString::new("foo 'bar").unwrap();
    let mut cursor = CursorSlot::new(Some(&input));
    let mut ret = RetSlot::new();
    let unquote = 1 << 5;
    let call = |cursor: &mut CursorSlot<'_>, ret: &mut RetSlot| {
        extract_first_word(CursorArg::from_slot(cursor), Out::from_slot(ret), OptStr::from_cstr(None), unquote)
    };
    assert_eq!((call(&mut cursor, &mut ret), cursor.offset()), (1, Some(4)));
    assert_eq!(ret.take(), Some(b"foo".to_vec()));
    assert_eq!((call(&mut cursor, &mut ret), cursor.offset()), (-EINVAL, Some(8)));
    assert!(ret.is_null());
}
