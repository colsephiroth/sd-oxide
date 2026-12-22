// SPDX-License-Identifier: LGPL-2.1-or-later
//! The decisions of systemd v263's `src/libsystemd/sd-login/sd-login.c`
//! in the functions that read the files logind and machined keep under
//! `/run/systemd`: which file a user, session, seat or machine has, and
//! what the value of a key in it amounts to; and in the functions that
//! take a process: what its `cgroup` file in `/proc` says about its
//! session, unit, slice, machine and user. [`crate::sd_login`] reads the
//! files and the directories and calls these.
//!
//! A file's key is passed in as the outcome of [`lookup`]: `Err` with an
//! errno value when the file could not be read or parsed, `Ok(None)` where
//! upstream's variable stays `NULL` (the key is absent, or nothing follows
//! its `=`), else the value.
//!
//! The code sits in `verus!` and is checked by [Verus]. Verus proves, for
//! all inputs:
//!
//! - nothing here panics;
//! - [`uid_file`], [`session_file`], [`seat_file`], [`machine_file`] and
//!   [`machine_class_file`]: a name that is returned is one file name
//!   ([`inside`]): not empty, not `.` or `..`, without a slash. So the file
//!   that is read is directly in its directory, whatever the caller
//!   passed. (The seat of the caller's own session does not come through
//!   here: see `sd_login`);
//! - every error is an errno value from 1 to 4095;
//! - a user id is never one of the two that mean "none";
//!   [`parse_ifindex`] returns a number above zero; a pid is above zero;
//! - [`seat_sessions`]: when user ids are returned there is one for each
//!   session;
//! - [`uid_array`]: the list is exactly the words of the value, each once,
//!   where it first stands;
//! - [`pid_dir`]: the directory of `/proc` that is read is `self` for pid 0
//!   and else the decimal of the pid that was passed, one name;
//! - [`pid_path`]: the control group of a process is the one its file has
//!   ([`group_of`]); [`pid_cgroup`] returns that and `/` for the empty one,
//!   and [`pid_unit_cgroup`] the start of it;
//! - [`fdinfo_pid`]: the process of a pidfd is the one in the `Pid` field
//!   of its `fdinfo` file; [`pidfd_verify`] accepts only the same process.
//!
//! Not proved: that the values, the choice between the errno values, and
//! the words a value is split into are upstream's. That is what
//! `login_differential` tests against the library of 263.
//!
//! To check: `tools/verus.sh`.
//!
//! [Verus]: https://github.com/verus-lang/verus
// Verus proves the indexing in bounds.
#![forbid(unsafe_code)]
#![allow(
    clippy::indexing_slicing,
    clippy::needless_range_loop,
    clippy::manual_range_contains,
    clippy::collapsible_else_if,
    clippy::collapsible_if,
    clippy::nonminimal_bool,
    clippy::needless_return,
    clippy::question_mark,
    clippy::len_zero,
    clippy::collapsible_match,
    clippy::single_match,
    clippy::byte_char_slices,
    clippy::manual_map,
    clippy::type_complexity,
    clippy::vec_init_then_push
)]

#[cfg(verus_keep_ghost)]
use crate::daemon::is_errno;
use crate::daemon::{env_u32, env_u64, errno_of, pid_of};
use sd_unit_file::cgroup::{self, session_id_valid};
use sd_unit_file::command::filename_is_valid;
#[cfg(verus_keep_ghost)]
use sd_unit_file::command::filename_is_valid_spec;
use sd_unit_file::env_file::parse;
use sd_unit_file::lexer::read_line;
#[cfg(verus_keep_ghost)]
use sd_unit_file::lexer::{content_end, eol_end};
#[cfg(verus_keep_ghost)]
use sd_unit_file::parse::plain_decimal;
use sd_unit_file::parse::{hostname_is_valid, parse_boolean, parse_uid, safe_atoi};
use sd_unit_file::words::{extract, opts, split, Extracted};
#[cfg(verus_keep_ghost)]
use sd_unit_file::words::{extract_spec, lemma_extract, opts_spec, split_spec, words_view, ExtractError, Step};
#[cfg(verus_keep_ghost)]
use sd_verified::ascii::{has_prefix, skip_blank, ws_spec};
use sd_verified::ascii::{is_ws, skip_blanks, starts_with};
use sd_verified::bytes::{bytes_eq, ends_with, find_first, to_vec, uniq};
#[cfg(verus_keep_ghost)]
use sd_verified::bytes::{index, lemma_index, no_dups, uniq_spec, views};
use sd_verified::num::number;
#[cfg(verus_keep_ghost)]
use sd_verified::num::{digit_spec, digits_spec, digits_value, lemma_digits_round_trip};
use sd_verified::utf8::utf8_valid;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

pub const ENOENT: i32 = 2;

pub const EIO: i32 = 5;

pub const ENXIO: i32 = 6;

pub const ENOMEM: i32 = 12;

pub const EINVAL: i32 = 22;

pub const ERANGE: i32 = 34;

pub const ENODATA: i32 = 61;

pub const EBADMSG: i32 = 74;

pub const EUCLEAN: i32 = 117;

pub const ESRCH: i32 = 3;

pub const EUNATCH: i32 = 49;

pub const ENOBUFS: i32 = 105;

pub const ENOMEDIUM: i32 = 123;

pub const EBADF: i32 = 9;

pub const ENOTTY: i32 = 25;

pub const ENOSYS: i32 = 38;

pub const EREMOTE: i32 = 66;

/// One file name: joined to a directory it names a file directly in it.
pub open spec fn inside(name: Seq<u8>) -> bool {
    &&& name.len() > 0
    &&& !(name.len() == 1 && name[0] == b'.')
    &&& !(name.len() == 2 && name[0] == b'.' && name[1] == b'.')
    &&& forall|k: int| 0 <= k < name.len() ==> name[k] != b'/'
}

// ---------------------------------------------------------------------------
// Names and numbers.
// ---------------------------------------------------------------------------
/// `uid_is_valid()`: neither `(uid_t) -1` nor `(uint16_t) -1`.
pub fn uid_is_valid(uid: u32) -> (r: bool)
    ensures
        r == (uid != 0xffff_ffff && uid != 0xffff),
{
    uid != 0xffff_ffff && uid != 0xffff
}

/// `parse_ifindex()`: an `int` above zero.
// port: src/basic/parse-util.c parse_ifindex tested=login_differential
pub fn parse_ifindex(s: &[u8]) -> (r: Result<i32, i32>)
    ensures
        match r {
            Ok(i) => i > 0,
            Err(e) => is_errno(e),
        },
{
    match safe_atoi(s, -0x8000_0000, 0x7fff_ffff) {
        Ok(v) => if v <= 0 {
            Err(EINVAL)
        } else {
            Ok(v as i32)
        },
        Err(e) => Err(errno_of(e)),
    }
}

// ---------------------------------------------------------------------------
// Which file.
// ---------------------------------------------------------------------------
/// A number in decimal is one file name.
proof fn lemma_decimal_inside(v: int)
    requires
        0 <= v,
    ensures
        inside(digits_spec(v, 10)),
{
    let d = digits_spec(v, 10);
    lemma_digits_round_trip(v, 10);
    assert forall|k: int| 0 <= k < d.len() implies d[k] != b'/' && d[k] != b'.' by {
        assert(digit_spec(d[k]) < 10);
    }
}

/// `file_of_uid()`: the name of a user's file in `/run/systemd/users`.
// port: src/libsystemd/sd-login/sd-login.c file_of_uid tested=login_differential
pub fn uid_file(uid: u32) -> (r: Result<Vec<u8>, i32>)
    ensures
        match r {
            Ok(name) => inside(name@),
            Err(e) => e == EINVAL,
        },
{
    if !uid_is_valid(uid) {
        return Err(EINVAL);
    }
    let name = number(uid as u64, 10);
    proof {
        lemma_decimal_inside(uid as int);
    }
    Ok(name)
}

/// `file_of_session()` for a session that is named: the name of its file
/// in `/run/systemd/sessions`. The caller's own session, which upstream
/// takes for `NULL`, is found in `sd_login`, which can read `/proc`.
// port: src/libsystemd/sd-login/sd-login.c file_of_session tested=login_differential
pub fn session_file(session: &[u8]) -> (r: Result<Vec<u8>, i32>)
    ensures
        match r {
            Ok(name) => inside(name@) && name@ == session@,
            Err(e) => e == EINVAL,
        },
{
    if !session_id_valid(session) {
        return Err(EINVAL);
    }
    Ok(to_vec(session))
}

/// `file_of_seat()` for a seat that is named: the name of its file in
/// `/run/systemd/seats`. The seat of the caller's session, which upstream
/// takes for `NULL`, is found in `sd_login`.
// port: src/libsystemd/sd-login/sd-login.c file_of_seat tested=login_differential
pub fn seat_file(seat: &[u8]) -> (r: Result<Vec<u8>, i32>)
    ensures
        match r {
            Ok(name) => inside(name@) && name@ == seat@,
            Err(e) => e == EINVAL,
        },
{
    if !filename_is_valid(seat) {
        return Err(EINVAL);
    }
    assert(filename_is_valid_spec(seat@));
    assert(seat@.len() == 1 && seat@[0] == b'.' ==> seat@ =~= seq![b'.']);
    assert(seat@.len() == 2 && seat@[0] == b'.' && seat@[1] == b'.' ==> seat@ =~= seq![b'.', b'.']);
    Ok(to_vec(seat))
}

/// The name of a machine's file in `/run/systemd/machines`.
pub fn machine_file(machine: &[u8]) -> (r: Result<Vec<u8>, i32>)
    ensures
        match r {
            Ok(name) => inside(name@) && name@ == machine@,
            Err(e) => e == EINVAL,
        },
{
    if !hostname_is_valid(machine) {
        return Err(EINVAL);
    }
    Ok(to_vec(machine))
}

/// The file `sd_machine_get_class()` reads, or `None` for `.host`, the
/// host itself, whose class is `host` without a file.
pub fn machine_class_file(machine: &[u8]) -> (r: Result<Option<Vec<u8>>, i32>)
    ensures
        match r {
            Ok(Some(name)) => inside(name@),
            Ok(None) => true,
            Err(e) => e == EINVAL,
        },
{
    let host = [b'.', b'h', b'o', b's', b't'];
    if bytes_eq(machine, &host) {
        return Ok(None);
    }
    match machine_file(machine) {
        Ok(name) => Ok(Some(name)),
        Err(e) => Err(e),
    }
}

// ---------------------------------------------------------------------------
// A key of a file.
// ---------------------------------------------------------------------------
fn has_nul(s: &[u8]) -> bool {
    let mut i: usize = 0;
    while i < s.len()
        invariant
            i <= s.len(),
        decreases s.len() - i,
    {
        if s[i] == 0 {
            return true;
        }
        i += 1;
    }
    false
}

/// `parse_env_file()` for one key of a file that was read, or was not:
/// `file` is its contents or the errno value of reading it. The last
/// assignment to the key counts. A NUL byte in the file is `EBADMSG`
/// (`read_full_stream_full()`); a key or a value anywhere in it that is
/// not valid UTF-8 is `EINVAL`.
// port: src/basic/env-file.c parse_env_file_push tested=login_differential
// port: src/basic/env-file.c check_utf8ness_and_warn tested=login_differential
pub fn lookup(file: &Result<Vec<u8>, i32>, key: &[u8]) -> (r: Result<Option<Vec<u8>>, i32>)
    ensures
        r matches Err(e) ==> is_errno(e),
{
    match file {
        Err(e) => Err(errno_of(*e)),
        Ok(contents) => {
            if has_nul(contents.as_slice()) {
                return Err(EBADMSG);
            }
            let l = parse(contents.as_slice());
            let mut found: Option<Vec<u8>> = None;
            let mut i: usize = 0;
            while i < l.len()
                invariant
                    i <= l.len(),
                decreases l.len() - i,
            {
                if !utf8_valid(l[i].key.as_slice()) {
                    return Err(EINVAL);
                }
                match &l[i].value {
                    Some(v) => {
                        if !utf8_valid(v.as_slice()) {
                            return Err(EINVAL);
                        }
                    },
                    None => {},
                }
                if bytes_eq(l[i].key.as_slice(), key) {
                    found = match &l[i].value {
                        Some(v) => Some(to_vec(v.as_slice())),
                        None => None,
                    };
                }
                i += 1;
            }
            Ok(found)
        },
    }
}

/// A value that has to be there: a file that does not exist is `ENXIO`,
/// and a value that is absent or empty is `empty`.
fn required(v: Result<Option<Vec<u8>>, i32>, empty: i32) -> (r: Result<Vec<u8>, i32>)
    requires
        is_errno(empty),
        v matches Err(e) ==> is_errno(e),
    ensures
        match r {
            Ok(s) => s.len() > 0,
            Err(e) => is_errno(e),
        },
{
    match v {
        Err(e) => if e == ENOENT {
            Err(ENXIO)
        } else {
            Err(e)
        },
        Ok(None) => Err(empty),
        Ok(Some(s)) => if s.len() == 0 {
            Err(empty)
        } else {
            Ok(s)
        },
    }
}

/// The words of a value that is a list: what stands between white space,
/// with `EXTRACT_RETAIN_ESCAPE`.
pub open spec fn split_words(s: Seq<u8>) -> Result<Seq<Seq<u8>>, ExtractError> {
    split_spec(s, seq![b' ', b'\t', b'\n', b'\r'], opts_spec(0x80))
}

/// Every value can be split into such words.
pub proof fn lemma_split_words(s: Seq<u8>)
    ensures
        split_words(s) is Ok,
    decreases s.len(),
{
    let seps = seq![b' ', b'\t', b'\n', b'\r'];
    let o = opts_spec(0x80);
    assert(0x80u16 & 128 != 0 && 0x80u16 & 16 == 0 && 0x80u16 & 32 == 0) by (bit_vector);
    lemma_extract(s, seps, o);
    match extract_spec(s, seps, o) {
        Step::Done { word: Some(w), next: Some(j) } => {
            if 0 < j <= s.len() {
                lemma_split_words(s.skip(j));
            }
        },
        _ => {},
    }
}

/// `strv_split()` with the default separators: the words between white
/// space, a backslash being a character like any other
/// (`EXTRACT_RETAIN_ESCAPE`). Upstream takes every failure of it for a
/// lack of memory; with these flags the extraction has none.
// port: src/basic/strv.c strv_split tested=login_differential
fn words(s: &[u8]) -> (r: Result<Vec<Vec<u8>>, i32>)
    ensures
        r matches Ok(l) && split_words(s@) == Ok::<_, ExtractError>(views(l@)),
{
    proof {
        lemma_split_words(s@);
    }
    let ws = [b' ', b'\t', b'\n', b'\r'];
    // EXTRACT_RETAIN_ESCAPE = 1 << 7
    let o = opts(0x80);
    assert(ws@ =~= seq![b' ', b'\t', b'\n', b'\r']);
    match split(s, &ws, &o) {
        Ok(l) => {
            assert(words_view(l@) =~= views(l@));
            Ok(l)
        },
        Err(_) => Err(ENOMEM),
    }
}

/// `string_contains_word()` with the default separators: whether `word`
/// is one of the words of `s`. It stops at the word, so what follows it
/// is not looked at.
// port: src/basic/string-util.c string_contains_word_strv partial
fn contains_word(s: &[u8], word: &[u8]) -> (r: Result<bool, i32>)
    ensures
        r matches Err(e) ==> e == EINVAL,
{
    let ws = [b' ', b'\t', b'\n', b'\r'];
    let o = opts(0);
    let mut pos: usize = 0;
    loop
        invariant
            pos <= s.len(),
        decreases s.len() - pos,
    {
        let rest = slice_subrange(s, pos, s.len());
        match extract(rest, &ws, &o) {
            Extracted::Failed { .. } => return Err(EINVAL),
            Extracted::Done { word: None, .. } => return Ok(false),
            Extracted::Done { word: Some(w), next } => {
                if bytes_eq(w.as_slice(), word) {
                    return Ok(true);
                }
                match next {
                    None => return Ok(false),
                    Some(j) => {
                        if j == 0 {
                            return Ok(false);
                        }
                        pos += j;
                    },
                }
            },
        }
    }
}

// ---------------------------------------------------------------------------
// Users.
// ---------------------------------------------------------------------------
/// `sd_uid_get_state()` from `STATE`: a user without a file is `offline`.
pub fn uid_state(state: Result<Option<Vec<u8>>, i32>) -> (r: Result<Vec<u8>, i32>)
    requires
        state matches Err(e) ==> is_errno(e),
    ensures
        match r {
            Ok(s) => s.len() > 0,
            Err(e) => is_errno(e),
        },
{
    match state {
        Err(e) => if e == ENOENT {
            let mut v: Vec<u8> = Vec::new();
            v.push(b'o');
            v.push(b'f');
            v.push(b'f');
            v.push(b'l');
            v.push(b'i');
            v.push(b'n');
            v.push(b'e');
            Ok(v)
        } else {
            Err(e)
        },
        Ok(None) => Err(EIO),
        Ok(Some(s)) => if s.len() == 0 {
            Err(EIO)
        } else {
            Ok(s)
        },
    }
}

/// `sd_uid_get_display()` from `DISPLAY`: the user's display session.
pub fn uid_display(display: Result<Option<Vec<u8>>, i32>) -> (r: Result<Vec<u8>, i32>)
    requires
        display matches Err(e) ==> is_errno(e),
    ensures
        match r {
            Ok(s) => s.len() > 0,
            Err(e) => is_errno(e),
        },
{
    match display {
        Err(e) => if e == ENOENT {
            Err(ENODATA)
        } else {
            Err(e)
        },
        Ok(None) => Err(ENODATA),
        Ok(Some(s)) => if s.len() == 0 {
            Err(ENODATA)
        } else {
            Ok(s)
        },
    }
}

/// `sd_uid_get_login_time()` from `STATE` and `REALTIME`: only a user
/// that is `active` or `online` has a login time.
pub fn uid_login_time(state: Result<Option<Vec<u8>>, i32>, realtime: Result<Option<Vec<u8>>, i32>) -> (r: Result<u64, i32>)
    requires
        state matches Err(e) ==> is_errno(e),
        realtime matches Err(e) ==> is_errno(e),
    ensures
        r matches Err(e) ==> is_errno(e),
{
    let s = match required(state, EIO) {
        Ok(s) => s,
        Err(e) => return Err(e),
    };
    let rt = match required(realtime, EIO) {
        Ok(s) => s,
        Err(e) => return Err(e),
    };
    let active = [b'a', b'c', b't', b'i', b'v', b'e'];
    let online = [b'o', b'n', b'l', b'i', b'n', b'e'];
    if !bytes_eq(s.as_slice(), &active) && !bytes_eq(s.as_slice(), &online) {
        return Err(ENXIO);
    }
    env_u64(rt.as_slice())
}

/// `sd_uid_is_on_seat()` from the seat's `ACTIVE_UID` or `UIDS`: whether
/// the user id is one of its words. A seat without a file has nobody.
pub fn uid_on_seat(uid: u32, content: Result<Option<Vec<u8>>, i32>) -> (r: Result<bool, i32>)
    requires
        content matches Err(e) ==> is_errno(e),
    ensures
        r matches Err(e) ==> is_errno(e),
{
    match content {
        Err(e) => if e == ENOENT {
            Ok(false)
        } else {
            Err(e)
        },
        Ok(None) => Ok(false),
        Ok(Some(s)) => {
            if s.len() == 0 {
                return Ok(false);
            }
            let word = number(uid as u64, 10);
            contains_word(s.as_slice(), word.as_slice())
        },
    }
}

/// `uid_get_array()`: the words of a key of a user's file, each once.
/// `None` is upstream's `NULL` list, for a user without a file and for an
/// absent or empty value.
// port: src/libsystemd/sd-login/sd-login.c uid_get_array tested=login_differential
pub fn uid_array(value: Result<Option<Vec<u8>>, i32>) -> (r: Result<Option<Vec<Vec<u8>>>, i32>)
    requires
        value matches Err(e) ==> is_errno(e),
    ensures
        match value {
            Err(e) => if e == ENOENT {
                r == Ok::<Option<Vec<Vec<u8>>>, i32>(None)
            } else {
                r == Err::<Option<Vec<Vec<u8>>>, i32>(e)
            },
            Ok(Some(s)) if s.len() > 0 => {
                &&& r matches Ok(Some(l))
                &&& no_dups(views(l@))
                &&& split_words(s@) matches Ok(w) && views(l@) == uniq_spec(w)
            },
            Ok(_) => r == Ok::<Option<Vec<Vec<u8>>>, i32>(None),
        },
{
    match value {
        Err(e) => if e == ENOENT {
            Ok(None)
        } else {
            Err(e)
        },
        Ok(None) => Ok(None),
        Ok(Some(s)) => {
            if s.len() == 0 {
                return Ok(None);
            }
            match words(s.as_slice()) {
                Ok(l) => Ok(Some(uniq(&l))),
                Err(e) => Err(e),
            }
        },
    }
}

// ---------------------------------------------------------------------------
// Sessions.
// ---------------------------------------------------------------------------
/// `sd_session_is_active()` and `sd_session_is_remote()` from `ACTIVE`
/// and `REMOTE`; `empty` is what an absent or empty value gives, `EIO`
/// for the first and `ENODATA` for the second. Also `seat_get_can()`.
// port: src/libsystemd/sd-login/sd-login.c seat_get_can tested=login_differential
pub fn boolean(value: Result<Option<Vec<u8>>, i32>, empty: i32) -> (r: Result<bool, i32>)
    requires
        is_errno(empty),
        value matches Err(e) ==> is_errno(e),
    ensures
        r matches Err(e) ==> is_errno(e),
{
    match required(value, empty) {
        Ok(s) => match parse_boolean(s.as_slice()) {
            Some(b) => Ok(b),
            None => Err(EINVAL),
        },
        Err(e) => Err(e),
    }
}

/// `session_get_string()`: a key of a session's file that is `ENODATA`
/// when absent or empty. `sd_session_get_state()` is the same with `EIO`.
// port: src/libsystemd/sd-login/sd-login.c session_get_string tested=login_differential
pub fn string(value: Result<Option<Vec<u8>>, i32>, empty: i32) -> (r: Result<Vec<u8>, i32>)
    requires
        is_errno(empty),
        value matches Err(e) ==> is_errno(e),
    ensures
        match r {
            Ok(s) => s.len() > 0,
            Err(e) => is_errno(e),
        },
{
    required(value, empty)
}

/// `sd_session_get_uid()` from `UID`.
pub fn session_uid(value: Result<Option<Vec<u8>>, i32>) -> (r: Result<u32, i32>)
    requires
        value matches Err(e) ==> is_errno(e),
    ensures
        match r {
            Ok(uid) => uid != 0xffff_ffff && uid != 0xffff,
            Err(e) => is_errno(e),
        },
{
    match required(value, EIO) {
        Ok(s) => parse_uid(s.as_slice()),
        Err(e) => Err(e),
    }
}

/// `sd_session_get_start_time()` from `REALTIME`.
pub fn session_start_time(value: Result<Option<Vec<u8>>, i32>) -> (r: Result<u64, i32>)
    requires
        value matches Err(e) ==> is_errno(e),
    ensures
        r matches Err(e) ==> is_errno(e),
{
    match required(value, EIO) {
        Ok(s) => env_u64(s.as_slice()),
        Err(e) => Err(e),
    }
}

/// `sd_session_get_vt()` from `VTNR`.
pub fn session_vt(value: Result<Option<Vec<u8>>, i32>) -> (r: Result<u32, i32>)
    requires
        value matches Err(e) ==> is_errno(e),
    ensures
        r matches Err(e) ==> is_errno(e),
{
    match required(value, ENODATA) {
        Ok(s) => env_u32(s.as_slice()),
        Err(e) => Err(e),
    }
}

/// `sd_session_get_leader()` from `LEADER`.
pub fn session_leader(value: Result<Option<Vec<u8>>, i32>) -> (r: Result<i32, i32>)
    requires
        value matches Err(e) ==> is_errno(e),
    ensures
        match r {
            Ok(pid) => pid > 0,
            Err(e) => is_errno(e),
        },
{
    match required(value, ENODATA) {
        Ok(s) => pid_of(env_u64(s.as_slice())),
        Err(e) => Err(e),
    }
}

/// `sd_session_get_extra_device_access()` from `EXTRA_DEVICE_ACCESS`:
/// its words, or `None`, upstream's `NULL` list, when it is absent or
/// empty.
pub fn session_extra_device_access(value: Result<Option<Vec<u8>>, i32>) -> (r: Result<Option<Vec<Vec<u8>>>, i32>)
    requires
        value matches Err(e) ==> is_errno(e),
    ensures
        r matches Err(e) ==> is_errno(e),
{
    match value {
        Err(e) => if e == ENOENT {
            Err(ENXIO)
        } else {
            Err(e)
        },
        Ok(None) => Ok(None),
        Ok(Some(s)) => {
            if s.len() == 0 {
                return Ok(None);
            }
            match words(s.as_slice()) {
                Ok(l) => Ok(Some(l)),
                Err(e) => Err(e),
            }
        },
    }
}

// ---------------------------------------------------------------------------
// Seats.
// ---------------------------------------------------------------------------
/// What `sd_seat_get_active()` returns: the session and the user id, each
/// only if asked for.
pub struct SeatActive {
    pub session: Option<Vec<u8>>,
    pub uid: Option<u32>,
}

/// `sd_seat_get_active()` from `ACTIVE` and `ACTIVE_UID`. What is asked
/// for has to be there; what is not asked for is not looked at.
pub fn seat_active(
    active: Result<Option<Vec<u8>>, i32>,
    active_uid: Result<Option<Vec<u8>>, i32>,
    want_session: bool,
    want_uid: bool,
) -> (r: Result<SeatActive, i32>)
    requires
        active matches Err(e) ==> is_errno(e),
        active_uid matches Err(e) ==> is_errno(e),
    ensures
        match r {
            Ok(a) => (want_session <==> a.session.is_some()) && (want_uid <==> a.uid.is_some()),
            Err(e) => is_errno(e),
        },
{
    let s = match active {
        Ok(s) => s,
        Err(e) => return Err(if e == ENOENT {
            ENXIO
        } else {
            e
        }),
    };
    let t = match active_uid {
        Ok(t) => t,
        Err(e) => return Err(if e == ENOENT {
            ENXIO
        } else {
            e
        }),
    };
    if want_session && s.is_none() {
        return Err(ENODATA);
    }
    if want_uid && t.is_none() {
        return Err(ENODATA);
    }
    let uid = if want_uid {
        match t {
            Some(t) => match parse_uid(t.as_slice()) {
                Ok(uid) => Some(uid),
                Err(e) => return Err(e),
            },
            None => None,
        }
    } else {
        None
    };
    Ok(SeatActive { session: if want_session {
        s
    } else {
        None
    }, uid })
}

/// What `sd_seat_get_sessions()` returns. The function's own result is
/// the number of `sessions`, 0 for `None`.
pub struct SeatSessions {
    /// The words of `SESSIONS`; `None`, upstream's `NULL`, without it.
    pub sessions: Option<Vec<Vec<u8>>>,
    /// The words of `UIDS` as user ids, if asked for and there.
    pub uids: Option<Vec<u32>>,
}

pub open spec fn count(l: Option<Vec<Vec<u8>>>) -> int {
    match l {
        Some(l) => l.len() as int,
        None => 0,
    }
}

/// `sd_seat_get_sessions()` from `SESSIONS` and `UIDS`. With user ids
/// asked for, there have to be as many as sessions: `EUCLEAN` if not.
pub fn seat_sessions(
    sessions: Result<Option<Vec<u8>>, i32>,
    uids: Result<Option<Vec<u8>>, i32>,
    want_uids: bool,
) -> (r: Result<SeatSessions, i32>)
    requires
        sessions matches Err(e) ==> is_errno(e),
        uids matches Err(e) ==> is_errno(e),
    ensures
        match r {
            Ok(s) => s.uids matches Some(u) ==> u.len() == count(s.sessions),
            Err(e) => is_errno(e),
        },
{
    let session_line = match sessions {
        Ok(s) => s,
        Err(e) => return Err(if e == ENOENT {
            ENXIO
        } else {
            e
        }),
    };
    let uid_line = match uids {
        Ok(t) => t,
        Err(e) => return Err(if e == ENOENT {
            ENXIO
        } else {
            e
        }),
    };
    let list = match session_line {
        Some(s) => match words(s.as_slice()) {
            Ok(l) => Some(l),
            Err(e) => return Err(e),
        },
        None => None,
    };
    let n_sessions = match &list {
        Some(l) => l.len(),
        None => 0,
    };
    let ids = if want_uids {
        match uid_line {
            Some(line) => {
                let ws = [b' ', b'\t', b'\n', b'\r'];
                let o = opts(0);
                let mut out: Vec<u32> = Vec::new();
                let mut pos: usize = 0;
                loop
                    invariant
                        pos <= line.len(),
                    decreases line.len() - pos,
                {
                    let rest = slice_subrange(line.as_slice(), pos, line.len());
                    match extract(rest, &ws, &o) {
                        Extracted::Failed { .. } => return Err(EINVAL),
                        Extracted::Done { word: None, .. } => break ,
                        Extracted::Done { word: Some(w), next } => {
                            match parse_uid(w.as_slice()) {
                                Ok(uid) => out.push(uid),
                                Err(e) => return Err(e),
                            }
                            match next {
                                None => break ,
                                Some(j) => {
                                    if j == 0 {
                                        break ;
                                    }
                                    pos += j;
                                },
                            }
                        },
                    }
                }
                if out.len() != n_sessions {
                    return Err(EUCLEAN);
                }
                Some(out)
            },
            None => None,
        }
    } else {
        None
    };
    Ok(SeatSessions { sessions: list, uids: ids })
}

// ---------------------------------------------------------------------------
// Machines.
// ---------------------------------------------------------------------------
/// `sd_machine_get_class()` from `CLASS`; `None` stands for `.host`.
pub fn machine_class(value: Option<Result<Option<Vec<u8>>, i32>>) -> (r: Result<Vec<u8>, i32>)
    requires
        value matches Some(Err(e)) ==> is_errno(e),
    ensures
        r matches Err(e) ==> is_errno(e),
{
    match value {
        None => {
            let mut v: Vec<u8> = Vec::new();
            v.push(b'h');
            v.push(b'o');
            v.push(b's');
            v.push(b't');
            Ok(v)
        },
        Some(Err(e)) => if e == ENOENT {
            Err(ENXIO)
        } else {
            Err(e)
        },
        Some(Ok(None)) => Err(EIO),
        Some(Ok(Some(s))) => Ok(s),
    }
}

/// `sd_machine_get_ifindices()` from `NETIF`: its words as interface
/// indices; `None`, upstream's `NULL`, without it. A word that is no
/// number is `EUCLEAN`, to tell it from a bad machine name.
pub fn machine_ifindices(value: Result<Option<Vec<u8>>, i32>) -> (r: Result<Option<Vec<i32>>, i32>)
    requires
        value matches Err(e) ==> is_errno(e),
    ensures
        match r {
            Ok(Some(l)) => forall|k: int| 0 <= k < l.len() ==> l[k] > 0,
            Ok(None) => true,
            Err(e) => is_errno(e),
        },
{
    let line = match value {
        Ok(Some(s)) => s,
        Ok(None) => return Ok(None),
        Err(e) => return Err(if e == ENOENT {
            ENXIO
        } else {
            e
        }),
    };
    let tt = match words(line.as_slice()) {
        Ok(l) => l,
        Err(e) => return Err(e),
    };
    let mut out: Vec<i32> = Vec::new();
    let mut i: usize = 0;
    while i < tt.len()
        invariant
            i <= tt.len(),
            forall|k: int| 0 <= k < out.len() ==> out[k] > 0,
        decreases tt.len() - i,
    {
        match parse_ifindex(tt[i].as_slice()) {
            Ok(ind) => out.push(ind),
            Err(e) => return Err(if e == EINVAL {
                EUCLEAN
            } else {
                e
            }),
        }
        i += 1;
    }
    Ok(Some(out))
}

/// Whether `sd_get_machine_names()` lists a file of
/// `/run/systemd/machines`: not the `unit:` links, and only names a
/// machine can have.
pub fn machine_listed(name: &[u8]) -> (r: bool)
    ensures
        r ==> inside(name@),
{
    if name.len() >= 5 && name[0] == b'u' && name[1] == b'n' && name[2] == b'i' && name[3] == b't' && name[4] == b':' {
        return false;
    }
    hostname_is_valid(name)
}

// ---------------------------------------------------------------------------
// Processes: the control group of a process and what its path says.
// ---------------------------------------------------------------------------
/// `LONG_LINE_MAX`
pub const LONG_LINE_MAX: usize = 1024 * 1024;

/// `procfs_file_alloca()`: the directory of a process in `/proc`, `self`
/// for pid 0. A pid below zero is refused, as the public functions do.
pub fn pid_dir(pid: i32) -> (r: Result<Vec<u8>, i32>)
    ensures
        match r {
            Ok(name) => {
                &&& inside(name@)
                &&& pid >= 0
                &&& name@ == if pid == 0 {
                    seq![b's', b'e', b'l', b'f']
                } else {
                    digits_spec(pid as int, 10)
                }
            },
            Err(e) => pid < 0 && e == EINVAL,
        },
{
    if pid < 0 {
        return Err(EINVAL);
    }
    if pid == 0 {
        let name = [b's', b'e', b'l', b'f'];
        assert(name@ =~= seq![b's', b'e', b'l', b'f']);
        return Ok(to_vec(&name));
    }
    let name = number(pid as u64, 10);
    proof {
        lemma_decimal_inside(pid as int);
    }
    Ok(name)
}

/// How long the first line of `s` is, without its end.
pub open spec fn line_len(s: Seq<u8>) -> int {
    if index(s, b'\n') >= 0 {
        index(s, b'\n')
    } else {
        s.len() as int
    }
}

/// The path in a line of a `cgroup` file, which has the form
/// `HIERARCHY:CONTROLLERS:PATH`, if it is the line of the unified
/// hierarchy, number 0.
pub open spec fn unified_path(line: Seq<u8>) -> Option<Seq<u8>> {
    if has_prefix(line, 0, seq![b'0', b':']) && index(line.skip(2), b':') >= 0 {
        Some(line.skip(index(line.skip(2), b':') + 3))
    } else {
        None
    }
}

/// ` (deleted)`: what the kernel appends to a group that was removed.
pub open spec fn deleted() -> Seq<u8> {
    seq![b' ', b'(', b'd', b'e', b'l', b'e', b't', b'e', b'd', b')']
}

/// `s` without `end` at its end.
pub open spec fn without(s: Seq<u8>, end: Seq<u8>) -> Seq<u8> {
    if s.len() >= end.len() && s.subrange(s.len() - end.len(), s.len() as int) == end {
        s.subrange(0, s.len() - end.len())
    } else {
        s
    }
}

/// The control group in the contents of a `cgroup` file: the path of the
/// first line that has one ([`unified_path`]), without [`deleted`]. There
/// is none in a file without such a line, in one with a line that is too
/// long before it, and for a group outside the caller's cgroup namespace.
pub open spec fn group_of(s: Seq<u8>) -> Result<Seq<u8>, i32>
    decreases s.len(),
{
    let n = line_len(s);
    if s.len() == 0 {
        Err(ENODATA)
    } else if n >= LONG_LINE_MAX {
        Err(ENOBUFS)
    } else {
        match unified_path(s.subrange(0, n)) {
            Some(path) => if has_prefix(path, 0, seq![b'/', b'.', b'.', b'/']) {
                Err(EUNATCH)
            } else {
                Ok(without(path, deleted()))
            },
            None => if 0 <= n < s.len() {
                group_of(s.skip(n + 1))
            } else {
                Err(ENODATA)
            },
        }
    }
}

/// Whether `r` is what `spec` says.
pub open spec fn is_group(r: Result<Vec<u8>, i32>, spec: Result<Seq<u8>, i32>) -> bool {
    match r {
        Ok(p) => spec == Ok::<Seq<u8>, i32>(p@),
        Err(e) => spec == Err::<Seq<u8>, i32>(e),
    }
}

/// Where the line that starts at `from` ends.
fn line_end(s: &[u8], from: usize) -> (end: usize)
    requires
        from <= s.len(),
    ensures
        from <= end <= s.len(),
        end - from == line_len(s@.skip(from as int)),
{
    let mut i = from;
    // The kernel ends each line with a newline.
    while i < s.len() && s[i] != b'\n'
        invariant
            from <= i <= s.len(),
            forall|k: int| from <= k < i ==> s[k] != b'\n',
        decreases s.len() - i,
    {
        i += 1;
    }
    proof {
        let rest = s@.skip(from as int);
        lemma_index(rest, b'\n');
        assert(i < s.len() ==> rest[i - from] == b'\n');
        assert(index(rest, b'\n') >= 0 ==> s[from + index(rest, b'\n')] == b'\n');
    }
    i
}

/// `s` without `end` at its end.
fn strip_end(s: &[u8], end: &[u8]) -> (r: Vec<u8>)
    ensures
        r@ == without(s@, end@),
{
    if ends_with(s, end) {
        to_vec(slice_subrange(s, 0, s.len() - end.len()))
    } else {
        to_vec(s)
    }
}

/// `cg_pid_get_path()`: the control group of a process from its
/// `/proc/PID/cgroup`, `file` being that file's contents or the errno
/// value of reading it. It is what follows the second colon of the first
/// line that starts with `0:`, without ` (deleted)` at its end. A process
/// without the file is `ESRCH`, a file without such a line `ENODATA`, a
/// line of `LONG_LINE_MAX` bytes or more `ENOBUFS`, and a group outside the
/// caller's cgroup namespace (`/../`) `EUNATCH`.
// port: src/basic/cgroup-util.c cg_pid_get_path partial
pub fn pid_path(file: &Result<Vec<u8>, i32>) -> (r: Result<Vec<u8>, i32>)
    ensures
        r matches Err(e) ==> is_errno(e),
        match file {
            Ok(contents) => is_group(r, group_of(contents@)),
            Err(_) => r is Err,
        },
{
    let contents = match file {
        Ok(c) => c.as_slice(),
        Err(e) => return Err(if *e == ENOENT {
            ESRCH
        } else {
            errno_of(*e)
        }),
    };
    let mut pos: usize = 0;
    assert(contents@.skip(0) =~= contents@);
    while pos < contents.len()
        invariant
            file matches Ok(c) && c@ == contents@,
            pos <= contents.len(),
            group_of(contents@) == group_of(contents@.skip(pos as int)),
        decreases contents.len() - pos,
    {
        let end = line_end(contents, pos);
        let ghost rest = contents@.skip(pos as int);
        if end - pos >= LONG_LINE_MAX {
            return Err(ENOBUFS);
        }
        let line = slice_subrange(contents, pos, end);
        assert(line@ =~= rest.subrange(0, line_len(rest)));
        let unified = [b'0', b':'];
        assert(unified@ =~= seq![b'0', b':']);
        if starts_with(line, 0, &unified) {
            let controllers = slice_subrange(line, 2, line.len());
            assert(controllers@ =~= line@.skip(2));
            assert(controllers@.subrange(0, controllers@.len() as int) =~= controllers@);
            if let Some(colon) = find_first(controllers, controllers.len(), b':') {
                let path = slice_subrange(line, colon + 3, line.len());
                assert(path@ =~= line@.skip(colon + 3));
                let outside = [b'/', b'.', b'.', b'/'];
                assert(outside@ =~= seq![b'/', b'.', b'.', b'/']);
                if starts_with(path, 0, &outside) {
                    return Err(EUNATCH);
                }
                let suffix = [b' ', b'(', b'd', b'e', b'l', b'e', b't', b'e', b'd', b')'];
                assert(suffix@ =~= deleted());
                return Ok(strip_end(path, &suffix));
            }
        }
        assert(unified_path(line@) is None);
        if end >= contents.len() {
            return Err(ENODATA);
        }
        assert(rest.skip(line_len(rest) + 1) =~= contents@.skip(end + 1));
        pos = end + 1;
    }
    Err(ENODATA)
}

/// `/init.scope`: where the system manager puts itself in its own group.
pub open spec fn init_scope() -> Seq<u8> {
    seq![b'/', b'i', b'n', b'i', b't', b'.', b's', b'c', b'o', b'p', b'e']
}

/// `cg_get_root_path()`: the control group of the system manager, which
/// is that of pid 1 without `/init.scope` at its end.
// port: src/basic/cgroup-util.c cg_get_root_path tested=login_differential
pub fn root_path(init: &Result<Vec<u8>, i32>) -> (r: Result<Vec<u8>, i32>)
    ensures
        match r {
            Ok(root) => {
                &&& init matches Ok(contents)
                &&& group_of(contents@) matches Ok(group)
                &&& root@ == without(group, init_scope())
            },
            Err(e) => is_errno(e),
        },
{
    let p = match pid_path(init) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let scope = [b'/', b'i', b'n', b'i', b't', b'.', b's', b'c', b'o', b'p', b'e'];
    assert(scope@ =~= init_scope());
    Ok(strip_end(p.as_slice(), &scope))
}

/// A process's control group and where in it the part below the system
/// manager's own group starts.
pub struct Shifted {
    pub raw: Vec<u8>,
    pub shift: usize,
}

/// `cg_pid_get_path_shifted()` without a cached root: `own` and `init` are
/// the `cgroup` files of the process and of pid 1. The second is not
/// looked at if the first has no group.
// port: src/basic/cgroup-util.c cg_pid_get_path_shifted partial
pub fn pid_path_shifted(own: &Result<Vec<u8>, i32>, init: &Result<Vec<u8>, i32>) -> (r: Result<Shifted, i32>)
    ensures
        match r {
            Ok(s) => {
                &&& own matches Ok(contents) && group_of(contents@) == Ok::<Seq<u8>, i32>(s.raw@)
                &&& s.shift <= s.raw.len()
                &&& s.shift > 0 ==> s.shift < s.raw.len() && s.raw[s.shift as int] == b'/'
            },
            Err(e) => is_errno(e),
        },
{
    let raw = match pid_path(own) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let root = match root_path(init) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let shift = cgroup::shift_path(raw.as_slice(), root.as_slice());
    Ok(Shifted { raw, shift })
}

/// What the public functions make of an error of the `cg_pid_get_*()`
/// functions: a path that has no session, unit or the like is `ENODATA`.
fn nodata(e: i32) -> (r: i32)
    ensures
        is_errno(r),
{
    if e == ENXIO || e == ENOMEDIUM {
        ENODATA
    } else {
        errno_of(e)
    }
}

/// The error of a `cg_pid_get_*()` function as its caller returns it:
/// the functions that take a process id or a pidfd turn a path that has
/// none into `ENODATA` (`public`), those that take a socket do not.
fn fail(public: bool, e: i32) -> (r: i32)
    ensures
        is_errno(r),
{
    if public {
        nodata(e)
    } else {
        errno_of(e)
    }
}

/// What to read from the path of a process's control group.
pub enum Of {
    /// `sd_pid_get_session()`
    Session,
    /// `sd_pid_get_unit()`, and the unit `sd_pid_get_machine_name()` starts from
    Unit,
    /// `sd_pid_get_user_unit()`
    UserUnit,
    /// `sd_pid_get_slice()`
    Slice,
    /// `sd_pid_get_user_slice()`
    UserSlice,
}

/// `cg_pid_get_session()`, `cg_pid_get_unit()`, `cg_pid_get_user_unit()`,
/// `cg_pid_get_slice()` and `cg_pid_get_user_slice()`; with `public`,
/// the `ENODATA` of `sd_pid_get_session()` and the like for a path that
/// has none.
// port: src/basic/cgroup-util.c cg_pid_get_session tested=login_differential
// port: src/basic/cgroup-util.c cg_pid_get_unit_full partial
// port: src/basic/cgroup-util.c cg_pid_get_user_unit_full partial
// port: src/basic/cgroup-util.c cg_pid_get_slice tested=login_differential
// port: src/basic/cgroup-util.c cg_pid_get_user_slice tested=login_differential
pub fn pid_string(what: Of, own: &Result<Vec<u8>, i32>, init: &Result<Vec<u8>, i32>, public: bool) -> (r: Result<
    Vec<u8>,
    i32,
>)
    ensures
        r matches Err(e) ==> is_errno(e),
{
    let s = match pid_path_shifted(own, init) {
        Ok(s) => s,
        Err(e) => return Err(fail(public, e)),
    };
    let path = slice_subrange(s.raw.as_slice(), s.shift, s.raw.len());
    let r = match what {
        Of::Session => cgroup::path_get_session(path),
        Of::Unit => match cgroup::path_get_unit_full(path) {
            Ok(u) => Ok(u.unit),
            Err(e) => Err(e),
        },
        Of::UserUnit => match cgroup::path_get_user_unit_full(path) {
            Ok(u) => Ok(u.unit),
            Err(e) => Err(e),
        },
        Of::Slice => cgroup::path_get_slice(path),
        Of::UserSlice => cgroup::path_get_user_slice(path),
    };
    match r {
        Ok(v) => Ok(v),
        Err(e) => Err(fail(public, e)),
    }
}

/// `cg_pid_get_owner_uid()`: the user whose slice the process is in.
// port: src/basic/cgroup-util.c cg_pid_get_owner_uid tested=login_differential
pub fn pid_owner_uid(own: &Result<Vec<u8>, i32>, init: &Result<Vec<u8>, i32>, public: bool) -> (r: Result<u32, i32>)
    ensures
        r matches Err(e) ==> is_errno(e),
{
    let s = match pid_path_shifted(own, init) {
        Ok(s) => s,
        Err(e) => return Err(fail(public, e)),
    };
    match cgroup::path_get_owner_uid(slice_subrange(s.raw.as_slice(), s.shift, s.raw.len())) {
        Ok(uid) => Ok(uid),
        Err(e) => Err(fail(public, e)),
    }
}

/// `sd_pid_get_cgroup()`: the control group as the file has it, not
/// shifted, and `/` for the empty path.
pub fn pid_cgroup(own: &Result<Vec<u8>, i32>) -> (r: Result<Vec<u8>, i32>)
    ensures
        match r {
            Ok(p) => {
                &&& p.len() > 0
                &&& own matches Ok(contents)
                &&& group_of(contents@) matches Ok(group)
                &&& p@ == if group.len() == 0 {
                    seq![b'/']
                } else {
                    group
                }
            },
            Err(e) => is_errno(e),
        },
{
    match pid_path(own) {
        Ok(p) => if p.len() == 0 {
            let root = [b'/'];
            assert(root@ =~= seq![b'/']);
            Ok(to_vec(&root))
        } else {
            Ok(p)
        },
        Err(e) => Err(e),
    }
}

/// The control group of the unit in a process's group: the start of the
/// group as it was read, up to and with the unit.
fn unit_cgroup(user: bool, s: &Shifted) -> (r: Result<Vec<u8>, i32>)
    requires
        s.shift <= s.raw.len(),
    ensures
        match r {
            Ok(p) => p.len() <= s.raw.len() && p@ == s.raw@.subrange(0, p.len() as int),
            Err(e) => is_errno(e),
        },
{
    let rest = slice_subrange(s.raw.as_slice(), s.shift, s.raw.len());
    let unit_path = if user {
        cgroup::path_get_user_unit_path(rest)
    } else {
        cgroup::path_get_unit_path(rest)
    };
    match unit_path {
        Ok(p) => Ok(to_vec(slice_subrange(s.raw.as_slice(), 0, s.shift + p.len()))),
        Err(e) => Err(nodata(e)),
    }
}

/// `cg_pid_get_unit_path()` and `cg_pid_get_user_unit_path()`: the control
/// group of the unit the process is in, which is the start of the
/// process's own, up to and with the unit.
// port: src/basic/cgroup-util.c cg_pid_get_unit_path tested=login_differential
// port: src/basic/cgroup-util.c cg_pid_get_user_unit_path tested=login_differential
pub fn pid_unit_cgroup(user: bool, own: &Result<Vec<u8>, i32>, init: &Result<Vec<u8>, i32>) -> (r: Result<
    Vec<u8>,
    i32,
>)
    ensures
        match r {
            Ok(p) => {
                &&& own matches Ok(contents)
                &&& group_of(contents@) matches Ok(group)
                &&& p.len() <= group.len()
                &&& p@ == group.subrange(0, p.len() as int)
            },
            Err(e) => is_errno(e),
        },
{
    match pid_path_shifted(own, init) {
        Ok(s) => unit_cgroup(user, &s),
        Err(e) => Err(nodata(e)),
    }
}

/// The error of reading the link that names a machine, as
/// `sd_pid_get_machine_name()` returns it (`public`) or
/// `cg_pid_get_machine_name()` does.
pub fn machine_link_error(e: i32, public: bool) -> (r: i32)
    ensures
        is_errno(r),
{
    fail(public, e)
}

// ---------------------------------------------------------------------------
// A process named by a pidfd or as the peer of a socket.
// ---------------------------------------------------------------------------

/// `ERRNO_IS_NOT_SUPPORTED()`: `EOPNOTSUPP`, `ENOTTY`, `ENOSYS`,
/// `EAFNOSUPPORT`, `EPFNOSUPPORT`, `EPROTONOSUPPORT`, `ESOCKTNOSUPPORT`,
/// `ENOPROTOOPT`.
pub fn not_supported(e: i32) -> (r: bool)
    ensures
        r <==> (e == 95 || e == 25 || e == 38 || e == 97 || e == 96 || e == 93 || e == 94 || e == 92),
{
    e == 95 || e == ENOTTY || e == ENOSYS || e == 97 || e == 96 || e == 93 || e == 94 || e == 92
}

/// `ERRNO_IS_IOCTL_NOT_SUPPORTED()`: those and `EINVAL`.
pub fn ioctl_not_supported(e: i32) -> (r: bool)
    ensures
        r <==> (e == 95 || e == 25 || e == 38 || e == 97 || e == 96 || e == 93 || e == 94 || e == 92 || e == 22),
{
    not_supported(e) || e == EINVAL
}

/// `ERRNO_IS_RESOURCE()`: `EMFILE`, `ENFILE`, `ENOMEM`.
pub fn resource(e: i32) -> (r: bool)
    ensures
        r <==> (e == 24 || e == 23 || e == 12),
{
    e == 24 || e == 23 || e == ENOMEM
}

/// Where the word that starts at `i` ends: at white space or at the end.
pub open spec fn word_end(s: Seq<u8>, i: int) -> int
    decreases s.len() - i,
{
    if 0 <= i < s.len() && !ws_spec(s[i]) {
        word_end(s, i + 1)
    } else {
        i
    }
}

/// The first word of `s`, empty if there is none.
pub open spec fn first_word(s: Seq<u8>) -> Seq<u8> {
    s.subrange(skip_blank(s, 0), word_end(s, skip_blank(s, 0)))
}

/// The first word after `key` and a colon, of the first line from `pos`
/// on that starts with these. `None` without such a line, or if a line
/// before it is too long.
pub open spec fn field_of(s: Seq<u8>, pos: int, key: Seq<u8>) -> Option<Seq<u8>>
    decreases s.len() - pos,
{
    let end = content_end(s, pos);
    let next = eol_end(s, end, false, false);
    let line = s.subrange(pos, end);
    if pos >= s.len() || end - pos >= LONG_LINE_MAX {
        None
    } else if has_prefix(line, 0, key) && key.len() < line.len() && line[key.len() as int] == b':' {
        Some(first_word(line.skip(key.len() as int + 1)))
    } else if pos < next <= s.len() {
        field_of(s, next, key)
    } else {
        None
    }
}

/// `get_proc_field()` on the contents of a file like `/proc/self/status`:
/// of the first line that starts with `key` and a colon, what follows
/// the colon and the blanks after it, up to the next white space.
/// `ENODATA` without such a line.
// port: src/basic/fileio.c get_proc_field partial
pub fn proc_field(contents: &[u8], key: &[u8]) -> (r: Result<Vec<u8>, i32>)
    ensures
        match r {
            Ok(v) => field_of(contents@, 0, key@) == Some(v@),
            Err(e) => (e == ENODATA || e == ENOBUFS) && field_of(contents@, 0, key@) is None,
        },
{
    let mut pos: usize = 0;
    loop
        invariant
            pos <= contents.len(),
            field_of(contents@, 0, key@) == field_of(contents@, pos as int, key@),
        decreases contents.len() - pos,
    {
        let (line, next) = match read_line(contents, pos, LONG_LINE_MAX) {
            Ok(Some(l)) => l,
            Ok(None) => return Err(ENODATA),
            Err(_) => return Err(ENOBUFS),
        };
        if starts_with(line.as_slice(), 0, key) && key.len() < line.len() && line[key.len()] == b':' {
            let rest = slice_subrange(line.as_slice(), key.len() + 1, line.len());
            assert(rest@ =~= line@.skip(key.len() + 1));
            let start = skip_blanks(rest, 0);
            let mut end = start;
            while end < rest.len() && !is_ws(rest[end])
                invariant
                    start <= end <= rest.len(),
                    word_end(rest@, start as int) == word_end(rest@, end as int),
                decreases rest.len() - end,
            {
                end += 1;
            }
            return Ok(to_vec(slice_subrange(rest, start, end)));
        }
        pos = next;
    }
}

/// `pidfd_get_pid_fdinfo()`: the process of a pidfd from the `Pid` field
/// of its `/proc/self/fdinfo/FD`, `file` being that file's contents or the
/// errno value of opening it. No file is `EBADF`, or `ENOSYS` when
/// `/proc` is not mounted; a file without the field is not a pidfd's,
/// `ENOTTY`; `0` is a process in another pid namespace, `EREMOTE`; `-1`
/// one that was reaped, `ESRCH`.
// port: src/basic/pidfd-util.c pidfd_get_pid_fdinfo tested=login_differential
pub fn fdinfo_pid(file: &Result<Vec<u8>, i32>, proc_mounted: bool) -> (r: Result<i32, i32>)
    ensures
        match r {
            Ok(pid) => pid > 0,
            Err(e) => is_errno(e),
        },
        match file {
            Ok(contents) => match field_of(contents@, 0, seq![b'P', b'i', b'd']) {
                Some(field) => {
                    &&& field == seq![b'0'] ==> r == Err::<i32, i32>(EREMOTE)
                    &&& field == seq![b'-', b'1'] ==> r == Err::<i32, i32>(ESRCH)
                    &&& plain_decimal(field) && 0 < digits_value(field, 0, field.len() as int, 10) <= i32::MAX ==> r
                        == Ok::<i32, i32>(digits_value(field, 0, field.len() as int, 10) as i32)
                },
                None => r == Err::<i32, i32>(ENOTTY) || r == Err::<i32, i32>(ENOBUFS),
            },
            Err(_) => r is Err,
        },
{
    let contents = match file {
        Ok(c) => c.as_slice(),
        Err(e) => return Err(if *e == ENOENT {
            if proc_mounted {
                EBADF
            } else {
                ENOSYS
            }
        } else {
            errno_of(*e)
        }),
    };
    let key = [b'P', b'i', b'd'];
    assert(key@ =~= seq![b'P', b'i', b'd']);
    let field = match proc_field(contents, &key) {
        Ok(f) => f,
        Err(e) => return Err(if e == ENODATA {
            ENOTTY
        } else {
            e
        }),
    };
    if field.len() == 1 && field[0] == b'0' {
        assert(digits_value(field@, 0, 0, 10) == 0);
        assert(digits_value(field@, 0, 1, 10) == 0);
        return Err(EREMOTE);
    }
    if field.len() == 2 && field[0] == b'-' && field[1] == b'1' {
        return Err(ESRCH);
    }
    pid_of(env_u64(field.as_slice()))
}

/// `pidfd_verify_pid()`: whether a pidfd still names the process `pid`,
/// `now` being what `pidfd_get_pid()` says at this moment. Another
/// process is `ESRCH`.
// port: src/basic/pidfd-util.c pidfd_verify_pid tested=login_differential
pub fn pidfd_verify(pid: i32, now: &Result<i32, i32>) -> (r: Result<(), i32>)
    ensures
        match r {
            Ok(()) => *now == Ok::<i32, i32>(pid),
            Err(e) => is_errno(e) && *now != Ok::<i32, i32>(pid) && (now is Ok ==> e == ESRCH),
        },
{
    match now {
        Ok(p) => if *p == pid {
            Ok(())
        } else {
            Err(ESRCH)
        },
        Err(e) => Err(errno_of(*e)),
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    fn file(s: &str) -> Result<Vec<u8>, i32> {
        Ok(s.as_bytes().to_vec())
    }

    #[test]
    fn names() {
        assert_eq!(uid_file(1000), Ok(b"1000".to_vec()));
        assert_eq!(uid_file(0), Ok(b"0".to_vec()));
        assert_eq!(uid_file(0xffff), Err(EINVAL));
        assert_eq!(uid_file(0xffff_ffff), Err(EINVAL));
        assert_eq!(session_file(b"c1"), Ok(b"c1".to_vec()));
        assert_eq!(session_file(b""), Err(EINVAL));
        assert_eq!(session_file(b"c-1"), Err(EINVAL));
        assert_eq!(session_file(b"../x"), Err(EINVAL));
        assert_eq!(seat_file(b"seat0"), Ok(b"seat0".to_vec()));
        assert_eq!(seat_file(b".."), Err(EINVAL));
        assert_eq!(seat_file(b"a/b"), Err(EINVAL));
        assert_eq!(machine_file(b"foo.bar-1"), Ok(b"foo.bar-1".to_vec()));
        assert_eq!(machine_file(b".host"), Err(EINVAL));
        assert_eq!(machine_file(b"a..b"), Err(EINVAL));
        assert_eq!(machine_file(b"-a"), Err(EINVAL));
        assert_eq!(machine_file(&[b'a'; 65]), Err(EINVAL));
        assert_eq!(machine_class_file(b".host"), Ok(None));
        assert!(!machine_listed(b"unit:foo.service"));
        assert!(machine_listed(b"foo"));
    }

    #[test]
    fn keys() {
        let f = file("A=1\nB=\nA=2\nC=''\n");
        assert_eq!(lookup(&f, b"A"), Ok(Some(b"2".to_vec())));
        assert_eq!(lookup(&f, b"B"), Ok(None));
        // Nothing was stored for the value: upstream passes NULL.
        assert_eq!(lookup(&f, b"C"), Ok(None));
        assert_eq!(lookup(&f, b"D"), Ok(None));
        assert_eq!(lookup(&Err(ENOENT), b"A"), Err(ENOENT));
        assert_eq!(lookup(&Ok(b"A=\xff\n".to_vec()), b"B"), Err(EINVAL));
        assert_eq!(lookup(&Ok(b"A=1\0\n".to_vec()), b"A"), Err(EBADMSG));
    }

    #[test]
    fn users() {
        assert_eq!(uid_state(Err(ENOENT)), Ok(b"offline".to_vec()));
        assert_eq!(uid_state(Ok(None)), Err(EIO));
        assert_eq!(uid_display(Err(ENOENT)), Err(ENODATA));
        let (active, closing) = (Ok(Some(b"active".to_vec())), Ok(Some(b"closing".to_vec())));
        assert_eq!(uid_login_time(active, Ok(Some(b"17".to_vec()))), Ok(17));
        assert_eq!(uid_login_time(closing, Ok(Some(b"17".to_vec()))), Err(ENXIO));
        assert_eq!(uid_login_time(Err(ENOENT), Err(ENOENT)), Err(ENXIO));
        assert_eq!(uid_on_seat(7, Ok(Some(b"1 7 x\\".to_vec()))), Ok(true));
        assert_eq!(uid_on_seat(8, Ok(Some(b"1 7 x\\".to_vec()))), Err(EINVAL));
        assert_eq!(uid_on_seat(8, Err(ENOENT)), Ok(false));
        assert_eq!(
            uid_array(Ok(Some(b"a b a c b".to_vec()))),
            Ok(Some(vec![b"a".to_vec(), b"b".to_vec(), b"c".to_vec()]))
        );
        assert_eq!(uid_array(Ok(Some(b"  ".to_vec()))), Ok(Some(Vec::new())));
        // A backslash is a character of a word here, and of none in
        // sd_uid_is_on_seat() above.
        assert_eq!(uid_array(Ok(Some(b"a\\ b\\".to_vec()))), Ok(Some(vec![b"a\\".to_vec(), b"b\\".to_vec()])));
        assert_eq!(uid_array(Ok(Some(Vec::new()))), Ok(None));
    }

    #[test]
    fn seats() {
        let line = |s: &str| Ok(Some(s.as_bytes().to_vec()));
        let uids = |r: Result<SeatSessions, i32>| r.map(|s| s.uids);
        assert_eq!(uids(seat_sessions(line("c1 c2"), line("1000 1001"), true)), Ok(Some(vec![1000, 1001])));
        assert_eq!(seat_sessions(line("c1 c2"), line("1000"), true).err(), Some(EUCLEAN));
        assert_eq!(seat_sessions(line("c1"), line("1000 1001"), true).err(), Some(EUCLEAN));
        assert_eq!(uids(seat_sessions(line("c1"), line("1000 1001"), false)), Ok(None));
        assert_eq!(seat_sessions(line("c1"), line("65535"), true).err(), Some(ENXIO));
        assert_eq!(seat_active(Ok(None), Ok(None), false, false).map(|a| a.session), Ok(None));
        assert_eq!(seat_active(Ok(None), Ok(None), true, false).err(), Some(ENODATA));
    }

    #[test]
    fn groups() {
        let group = |s: &str| pid_path(&file(s)).map(|p| String::from_utf8_lossy(&p).into_owned());
        assert_eq!(group("0::/a\n"), Ok("/a".to_owned()));
        assert_eq!(group("0::/a"), Ok("/a".to_owned()));
        assert_eq!(group("0::\n"), Ok(String::new()));
        assert_eq!(group("12:pids:/x\n\n0:\n0:name=x:/a:b\n0::/c\n"), Ok("/a:b".to_owned()));
        assert_eq!(group("0::/a (deleted)\n"), Ok("/a".to_owned()));
        assert_eq!(group("0::/../a\n"), Err(EUNATCH));
        assert_eq!(group("0::/..\n"), Ok("/..".to_owned()));
        assert_eq!(group("0:/x\n1::/x\n"), Err(ENODATA));
        assert_eq!(group(""), Err(ENODATA));
        assert_eq!(pid_cgroup(&file("0::\n")), Ok(b"/".to_vec()));
    }

    /// Not under Miri: two megabytes a byte at a time take it too long.
    #[test]
    #[cfg_attr(miri, ignore)]
    fn line_limit() {
        let len = |n: usize| pid_path(&file(&format!("0::{}\n", "x".repeat(n - 3)))).map(|p| p.len());
        assert_eq!(len(LONG_LINE_MAX - 1), Ok(LONG_LINE_MAX - 4));
        assert_eq!(len(LONG_LINE_MAX), Err(ENOBUFS));
    }

    #[test]
    fn directories() {
        assert_eq!(pid_dir(0), Ok(b"self".to_vec()));
        assert_eq!(pid_dir(1), Ok(b"1".to_vec()));
        assert_eq!(pid_dir(i32::MAX), Ok(b"2147483647".to_vec()));
        assert_eq!(pid_dir(-1), Err(EINVAL));
    }

    /// The fallback of `pidfd_get_pid()` for kernels before 6.13, with more
    /// forms of the file than the kernel and the differential test make.
    #[test]
    fn fdinfo() {
        let file = |s: &str| Ok::<Vec<u8>, i32>(s.as_bytes().to_vec());
        let pidfd = "pos:\t0\nflags:\t02000002\nmnt_id:\t16\nino:\t4242\nPid:\t1234\nNSpid:\t1234\n";
        assert_eq!(fdinfo_pid(&file(pidfd), true), Ok(1234));
        assert_eq!(fdinfo_pid(&file("Pid: \t 77 x\n"), true), Ok(77));
        assert_eq!(fdinfo_pid(&file("Pid:2147483647"), true), Ok(2147483647));
        // A process in another pid namespace, and one that was reaped.
        assert_eq!(fdinfo_pid(&file("Pid:\t0\n"), true), Err(EREMOTE));
        assert_eq!(fdinfo_pid(&file("Pid:\t-1\n"), true), Err(ESRCH));
        // Not a pidfd: no such field. NSpid, Pids and pid are other keys.
        assert_eq!(fdinfo_pid(&file("pos:\t0\nflags:\t0100002\nmnt_id:\t30\n"), true), Err(ENOTTY));
        assert_eq!(fdinfo_pid(&file("NSpid:\t5\nPids:\t6\npid:\t7\n Pid:\t8\n"), true), Err(ENOTTY));
        assert_eq!(fdinfo_pid(&file(""), true), Err(ENOTTY));
        // The first such line counts, whatever it holds.
        assert_eq!(fdinfo_pid(&file("Pid:\tx\nPid:\t5\n"), true), Err(EINVAL));
        assert_eq!(fdinfo_pid(&file("Pid:\n"), true), Err(EINVAL));
        assert_eq!(fdinfo_pid(&file("Pid:\t2147483648\n"), true), Err(ERANGE));
        assert_eq!(fdinfo_pid(&file("Pid:\t00\n"), true), Err(ERANGE));
        assert_eq!(fdinfo_pid(&file("Pid:\t-2\n"), true), Err(ERANGE));
        assert_eq!(fdinfo_pid(&file("Pid:\t0x10\n"), true), Ok(16));
        // No file: the descriptor is not open, unless there is no /proc.
        assert_eq!(fdinfo_pid(&Err(ENOENT), true), Err(EBADF));
        assert_eq!(fdinfo_pid(&Err(ENOENT), false), Err(ENOSYS));
        assert_eq!(fdinfo_pid(&Err(13), false), Err(13));

        assert_eq!(proc_field(b"MemTotal:       1024 kB\nMemFree: 7\n", b"MemTotal"), Ok(b"1024".to_vec()));
        assert_eq!(proc_field(b"MemTotal:       1024 kB\nMemFree: 7\n", b"MemFree"), Ok(b"7".to_vec()));
        assert_eq!(proc_field(b"MemTotal:       1024 kB\n", b"Mem"), Err(ENODATA));
        assert_eq!(proc_field(b"a:\rb: 2", b"b"), Ok(b"2".to_vec()));

        assert_eq!(pidfd_verify(5, &Ok(5)), Ok(()));
        assert_eq!(pidfd_verify(5, &Ok(6)), Err(ESRCH));
        assert_eq!(pidfd_verify(5, &Err(ESRCH)), Err(ESRCH));
        assert_eq!(pidfd_verify(5, &Err(EBADF)), Err(EBADF));

        for e in [95, 25, 38, 97, 96, 93, 94, 92] {
            assert!(not_supported(e) && ioctl_not_supported(e), "{e}");
        }
        assert!(!not_supported(EINVAL) && ioctl_not_supported(EINVAL));
        assert!(!not_supported(EBADF) && !ioctl_not_supported(ESRCH) && !not_supported(88));
        assert!(resource(24) && resource(23) && resource(ENOMEM) && !resource(EINVAL));
    }

    #[test]
    fn roots() {
        assert_eq!(root_path(&file("0::/init.scope\n")), Ok(Vec::new()));
        assert_eq!(root_path(&file("0::/a/init.scope\n")), Ok(b"/a".to_vec()));
        assert_eq!(root_path(&file("0::/a/init.scope/x\n")), Ok(b"/a/init.scope/x".to_vec()));
        assert_eq!(root_path(&file("0::init.scope\n")), Ok(b"init.scope".to_vec()));
        assert_eq!(root_path(&Err(ENOENT)), Err(ESRCH));
    }

    #[test]
    fn machines() {
        assert_eq!(machine_class(None), Ok(b"host".to_vec()));
        assert_eq!(machine_class(Some(Ok(None))), Err(EIO));
        assert_eq!(machine_ifindices(Ok(Some(b"3 4 4".to_vec()))), Ok(Some(vec![3, 4, 4])));
        assert_eq!(machine_ifindices(Ok(Some(b"0".to_vec()))), Err(EUCLEAN));
        assert_eq!(machine_ifindices(Ok(Some(b"99999999999".to_vec()))), Err(ERANGE));
        assert_eq!(machine_ifindices(Ok(None)), Ok(None));
    }
}
