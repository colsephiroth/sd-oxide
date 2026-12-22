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
//! - [`parse_uid`] never returns one of the two ids that mean "none";
//!   [`parse_ifindex`] returns a number above zero; a pid is above zero;
//! - [`seat_sessions`]: when user ids are returned there is one for each
//!   session;
//! - [`uniq`]: no string is in the result twice;
//! - [`pid_dir`]: the directory of `/proc` that is read is `self` or the
//!   decimal of a pid above zero, one name;
//! - [`unit_cgroup`]: the control group of a process's unit is the start
//!   of the group that was read for the process; [`pid_cgroup`] is never
//!   empty.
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
use crate::daemon::{env_u64, errno_of, pid_of};
use sd_unit_file::cgroup;
use sd_unit_file::command::filename_is_valid;
#[cfg(verus_keep_ghost)]
use sd_unit_file::command::filename_is_valid_spec;
use sd_unit_file::env_file::parse;
use sd_unit_file::parse::{parse_boolean, safe_atoi, safe_atou, AtoFlags};
use sd_unit_file::words::{extract, opts, split, Extracted};
use sd_verified::bytes::{bytes_eq, to_vec};
use sd_verified::num::decimal;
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

/// `LINUX_HOST_NAME_MAX`
pub const HOST_NAME_MAX: usize = 64;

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

fn alnum(c: u8) -> (r: bool)
    ensures
        r ==> c != b'/' && c != b'.',
{
    (b'a' <= c && c <= b'z') || (b'A' <= c && c <= b'Z') || (b'0' <= c && c <= b'9')
}

/// `session_id_valid()`: not empty, letters and digits only.
// port: src/basic/login-util.c session_id_valid tested=login_differential
pub fn session_id_valid(id: &[u8]) -> (r: bool)
    ensures
        r ==> inside(id@),
{
    if id.len() == 0 {
        return false;
    }
    let mut i: usize = 0;
    while i < id.len()
        invariant
            i <= id.len(),
            forall|k: int| 0 <= k < i ==> id[k] != b'/' && id[k] != b'.',
        decreases id.len() - i,
    {
        if !alnum(id[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// `hostname_is_valid()` without flags: labels of letters, digits and
/// hyphens, with single dots between, no hyphen at either end of a label,
/// and at most 64 bytes.
// port: src/basic/hostname-util.c hostname_is_valid tested=login_differential
// port: src/basic/hostname-util.c valid_ldh_char tested=login_differential
pub fn hostname_is_valid(s: &[u8]) -> (r: bool)
    ensures
        r ==> inside(s@) && s.len() <= HOST_NAME_MAX,
{
    if s.len() == 0 {
        return false;
    }
    let mut dot = true;
    let mut hyphen = true;
    let mut i: usize = 0;
    while i < s.len()
        invariant
            i <= s.len(),
            i == 0 ==> dot,
            i > 0 ==> s[0] != b'.',
            forall|k: int| 0 <= k < i ==> s[k] != b'/',
        decreases s.len() - i,
    {
        let c = s[i];
        if c == b'.' {
            if dot || hyphen {
                return false;
            }
            dot = true;
            hyphen = false;
        } else if c == b'-' {
            if dot {
                return false;
            }
            dot = false;
            hyphen = true;
        } else {
            if !alnum(c) {
                return false;
            }
            dot = false;
            hyphen = false;
        }
        i += 1;
    }
    if dot || hyphen {
        return false;
    }
    s.len() <= HOST_NAME_MAX
}

/// `parse_uid()`: decimal, no sign, no leading zero or white space, and
/// neither of the two ids that mean "none".
// port: src/basic/user-util.c parse_uid tested=login_differential
pub fn parse_uid(s: &[u8]) -> (r: Result<u32, i32>)
    ensures
        match r {
            Ok(uid) => uid != 0xffff_ffff && uid != 0xffff,
            Err(e) => is_errno(e),
        },
{
    let flags = AtoFlags { refuse_plus_minus: true, refuse_leading_zero: true, refuse_leading_whitespace: true };
    match safe_atou(s, 10, &flags, 0xffff_ffff) {
        Ok(v) => if v == 0xffff_ffff || v == 0xffff {
            Err(ENXIO)
        } else {
            Ok(v as u32)
        },
        Err(e) => Err(errno_of(e)),
    }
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

/// `safe_atou()`: an `unsigned`.
fn atou32(s: &[u8]) -> (r: Result<u32, i32>)
    ensures
        r matches Err(e) ==> is_errno(e),
{
    let flags = AtoFlags { refuse_plus_minus: false, refuse_leading_zero: false, refuse_leading_whitespace: false };
    match safe_atou(s, 0, &flags, 0xffff_ffff) {
        Ok(v) => Ok(v as u32),
        Err(e) => Err(errno_of(e)),
    }
}

// ---------------------------------------------------------------------------
// Which file.
// ---------------------------------------------------------------------------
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
    let name = decimal(uid);
    assert(name@[0] != b'.');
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

/// `strv_split()` with the default separators: the words between white
/// space, a backslash being a character like any other
/// (`EXTRACT_RETAIN_ESCAPE`). Upstream takes every failure of it for a
/// lack of memory; with these flags the extraction has none.
// port: src/basic/strv.c strv_split tested=login_differential
fn words(s: &[u8]) -> (r: Result<Vec<Vec<u8>>, i32>)
    ensures
        r matches Err(e) ==> e == ENOMEM,
{
    let ws = [b' ', b'\t', b'\n', b'\r'];
    // EXTRACT_RETAIN_ESCAPE = 1 << 7
    let o = opts(0x80);
    match split(s, &ws, &o) {
        Ok(l) => Ok(l),
        Err(_) => Err(ENOMEM),
    }
}

/// The strings of a list, for the specifications.
pub open spec fn views(l: Seq<Vec<u8>>) -> Seq<Seq<u8>> {
    l.map_values(|v: Vec<u8>| v@)
}

fn member(l: &[Vec<u8>], w: &[u8]) -> (r: bool)
    ensures
        r == exists|k: int| 0 <= k < l.len() && #[trigger] l[k]@ == w@,
{
    let mut i: usize = 0;
    while i < l.len()
        invariant
            i <= l.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] l[k]@ != w@,
        decreases l.len() - i,
    {
        if bytes_eq(l[i].as_slice(), w) {
            return true;
        }
        i += 1;
    }
    false
}

/// `strv_uniq()`: each string once, where it first stands.
// port: src/basic/strv.c strv_uniq tested=login_differential
pub fn uniq(l: Vec<Vec<u8>>) -> (out: Vec<Vec<u8>>)
    ensures
        out.len() <= l.len(),
        forall|a: int, b: int| 0 <= a < b < out.len() ==> #[trigger] out[a]@ != #[trigger] out[b]@,
{
    let mut out: Vec<Vec<u8>> = Vec::new();
    let mut i: usize = 0;
    while i < l.len()
        invariant
            i <= l.len(),
            out.len() <= i,
            forall|a: int, b: int| 0 <= a < b < out.len() ==> #[trigger] out[a]@ != #[trigger] out[b]@,
        decreases l.len() - i,
    {
        if !member(out.as_slice(), l[i].as_slice()) {
            let w = to_vec(l[i].as_slice());
            out.push(w);
        }
        i += 1;
    }
    out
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
            let word = decimal(uid);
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
        r matches Err(e) ==> is_errno(e),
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
                Ok(l) => Ok(Some(uniq(l))),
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
        Ok(s) => atou32(s.as_slice()),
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
///
/// Upstream allocates room for as many user ids as there are sessions and
/// then stores every word of `UIDS` before it compares the two numbers,
/// so more words than sessions are written past the end of the
/// allocation (`docs/upstream-issues.md`). Here that is `EUCLEAN`, or the
/// error of a word that is not a user id, without the write.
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
            Ok(name) => inside(name@),
            Err(e) => e == EINVAL,
        },
{
    if pid < 0 {
        return Err(EINVAL);
    }
    if pid == 0 {
        let mut v: Vec<u8> = Vec::new();
        v.push(b's');
        v.push(b'e');
        v.push(b'l');
        v.push(b'f');
        return Ok(v);
    }
    let name = decimal(pid as u32);
    assert(name@[0] != b'.');
    Ok(name)
}

/// `read_line()`: the line of `s` that starts at `from`, without its end,
/// and how many bytes it took with it. A line ends at `\n`, `\r` or NUL, or
/// at one of each in a row in any order with the NUL last. No bytes taken
/// means the end of the file. A line of `LONG_LINE_MAX` bytes or more is
/// `ENOBUFS`.
// port: src/basic/fileio.c read_line_full partial
// port: src/basic/fileio.c categorize_eol tested=login_differential
fn read_line(s: &[u8], from: usize) -> (r: Result<(Vec<u8>, usize), i32>)
    requires
        from <= s.len(),
    ensures
        match r {
            Ok((line, n)) => from + n <= s.len() && (n == 0 ==> from == s.len()),
            Err(e) => e == ENOBUFS,
        },
{
    let mut line: Vec<u8> = Vec::new();
    let mut pos = from;
    // The kinds of line end seen: 1 for \n, 2 for \r, 4 for NUL.
    let mut previous: u8 = 0;
    loop
        invariant
            from <= pos <= s.len(),
            pos == from ==> previous == 0,
            previous == 0 || previous == 1 || previous == 2 || previous == 3 || previous == 4 || previous == 5
                || previous == 6 || previous == 7,
        decreases s.len() - pos,
    {
        if line.len() >= LONG_LINE_MAX {
            return Err(ENOBUFS);
        }
        if pos >= s.len() {
            return Ok((line, pos - from));
        }
        let c = s[pos];
        let eol: u8 = if c == b'\n' {
            1
        } else if c == b'\r' {
            2
        } else if c == 0 {
            4
        } else {
            0
        };
        if previous >= 4 || (eol == 0 && previous != 0) || (eol != 0 && (eol == 1 && (previous == 1 || previous == 3))
            || (eol == 2 && (previous == 2 || previous == 3))) {
            return Ok((line, pos - from));
        }
        pos += 1;
        if eol != 0 {
            previous = if previous == 0 {
                eol
            } else if eol == 4 {
                previous + 4
            } else {
                3
            };
        } else {
            line.push(c);
        }
    }
}

/// `cg_pid_get_path()`: the control group of a process from its
/// `/proc/PID/cgroup`, `file` being that file's contents or the errno
/// value of reading it. It is what follows the second colon of the first
/// line that starts with `0:`, without ` (deleted)` at its end. A process
/// without the file is `ESRCH`, a file without such a line `ENODATA`, and
/// a group outside the caller's cgroup namespace (`/../`) `EUNATCH`.
// port: src/basic/cgroup-util.c cg_pid_get_path tested=login_differential
pub fn pid_path(file: &Result<Vec<u8>, i32>) -> (r: Result<Vec<u8>, i32>)
    ensures
        r matches Err(e) ==> is_errno(e),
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
    loop
        invariant
            pos <= contents.len(),
        decreases contents.len() - pos,
    {
        let (line, n) = match read_line(contents, pos) {
            Ok(l) => l,
            Err(e) => return Err(e),
        };
        if n == 0 {
            return Err(ENODATA);
        }
        pos += n;
        if line.len() < 2 || line[0] != b'0' || line[1] != b':' {
            continue ;
        }
        // strchr(e, ':')
        let mut k: usize = 2;
        while k < line.len() && line[k] != b':'
            invariant
                2 <= k <= line.len(),
            decreases line.len() - k,
        {
            k += 1;
        }
        if k >= line.len() {
            continue ;
        }
        let path = slice_subrange(line.as_slice(), k + 1, line.len());
        let outside = [b'/', b'.', b'.', b'/'];
        if sd_verified::ascii::starts_with(path, 0, &outside) {
            return Err(EUNATCH);
        }
        let deleted = [b' ', b'(', b'd', b'e', b'l', b'e', b't', b'e', b'd', b')'];
        let end = if sd_verified::bytes::ends_with(path, &deleted) && path.len() >= 10 {
            path.len() - 10
        } else {
            path.len()
        };
        return Ok(to_vec(slice_subrange(path, 0, end)));
    }
}

/// `cg_get_root_path()`: the control group of the system manager, which
/// is that of pid 1 without `/init.scope` at its end.
// port: src/basic/cgroup-util.c cg_get_root_path tested=login_differential
pub fn root_path(init: &Result<Vec<u8>, i32>) -> (r: Result<Vec<u8>, i32>)
    ensures
        r matches Err(e) ==> is_errno(e),
{
    let p = match pid_path(init) {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let scope = [b'/', b'i', b'n', b'i', b't', b'.', b's', b'c', b'o', b'p', b'e'];
    if sd_verified::bytes::ends_with(p.as_slice(), &scope) && p.len() >= 11 {
        Ok(to_vec(slice_subrange(p.as_slice(), 0, p.len() - 11)))
    } else {
        Ok(p)
    }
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
// port: src/basic/cgroup-util.c cg_pid_get_path_shifted tested=login_differential
pub fn pid_path_shifted(own: &Result<Vec<u8>, i32>, init: &Result<Vec<u8>, i32>) -> (r: Result<Shifted, i32>)
    ensures
        match r {
            Ok(s) => s.shift <= s.raw.len(),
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
            Ok(p) => p.len() > 0,
            Err(e) => is_errno(e),
        },
{
    match pid_path(own) {
        Ok(p) => if p.len() == 0 {
            let mut v: Vec<u8> = Vec::new();
            v.push(b'/');
            Ok(v)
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
        r matches Err(e) ==> is_errno(e),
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

/// `parse_pid()`: a process id above zero.
// port: src/basic/parse-util.c parse_pid
pub fn parse_pid(s: &[u8]) -> (r: Result<i32, i32>)
    ensures
        match r {
            Ok(pid) => pid > 0,
            Err(e) => is_errno(e),
        },
{
    let flags = AtoFlags { refuse_plus_minus: false, refuse_leading_zero: false, refuse_leading_whitespace: false };
    match safe_atou(s, 0, &flags, 0xffff_ffff_ffff_ffff) {
        // A number that is not the same as a pid_t, or not above zero.
        Ok(v) => if v == 0 || v > 0x7fff_ffff {
            Err(ERANGE)
        } else {
            Ok(v as i32)
        },
        Err(e) => Err(errno_of(e)),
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
            Ok(v) => forall|i: int| 0 <= i < v@.len() ==> v@[i] != b' ' && v@[i] != b'\t' && v@[i] != b'\n' && v@[i] != b'\r',
            Err(e) => is_errno(e),
        },
{
    let mut pos: usize = 0;
    loop
        invariant
            pos <= contents.len(),
        decreases contents.len() - pos,
    {
        let (line, n) = match read_line(contents, pos) {
            Ok(l) => l,
            Err(e) => return Err(e),
        };
        if n == 0 {
            return Err(ENODATA);
        }
        pos += n;
        if !(key.len() < line.len() && sd_verified::ascii::starts_with(line.as_slice(), 0, key) && line[key.len()]
            == b':') {
            continue ;
        }
        let mut k: usize = key.len() + 1;
        while k < line.len() && (line[k] == b' ' || line[k] == b'\t')
            invariant
                k <= line.len(),
            decreases line.len() - k,
        {
            k += 1;
        }
        let mut value: Vec<u8> = Vec::new();
        while k < line.len() && !(line[k] == b' ' || line[k] == b'\t' || line[k] == b'\n' || line[k] == b'\r')
            invariant
                k <= line.len(),
                forall|i: int|
                    0 <= i < value@.len() ==> value@[i] != b' ' && value@[i] != b'\t' && value@[i] != b'\n'
                        && value@[i] != b'\r',
            decreases line.len() - k,
        {
            value.push(line[k]);
            k += 1;
        }
        return Ok(value);
    }
}

/// `pidfd_get_pid_fdinfo()`: the process of a pidfd from the `Pid` field
/// of its `/proc/self/fdinfo/FD`, `file` being that file's contents or the
/// errno value of opening it. No file is `EBADF`, or `ENOSYS` when
/// `/proc` is not mounted; a file without the field is not a pidfd's,
/// `ENOTTY`; `0` is a process in another pid namespace, `EREMOTE`; `-1`
/// one that was reaped, `ESRCH`.
// port: src/basic/pidfd-util.c pidfd_get_pid_fdinfo
pub fn fdinfo_pid(file: &Result<Vec<u8>, i32>, proc_mounted: bool) -> (r: Result<i32, i32>)
    ensures
        match r {
            Ok(pid) => pid > 0,
            Err(e) => is_errno(e),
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
    let field = match proc_field(contents, &key) {
        Ok(f) => f,
        Err(e) => return Err(if e == ENODATA {
            ENOTTY
        } else {
            e
        }),
    };
    if field.len() == 1 && field[0] == b'0' {
        return Err(EREMOTE);
    }
    if field.len() == 2 && field[0] == b'-' && field[1] == b'1' {
        return Err(ESRCH);
    }
    parse_pid(field.as_slice())
}

/// `pidfd_verify_pid()`: whether a pidfd still names the process `pid`,
/// `now` being what `pidfd_get_pid()` says at this moment. Another
/// process is `ESRCH`.
// port: src/basic/pidfd-util.c pidfd_verify_pid
pub fn pidfd_verify(pid: i32, now: &Result<i32, i32>) -> (r: Result<(), i32>)
    ensures
        match r {
            Ok(()) => *now == Ok::<i32, i32>(pid),
            Err(e) => is_errno(e),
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

    /// The line ends of `read_line()`, from the cases its comment in
    /// `fileio.c` lists: `cg_pid_get_path()` skips empty lines, so the
    /// differential test cannot see how many bytes a line end takes.
    #[test]
    fn line_ends() {
        let line = |s: &[u8]| read_line(s, 0).map(|(l, n)| (String::from_utf8_lossy(&l).into_owned(), n));
        let ok = |l: &str, n: usize| Ok((l.to_owned(), n));
        assert_eq!(line(b""), ok("", 0));
        assert_eq!(line(b"a"), ok("a", 1));
        assert_eq!(line(b"a\nb"), ok("a", 2));
        assert_eq!(line(b"a\rb"), ok("a", 2));
        assert_eq!(line(b"a\0b"), ok("a", 2));
        assert_eq!(line(b"a\n\0b"), ok("a", 3));
        assert_eq!(line(b"a\r\0b"), ok("a", 3));
        assert_eq!(line(b"a\r\nb"), ok("a", 3));
        assert_eq!(line(b"a\n\rb"), ok("a", 3));
        assert_eq!(line(b"a\r\n\0b"), ok("a", 4));
        assert_eq!(line(b"a\n\r\0b"), ok("a", 4));
        // A kind of line end seen twice starts the next line, and so does
        // anything after a NUL.
        assert_eq!(line(b"a\n\nb"), ok("a", 2));
        assert_eq!(line(b"a\r\rb"), ok("a", 2));
        assert_eq!(line(b"a\r\n\rb"), ok("a", 3));
        assert_eq!(line(b"a\n\r\nb"), ok("a", 3));
        assert_eq!(line(b"a\0\nb"), ok("a", 2));
        assert_eq!(line(b"a\0\rb"), ok("a", 2));
        assert_eq!(line(b"a\0\0b"), ok("a", 2));
        assert_eq!(line(b"a\n\0\rb"), ok("a", 3));
        assert_eq!(line(b"\0\0"), ok("", 1));
        assert_eq!(read_line(b"ab\ncd\n", 3), Ok((b"cd".to_vec(), 3)));
    }

    /// Not under Miri: two megabytes a byte at a time are more than it
    /// has memory for.
    #[test]
    #[cfg_attr(miri, ignore)]
    fn line_limit() {
        let len = |s: &[u8]| read_line(s, 0).map(|(l, n)| (l.len(), n));
        assert_eq!(len(&vec![b'x'; LONG_LINE_MAX - 1]), Ok((LONG_LINE_MAX - 1, LONG_LINE_MAX - 1)));
        assert_eq!(len(&vec![b'x'; LONG_LINE_MAX]), Err(ENOBUFS));
    }

    /// The fallback of `pidfd_get_pid()` for kernels before 6.13, which
    /// the differential test reaches only for descriptors that are no
    /// pidfd.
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
