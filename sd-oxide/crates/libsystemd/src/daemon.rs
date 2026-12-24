// SPDX-License-Identifier: LGPL-2.1-or-later
//! The decisions of systemd v263's `src/libsystemd/sd-daemon/sd-daemon.c`
//! that touch neither the environment nor the kernel: what `$LISTEN_PID`,
//! `$LISTEN_PIDFDID`, `$LISTEN_FDS` and `$LISTEN_FDNAMES` amount to, what
//! `$WATCHDOG_USEC` and `$WATCHDOG_PID` do, which socket address
//! `$NOTIFY_SOCKET` names, the control messages that go with a
//! notification, and how the address of a socket is compared in the
//! `sd_is_socket*()` functions. [`crate::sd_daemon`] reads the variables,
//! makes the system calls and calls these.
//!
//! The code sits in `verus!` and is checked by [Verus]. Verus proves, for
//! all inputs:
//!
//! - nothing here panics;
//! - [`listen_decide`]: descriptors are announced (a result above zero)
//!   only if `$LISTEN_PID` is set and is this process, `$LISTEN_PIDFDID`,
//!   if set and if the process knows its own, is this process too, and
//!   `$LISTEN_FDS` is set; the result is then the number in `$LISTEN_FDS`,
//!   and `3 + n` does not overflow an `int`. An unset `$LISTEN_PID` or
//!   `$LISTEN_FDS`, or another process's pid, gives 0;
//! - [`listen_names`]: the names returned are as many as the descriptors;
//!   they are the entries of `$LISTEN_FDNAMES` if it is set, which fails
//!   with `EINVAL` when their number differs, and `unknown` each if not;
//! - [`watchdog_decide`]: the watchdog is reported enabled only with a
//!   `$WATCHDOG_USEC` that is above zero and not `UINT64_MAX`, and a
//!   `$WATCHDOG_PID` that is unset or this process; the interval reported
//!   is the number in `$WATCHDOG_USEC`;
//! - [`unix_address`]: for a `$NOTIFY_SOCKET` that starts with `@` the
//!   address is the name with the `@` replaced by a NUL byte and no
//!   terminator; for one that starts with `/` it is the path and its NUL;
//!   anything shorter than two bytes or longer than fits `sun_path` with a
//!   NUL is refused;
//! - [`control`]: the control buffer has the size `CMSG_SPACE()` gives for
//!   the descriptors plus that for the credentials, and none when there
//!   are neither; its bytes are the kernel's `cmsghdr` layout
//!   (`control_bytes()`): an `SCM_RIGHTS` header, the descriptors and
//!   their padding, then an `SCM_CREDENTIALS` header and `struct ucred`,
//!   each field little-endian;
//! - [`pid_of`]: a pid is 1 to `INT_MAX`.
//!
//! "The number in" a variable means the result of [`env_u64`] or
//! [`env_int`]; these call `safe_atou()` and `safe_atoi()` of
//! `sd_unit_file::parse`, whose reading of digits is specified there
//! (`strtoull()`) but not carried through to here. That the numbers and
//! every errno value are upstream's is what `daemon_differential` tests.
//!
//! Not proved: [`vsock_address`], [`inet_match`], [`sockaddr_match`],
//! [`unix_match`] and [`invocation_key_check`] beyond freedom from
//! panics.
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
    clippy::manual_memcpy,
    clippy::collapsible_match,
    clippy::single_match,
    clippy::byte_char_slices,
    clippy::vec_init_then_push
)]

use crate::sys::{fd_cloexec, Fd};
#[cfg(verus_keep_ghost)]
use sd_unit_file::parse::plain_decimal;
use sd_unit_file::parse::{parse_uid, safe_atoi, safe_atou, AtoFlags};
use sd_unit_file::words::{opts, split};
use sd_verified::bytes::{bytes_eq, find_last, range_eq};
#[cfg(verus_keep_ghost)]
use sd_verified::num::digits_value;
use sd_verified::num::strtoull;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

pub const EPERM: i32 = 1;

pub const ENXIO: i32 = 6;

pub const E2BIG: i32 = 7;

pub const EINVAL: i32 = 22;

pub const ERANGE: i32 = 34;

pub const ENAMETOOLONG: i32 = 36;

pub const EPROTO: i32 = 71;

pub const EAFNOSUPPORT: i32 = 97;

pub const EUCLEAN: i32 = 117;

pub const SD_LISTEN_FDS_START: i32 = 3;

pub const SCM_MAX_FD: usize = 253;

pub const SOCK_STREAM: i32 = 1;

pub const SOCK_DGRAM: i32 = 2;

pub const SOCK_SEQPACKET: i32 = 5;

pub const VMADDR_CID_ANY: u32 = 0xffff_ffff;

/// A positive errno value.
pub open spec fn is_errno(e: i32) -> bool {
    0 < e < 4096
}

/// An errno value from a parser, kept inside upstream's range.
pub(crate) fn errno_of(e: i32) -> (r: i32)
    ensures
        is_errno(r),
{
    if 0 < e && e < 4096 {
        e
    } else {
        EINVAL
    }
}

/// `safe_atou64()`: the number in an environment variable.
// port: src/basic/parse-util.h safe_atou64 tested=daemon_differential
pub fn env_u64(s: &[u8]) -> (r: Result<u64, i32>)
    ensures
        r matches Err(e) ==> is_errno(e),
        plain_decimal(s@) && digits_value(s@, 0, s.len() as int, 10) <= u64::MAX ==> r == Ok::<u64, i32>(
            digits_value(s@, 0, s.len() as int, 10) as u64,
        ),
{
    let flags = AtoFlags { refuse_plus_minus: false, refuse_leading_zero: false, refuse_leading_whitespace: false };
    match safe_atou(s, 0, &flags, u64::MAX) {
        Ok(v) => Ok(v),
        Err(e) => Err(errno_of(e)),
    }
}

/// `safe_atou()`: an `unsigned`.
pub fn env_u32(s: &[u8]) -> (r: Result<u32, i32>)
    ensures
        r matches Err(e) ==> is_errno(e),
{
    let flags = AtoFlags { refuse_plus_minus: false, refuse_leading_zero: false, refuse_leading_whitespace: false };
    match safe_atou(s, 0, &flags, 0xffff_ffff) {
        Ok(v) => Ok(v as u32),
        Err(e) => Err(errno_of(e)),
    }
}

/// `safe_atoi()`: the `int` in an environment variable.
pub fn env_int(s: &[u8]) -> (r: Result<i32, i32>)
    ensures
        r matches Err(e) ==> is_errno(e),
{
    match safe_atoi(s, -0x8000_0000, 0x7fff_ffff) {
        Ok(v) => Ok(v as i32),
        Err(e) => Err(errno_of(e)),
    }
}

/// `parse_pid()` after `safe_atolu()`: a pid is 1 to `INT_MAX`, anything
/// else `ERANGE`.
// port: src/basic/parse-util.c parse_pid tested=daemon_differential
pub fn pid_of(r: Result<u64, i32>) -> (p: Result<i32, i32>)
    requires
        r matches Err(e) ==> is_errno(e),
    ensures
        match p {
            Ok(pid) => r == Ok::<u64, i32>(pid as u64) && 0 < pid,
            Err(e) => is_errno(e) && (r matches Ok(v) ==> v == 0 || v > 0x7fff_ffff),
        },
{
    match r {
        Ok(v) => if 0 < v && v <= 0x7fff_ffff {
            Ok(v as i32)
        } else {
            Err(ERANGE)
        },
        Err(e) => Err(e),
    }
}

/// What the environment says about passed descriptors, each variable as
/// `None` when unset and else as the outcome of parsing it.
pub struct ListenEnv {
    /// `$LISTEN_PID`, through `safe_atolu()`.
    pub pid: Option<Result<u64, i32>>,
    /// `$LISTEN_PIDFDID`, through `safe_atou64()`.
    pub pidfdid: Option<Result<u64, i32>>,
    /// `$LISTEN_FDS`, through `safe_atoi()`.
    pub fds: Option<Result<i32, i32>>,
}

/// The errors in it are errno values.
pub open spec fn listen_env_ok(env: ListenEnv) -> bool {
    &&& env.pid matches Some(Err(e)) ==> is_errno(e)
    &&& env.pidfdid matches Some(Err(e)) ==> is_errno(e)
    &&& env.fds matches Some(Err(e)) ==> is_errno(e)
}

/// The descriptors are meant for the process `pid` with pidfd inode
/// number `own_pidfdid`, if it knows it.
pub open spec fn listen_for_us(env: ListenEnv, pid: i32, own_pidfdid: Option<u64>) -> bool {
    &&& env.pid == Some(Ok::<u64, i32>(pid as u64))
    &&& match (env.pidfdid, own_pidfdid) {
        (Some(Ok(theirs)), Some(ours)) => theirs == ours,
        (Some(Err(_)), _) => false,
        _ => true,
    }
}

/// `sd_listen_fds()` before it touches a descriptor: how many were
/// passed, 0 if none are for this process.
// port: src/libsystemd/sd-daemon/sd-daemon.c sd_listen_fds tested=daemon_differential
pub fn listen_decide(env: &ListenEnv, pid: i32, own_pidfdid: Option<u64>) -> (r: Result<i32, i32>)
    requires
        listen_env_ok(*env),
        pid > 0,
    ensures
        match r {
            Ok(n) => {
                &&& 0 <= n <= i32::MAX - SD_LISTEN_FDS_START
                &&& n > 0 ==> listen_for_us(*env, pid, own_pidfdid) && env.fds == Some(Ok::<i32, i32>(n))
            },
            Err(e) => is_errno(e),
        },
        env.pid.is_none() ==> r == Ok::<i32, i32>(0),
        (env.pid matches Some(Ok(p)) && 0 < p <= i32::MAX && p != pid as u64) ==> r == Ok::<i32, i32>(0),
        (listen_for_us(*env, pid, own_pidfdid) && env.fds.is_none()) ==> r == Ok::<i32, i32>(0),
{
    let theirs = match env.pid {
        None => return Ok(0),
        Some(p) => match pid_of(p) {
            Ok(p) => p,
            Err(e) => return Err(e),
        },
    };
    if theirs != pid {
        return Ok(0);
    }
    match env.pidfdid {
        None => {},
        Some(Err(e)) => return Err(e),
        Some(Ok(id)) => match own_pidfdid {
            Some(own) => if id != own {
                return Ok(0);
            },
            None => {},
        },
    }
    let n = match env.fds {
        None => return Ok(0),
        Some(Err(e)) => return Err(e),
        Some(Ok(n)) => n,
    };
    if n <= 0 || n > i32::MAX - SD_LISTEN_FDS_START {
        return Err(EINVAL);
    }
    Ok(n)
}

/// `sd_listen_fds()` on the descriptors: close-on-exec is set on each of
/// the `n` descriptors from 3 on, in order, and the first failure ends it.
pub fn cloexec_passed(n: i32) -> (r: Result<i32, i32>)
    requires
        0 < n <= i32::MAX - SD_LISTEN_FDS_START,
    ensures
        match r {
            Ok(m) => m == n,
            Err(e) => is_errno(e),
        },
{
    let mut fd: i32 = SD_LISTEN_FDS_START;
    while fd < SD_LISTEN_FDS_START + n
        invariant
            SD_LISTEN_FDS_START <= fd <= SD_LISTEN_FDS_START + n,
            0 < n <= i32::MAX - SD_LISTEN_FDS_START,
        decreases SD_LISTEN_FDS_START + n - fd,
    {
        match Fd::new(fd) {
            Some(f) => match fd_cloexec(&f) {
                Ok(()) => {},
                Err(e) => return Err(e),
            },
            None => {},
        }
        fd += 1;
    }
    Ok(n)
}

/// `"unknown"`.
pub open spec fn unknown() -> Seq<u8> {
    seq![b'u', b'n', b'k', b'n', b'o', b'w', b'n']
}

/// The views of the strings of a list.
pub open spec fn views(l: Seq<Vec<u8>>) -> Seq<Seq<u8>> {
    l.map_values(|v: Vec<u8>| v@)
}

/// `$LISTEN_FDNAMES` split at its colons: `strv_split_full()` with
/// `EXTRACT_DONT_COALESCE_SEPARATORS`, which, like every use of
/// `extract_first_word()` without `EXTRACT_RETAIN_ESCAPE`, drops a
/// backslash and keeps the character after it, and fails on a backslash
/// at the end.
// port: src/basic/strv.c strv_split_full partial
pub fn split_names(e: &[u8]) -> (r: Result<Vec<Vec<u8>>, i32>)
    ensures
        r matches Err(e) ==> e == EINVAL,
{
    let colon: [u8; 1] = [b':'];
    // EXTRACT_DONT_COALESCE_SEPARATORS = 1 << 6
    let o = opts(0x40);
    match split(e, &colon, &o) {
        Ok(l) => Ok(l),
        Err(_) => Err(EINVAL),
    }
}

/// The names `sd_listen_fds_with_names()` returns for `n` descriptors.
// port: src/libsystemd/sd-daemon/sd-daemon.c sd_listen_fds_with_names tested=daemon_differential
pub fn listen_names(names: Option<Vec<Vec<u8>>>, n: i32) -> (r: Result<Vec<Vec<u8>>, i32>)
    requires
        n > 0,
    ensures
        match r {
            Ok(l) => l@.len() == n && match names {
                Some(given) => l == given,
                None => forall|i: int| 0 <= i < n ==> (#[trigger] l@[i])@ == unknown(),
            },
            Err(e) => e == EINVAL && (names matches Some(given) && given@.len() != n),
        },
{
    match names {
        Some(given) => {
            if given.len() != n as usize {
                return Err(EINVAL);
            }
            Ok(given)
        },
        None => {
            let mut l: Vec<Vec<u8>> = Vec::new();
            let mut i: i32 = 0;
            while i < n
                invariant
                    0 <= i <= n,
                    l@.len() == i,
                    forall|j: int| 0 <= j < i ==> (#[trigger] l@[j])@ == unknown(),
                decreases n - i,
            {
                let mut name: Vec<u8> = Vec::new();
                name.push(b'u');
                name.push(b'n');
                name.push(b'k');
                name.push(b'n');
                name.push(b'o');
                name.push(b'w');
                name.push(b'n');
                assert(name@ =~= unknown());
                l.push(name);
                i += 1;
            }
            Ok(l)
        },
    }
}

/// `sd_watchdog_enabled()`: the interval if the watchdog is on for this
/// process, `None` if it is not. `usec` and `watchdog_pid` are
/// `$WATCHDOG_USEC` and `$WATCHDOG_PID`, unset or parsed.
// port: src/libsystemd/sd-daemon/sd-daemon.c sd_watchdog_enabled tested=daemon_differential
pub fn watchdog_decide(usec: Option<Result<u64, i32>>, watchdog_pid: Option<Result<u64, i32>>, pid: i32) -> (r: Result<Option<u64>, i32>)
    requires
        usec matches Some(Err(e)) ==> is_errno(e),
        watchdog_pid matches Some(Err(e)) ==> is_errno(e),
        pid > 0,
    ensures
        match r {
            Ok(Some(u)) => {
                &&& usec == Some(Ok::<u64, i32>(u))
                &&& 0 < u < u64::MAX
                &&& (watchdog_pid.is_none() || watchdog_pid == Some(Ok::<u64, i32>(pid as u64)))
            },
            Ok(None) => usec.is_none() || (watchdog_pid matches Some(Ok(p)) && p != pid as u64),
            Err(e) => is_errno(e),
        },
        usec.is_none() ==> r == Ok::<Option<u64>, i32>(None),
{
    let u = match usec {
        None => return Ok(None),
        Some(Err(e)) => return Err(e),
        Some(Ok(u)) => u,
    };
    // timestamp_is_set()
    if u == 0 || u == u64::MAX {
        return Err(EINVAL);
    }
    match watchdog_pid {
        None => {},
        Some(p) => match pid_of(p) {
            Ok(p) => if p != pid {
                return Ok(None);
            },
            Err(e) => return Err(e),
        },
    }
    Ok(Some(u))
}

/// A socket address to send to.
pub struct Address {
    /// The `struct sockaddr`, as many bytes as its `size`.
    pub bytes: Vec<u8>,
    /// `AF_UNIX` or `AF_VSOCK`.
    pub family: u16,
    /// The socket type asked for, 0 for none.
    pub ty: i32,
    /// The CID of an `AF_VSOCK` address.
    pub cid: u32,
}

/// `sizeof(sun_path)`.
pub const SUN_PATH: usize = 108;

/// `AF_UNIX` as the two bytes of `sun_family`.
pub open spec fn unix_family() -> Seq<u8> {
    seq![1u8, 0u8]
}

/// The `struct sockaddr_un` for `$NOTIFY_SOCKET=e`: an abstract name
/// after a NUL and without terminator for `@name`, the path and its NUL
/// for `/path`.
pub open spec fn unix_addr_spec(e: Seq<u8>) -> Seq<u8> {
    if e[0] == b'@' {
        unix_family().add(seq![0u8]).add(e.subrange(1, e.len() as int))
    } else {
        unix_family().add(e).add(seq![0u8])
    }
}

/// `socket_address_parse_unix()`: `EPROTO` if `e` starts with neither `/`
/// nor `@`.
// port: src/basic/socket-util.c socket_address_parse_unix tested=daemon_differential
// port: src/basic/socket-util.c sockaddr_un_set_path tested=daemon_differential
pub fn unix_address(e: &[u8]) -> (r: Result<Address, i32>)
    ensures
        match r {
            Ok(a) => {
                &&& e@.len() >= 2 && (e@[0] == b'/' || e@[0] == b'@')
                &&& e@.len() + 1 <= SUN_PATH
                &&& a.bytes@ == unix_addr_spec(e@)
                &&& a.family == 1 && a.ty == 0
            },
            Err(err) => {
                &&& err == EPROTO || err == EINVAL || err == ENAMETOOLONG
                &&& err == EPROTO <==> (e@.len() == 0 || (e@[0] != b'/' && e@[0] != b'@'))
            },
        },
{
    if e.len() == 0 || (e[0] != b'/' && e[0] != b'@') {
        return Err(EPROTO);
    }
    if e.len() < 2 {
        return Err(EINVAL);
    }
    if e.len() >= SUN_PATH {
        return Err(if e[0] == b'@' { EINVAL } else { ENAMETOOLONG });
    }
    let mut bytes: Vec<u8> = Vec::new();
    bytes.push(1);
    bytes.push(0);
    if e[0] == b'@' {
        bytes.push(0);
        let mut i: usize = 1;
        while i < e.len()
            invariant
                1 <= i <= e.len(),
                bytes@ == unix_family().add(seq![0u8]).add(e@.subrange(1, i as int)),
            decreases e.len() - i,
        {
            bytes.push(e[i]);
            i += 1;
            assert(bytes@ =~= unix_family().add(seq![0u8]).add(e@.subrange(1, i as int)));
        }
    } else {
        let mut i: usize = 0;
        while i < e.len()
            invariant
                i <= e.len(),
                bytes@ == unix_family().add(e@.subrange(0, i as int)),
            decreases e.len() - i,
        {
            bytes.push(e[i]);
            i += 1;
            assert(bytes@ =~= unix_family().add(e@.subrange(0, i as int)));
        }
        bytes.push(0);
        assert(e@.subrange(0, e@.len() as int) =~= e@);
        assert(bytes@ =~= unix_family().add(e@).add(seq![0u8]));
    }
    Ok(Address { bytes, family: 1, ty: 0, cid: 0 })
}

/// Whether `s[at..]` starts with `lit`; where it ends if so.
fn after(s: &[u8], lit: &[u8]) -> (r: Option<usize>)
    ensures
        r matches Some(i) ==> i == lit.len() && i <= s.len(),
{
    if s.len() >= lit.len() && bytes_eq(slice_subrange(s, 0, lit.len()), lit) {
        Some(lit.len())
    } else {
        None
    }
}

/// `vsock_parse_cid()`.
// port: src/basic/socket-util.c vsock_parse_cid tested=daemon_differential
fn vsock_cid(s: &[u8]) -> (r: Result<u32, i32>)
    ensures
        r matches Err(e) ==> is_errno(e),
{
    let hypervisor: [u8; 10] = [b'h', b'y', b'p', b'e', b'r', b'v', b'i', b's', b'o', b'r'];
    let local: [u8; 5] = [b'l', b'o', b'c', b'a', b'l'];
    let host: [u8; 4] = [b'h', b'o', b's', b't'];
    let any: [u8; 3] = [b'a', b'n', b'y'];
    let minus: [u8; 2] = [b'-', b'1'];
    if bytes_eq(s, &hypervisor) {
        Ok(0)
    } else if bytes_eq(s, &local) {
        Ok(1)
    } else if bytes_eq(s, &host) {
        Ok(2)
    } else if bytes_eq(s, &any) || bytes_eq(s, &minus) {
        Ok(VMADDR_CID_ANY)
    } else {
        env_u32(s)
    }
}

/// The four bytes of `v` in the byte order of the two architectures this
/// builds for.
fn push_u32(out: &mut Vec<u8>, v: u32)
    ensures
        final(out)@.len() == old(out)@.len() + 4,
        final(out)@ == old(out)@ + u32_le(v),
{
    out.push(v as u8);
    out.push((v >> 8) as u8);
    out.push((v >> 16) as u8);
    out.push((v >> 24) as u8);
    assert(out@ == old(out)@ + u32_le(v));
}

/// `socket_address_parse_vsock()`: `vsock:CID:PORT` and its variants with
/// a socket type. `EPROTO` if `e` has none of the prefixes.
// port: src/basic/socket-util.c socket_address_parse_vsock tested=daemon_differential
// port: src/basic/socket-util.c vsock_parse_port tested=daemon_differential
pub fn vsock_address(e: &[u8]) -> (r: Result<Address, i32>)
    ensures
        match r {
            Ok(a) => a.family == 40 && a.bytes@.len() == 16,
            Err(err) => is_errno(err),
        },
{
    let p0: [u8; 6] = [b'v', b's', b'o', b'c', b'k', b':'];
    let p1: [u8; 12] = [b'v', b's', b'o', b'c', b'k', b'-', b'd', b'g', b'r', b'a', b'm', b':'];
    let p2: [u8; 16] = [b'v', b's', b'o', b'c', b'k', b'-', b's', b'e', b'q', b'p', b'a', b'c', b'k', b'e', b't', b':'];
    let p3: [u8; 13] = [b'v', b's', b'o', b'c', b'k', b'-', b's', b't', b'r', b'e', b'a', b'm', b':'];
    let (start, ty) = match after(e, &p0) {
        Some(i) => (i, 0),
        None => match after(e, &p1) {
            Some(i) => (i, SOCK_DGRAM),
            None => match after(e, &p2) {
                Some(i) => (i, SOCK_SEQPACKET),
                None => match after(e, &p3) {
                    Some(i) => (i, SOCK_STREAM),
                    None => return Err(EPROTO),
                },
            },
        },
    };
    // strchr(cid_start, ':')
    let mut colon = start;
    while colon < e.len() && e[colon] != b':'
        invariant
            start <= colon <= e.len(),
        decreases e.len() - colon,
    {
        colon += 1;
    }
    if colon == e.len() {
        return Err(EINVAL);
    }
    let port = match env_u32(slice_subrange(e, colon + 1, e.len())) {
        Ok(p) => p,
        Err(err) => return Err(err),
    };
    // VMADDR_PORT_ANY
    if port == 0xffff_ffff {
        return Err(EINVAL);
    }
    let cid = if colon == start {
        VMADDR_CID_ANY
    } else {
        match vsock_cid(slice_subrange(e, start, colon)) {
            Ok(c) => c,
            Err(err) => return Err(err),
        }
    };
    // struct sockaddr_vm: family, reserved, port, cid, flags and zeros.
    let mut bytes: Vec<u8> = Vec::new();
    bytes.push(40);
    bytes.push(0);
    bytes.push(0);
    bytes.push(0);
    push_u32(&mut bytes, port);
    push_u32(&mut bytes, cid);
    push_u32(&mut bytes, 0);
    Ok(Address { bytes, family: 40, ty, cid })
}

/// The address `$NOTIFY_SOCKET` names: `AF_UNIX` or `AF_VSOCK`, nothing
/// else, and no `AF_VSOCK` address without a CID.
pub fn notify_address(e: &[u8]) -> (r: Result<Address, i32>)
    ensures
        r matches Err(err) ==> is_errno(err),
        (e@.len() >= 1 && (e@[0] == b'/' || e@[0] == b'@')) ==> match r {
            Ok(a) => a.bytes@ == unix_addr_spec(e@) && a.family == 1,
            Err(err) => err == EINVAL || err == ENAMETOOLONG,
        },
{
    let a = match unix_address(e) {
        Ok(a) => return Ok(a),
        Err(err) => if err != EPROTO {
            return Err(err);
        } else {
            match vsock_address(e) {
                Ok(a) => a,
                Err(err) => return Err(err),
            }
        },
    };
    if a.cid == VMADDR_CID_ANY {
        return Err(EINVAL);
    }
    Ok(a)
}

/// `CMSG_ALIGN()`.
pub open spec fn cmsg_align(n: int) -> int {
    (n + 7) / 8 * 8
}

/// `CMSG_SPACE()`: a 16 byte header and the aligned payload.
pub open spec fn cmsg_space(n: int) -> int {
    16 + cmsg_align(n)
}

/// The size of the control buffer for `n_fds` descriptors and, if
/// `ucred`, credentials: what upstream computes for `msg_controllen`.
pub open spec fn control_len(n_fds: int, ucred: bool) -> int {
    (if n_fds > 0 { cmsg_space(4 * n_fds) } else { 0 }) + (if ucred { cmsg_space(12) } else { 0 })
}

/// A `u32` as the machine's four little-endian bytes, as `push_u32` writes
/// it.
pub open spec fn u32_le(v: u32) -> Seq<u8> {
    seq![v as u8, (v >> 8) as u8, (v >> 16) as u8, (v >> 24) as u8]
}

/// A run of `n` zero bytes, as `push_zeros` writes it.
pub open spec fn zeros(n: int) -> Seq<u8>
    decreases n,
{
    if n <= 0 {
        Seq::empty()
    } else {
        zeros(n - 1).push(0u8)
    }
}

/// The 16 bytes of a `struct cmsghdr` with `SOL_SOCKET` and type `ty` for a
/// payload of `payload` bytes: the 8-byte `cmsg_len` (which counts the
/// header), the 4-byte `cmsg_level` (1, `SOL_SOCKET`) and the 4-byte
/// `cmsg_type`, all little-endian.
pub open spec fn cmsg_header_bytes(payload: int, ty: u32) -> Seq<u8> {
    u32_le((16 + payload) as u32) + u32_le(0) + u32_le(1) + u32_le(ty)
}

/// The descriptor payload of an `SCM_RIGHTS` message: each descriptor as a
/// little-endian `u32`, in order.
pub open spec fn fds_payload(fds: Seq<i32>) -> Seq<u8>
    decreases fds.len(),
{
    if fds.len() == 0 {
        Seq::empty()
    } else {
        fds_payload(fds.drop_last()) + u32_le(fds.last() as u32)
    }
}

/// The `SCM_CREDENTIALS` part of the control buffer: the header, the
/// `struct ucred` and its padding, or nothing when no credentials are sent.
pub open spec fn control_bytes_creds(ucred: Option<Ucred>) -> Seq<u8> {
    match ucred {
        Some(c) => cmsg_header_bytes(12, 2) + u32_le(c.pid as u32) + u32_le(c.uid) + u32_le(c.gid) + zeros(4),
        None => Seq::empty(),
    }
}

/// The exact bytes of the control buffer: an `SCM_RIGHTS` message with the
/// descriptors if there are any, each cmsg padded to an 8-byte boundary,
/// then an `SCM_CREDENTIALS` message if `ucred` is given. This is the
/// kernel's `cmsghdr` layout.
pub open spec fn control_bytes(fds: Seq<i32>, ucred: Option<Ucred>) -> Seq<u8> {
    let n = 4 * fds.len() as int;
    let rights = if fds.len() > 0 {
        cmsg_header_bytes(n, 1) + fds_payload(fds) + zeros(cmsg_align(n) - n)
    } else {
        Seq::empty()
    };
    rights + control_bytes_creds(ucred)
}

fn push_zeros(out: &mut Vec<u8>, n: usize)
    ensures
        final(out)@.len() == old(out)@.len() + n,
        final(out)@ == old(out)@ + zeros(n as int),
{
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            out@.len() == old(out)@.len() + i,
            out@ == old(out)@ + zeros(i as int),
        decreases n - i,
    {
        proof {
            assert(zeros((i + 1) as int) == zeros(i as int).push(0u8));
            assert((old(out)@ + zeros(i as int)).push(0u8) =~= old(out)@ + zeros(i as int).push(0u8));
        }
        out.push(0);
        i += 1;
    }
}

/// A `struct cmsghdr` with `SOL_SOCKET`: the length, which counts the
/// header, the level and the type.
fn push_cmsg_header(out: &mut Vec<u8>, payload: usize, ty: u32)
    requires
        payload <= 4 * SCM_MAX_FD,
    ensures
        final(out)@.len() == old(out)@.len() + 16,
        final(out)@ == old(out)@ + cmsg_header_bytes(payload as int, ty),
{
    let len = (16 + payload) as u32;
    push_u32(out, len);
    push_u32(out, 0);
    push_u32(out, 1);
    push_u32(out, ty);
    assert(out@ == old(out)@ + cmsg_header_bytes(payload as int, ty)) by {
        assert(cmsg_header_bytes(payload as int, ty) == u32_le(len) + u32_le(0) + u32_le(1) + u32_le(ty));
        assert(out@ =~= old(out)@ + u32_le(len) + u32_le(0) + u32_le(1) + u32_le(ty));
    }
}

/// Credentials to send: `struct ucred`.
pub struct Ucred {
    pub pid: i32,
    pub uid: u32,
    pub gid: u32,
}

/// The control messages of a notification: `SCM_RIGHTS` with the
/// descriptors if there are any, then `SCM_CREDENTIALS` if asked for.
pub fn control(fds: &[i32], ucred: Option<Ucred>) -> (r: Vec<u8>)
    requires
        fds.len() <= SCM_MAX_FD,
    ensures
        r@.len() == control_len(fds.len() as int, ucred.is_some()),
        r@ == control_bytes(fds@, ucred),
{
    let mut out: Vec<u8> = Vec::new();
    let ghost rights: Seq<u8> = if fds.len() > 0 {
        cmsg_header_bytes(4 * fds.len(), 1) + fds_payload(fds@) + zeros(
            cmsg_align(4 * fds.len() as int) - 4 * fds.len() as int,
        )
    } else {
        Seq::empty()
    };
    if fds.len() > 0 {
        push_cmsg_header(&mut out, 4 * fds.len(), 1);
        assert(fds@.take(0int) =~= Seq::<i32>::empty());
        let mut i: usize = 0;
        while i < fds.len()
            invariant
                i <= fds.len() <= SCM_MAX_FD,
                out@.len() == 16 + 4 * i,
                out@ == cmsg_header_bytes(4 * fds.len(), 1) + fds_payload(fds@.take(i as int)),
            decreases fds.len() - i,
        {
            let ghost before = out@;
            push_u32(&mut out, fds[i] as u32);
            proof {
                assert(fds@.take((i + 1) as int).drop_last() =~= fds@.take(i as int));
                assert(fds@.take((i + 1) as int).last() == fds@[i as int]);
                assert(fds_payload(fds@.take((i + 1) as int)) == fds_payload(fds@.take(i as int)) + u32_le(
                    fds@[i as int] as u32,
                ));
                assert(out@ =~= cmsg_header_bytes(4 * fds.len(), 1) + fds_payload(fds@.take((i + 1) as int)));
            }
            i += 1;
        }
        assert(fds@.take(fds.len() as int) =~= fds@);
        let pad = (8 - (4 * fds.len()) % 8) % 8;
        assert(pad as int == cmsg_align(4 * fds.len() as int) - 4 * fds.len() as int) by (nonlinear_arith)
            requires
                pad == (8 - (4 * fds.len()) % 8) % 8,
                fds.len() <= SCM_MAX_FD,
        ;
        push_zeros(&mut out, pad);
        assert(out@.len() == cmsg_space(4 * fds.len()));
        assert(out@ =~= rights);
    } else {
        assert(out@ =~= rights);
    }
    match ucred {
        Some(c) => {
            let ghost before = out@;
            push_cmsg_header(&mut out, 12, 2);
            push_u32(&mut out, c.pid as u32);
            push_u32(&mut out, c.uid);
            push_u32(&mut out, c.gid);
            push_zeros(&mut out, 4);
            assert(out@ =~= before + cmsg_header_bytes(12, 2) + u32_le(c.pid as u32) + u32_le(c.uid) + u32_le(
                c.gid,
            ) + zeros(4));
            assert(out@ =~= rights + control_bytes_creds(ucred));
        },
        None => {
            assert(out@ =~= rights + control_bytes_creds(ucred));
        },
    }
    assert(out@ =~= control_bytes(fds@, ucred));
    out
}

/// Two bytes as a number in the machine's byte order.
fn u16_at(b: &[u8], at: usize) -> u16
    requires
        at + 2 <= b.len(),
{
    (b[at] as u16) | ((b[at + 1] as u16) << 8)
}

/// `sa_family` of a socket name of `len` bytes: `EINVAL` if it is shorter
/// than the field.
pub fn family_of(name: &[u8; 128], len: u32) -> (r: Result<u16, i32>)
    ensures
        r matches Err(e) ==> e == EINVAL,
{
    if len < 2 {
        return Err(EINVAL);
    }
    Ok(u16_at(name, 0))
}

/// The comparison of `sd_is_socket_inet()`: `name` is what
/// `getsockname()` gave, `family` 0 or the family asked for, `port` 0 or
/// the port.
// port: src/libsystemd/sd-daemon/sd-daemon.c sd_is_socket_inet tested=daemon_differential
// port: src/basic/socket-util.c sockaddr_port partial
pub fn inet_match(name: &[u8; 128], len: u32, family: i32, port: u16) -> (r: Result<bool, i32>)
    ensures
        r matches Err(e) ==> e == EINVAL,
{
    let f = match family_of(name, len) {
        Ok(f) => f,
        Err(e) => return Err(e),
    };
    if f != 2 && f != 10 {
        return Ok(false);
    }
    if family != 0 && f as i32 != family {
        return Ok(false);
    }
    if port > 0 {
        // sin_port and sin6_port are at the same place, in network order.
        let sa_port = ((name[2] as u16) << 8) | (name[3] as u16);
        return Ok(port == sa_port);
    }
    Ok(true)
}

/// The comparison of `sd_is_socket_sockaddr()`: `addr` is the caller's
/// `struct sockaddr`, at least two bytes of `AF_INET` or `AF_INET6`.
// port: src/libsystemd/sd-daemon/sd-daemon.c sd_is_socket_sockaddr tested=daemon_differential
pub fn sockaddr_match(name: &[u8; 128], len: u32, addr: &[u8]) -> (r: Result<bool, i32>)
    requires
        addr.len() >= 2,
    ensures
        r matches Err(e) ==> e == EINVAL,
{
    let f = match family_of(name, len) {
        Ok(f) => f,
        Err(e) => return Err(e),
    };
    let want = u16_at(addr, 0);
    if f != want {
        return Ok(false);
    }
    if f == 2 {
        if len < 16 || addr.len() < 16 {
            return Err(EINVAL);
        }
        // sin_port, unless the caller's is 0.
        if (addr[2] != 0 || addr[3] != 0) && !range_eq(name, 2, addr, 2, 2) {
            return Ok(false);
        }
        Ok(range_eq(name, 4, addr, 4, 4))
    } else {
        if len < 28 || addr.len() < 28 {
            return Err(EINVAL);
        }
        // sin6_port, sin6_flowinfo and sin6_scope_id, each unless 0.
        if (addr[2] != 0 || addr[3] != 0) && !range_eq(name, 2, addr, 2, 2) {
            return Ok(false);
        }
        if (addr[4] != 0 || addr[5] != 0 || addr[6] != 0 || addr[7] != 0) && !range_eq(name, 4, addr, 4, 4) {
            return Ok(false);
        }
        if (addr[24] != 0 || addr[25] != 0 || addr[26] != 0 || addr[27] != 0) && !range_eq(name, 24, addr, 24, 4) {
            return Ok(false);
        }
        Ok(range_eq(name, 8, addr, 8, 16))
    }
}

/// How `sd_is_socket_unix()` was asked: see `cabi::UnixPath`.
pub enum UnixWant<'a> {
    /// Any `AF_UNIX` socket.
    Any,
    /// An unnamed socket: an empty path.
    Unnamed,
    /// A path, with the byte after it.
    Path(&'a [u8]),
    /// An abstract name, with its leading NUL.
    Abstract(&'a [u8]),
}

/// The comparison of `sd_is_socket_unix()`, for a name of family
/// `AF_UNIX`.
// port: src/libsystemd/sd-daemon/sd-daemon.c sd_is_socket_unix tested=daemon_differential
pub fn unix_match(name: &[u8; 128], len: u32, want: &UnixWant<'_>) -> (r: bool) {
    match want {
        UnixWant::Any => true,
        UnixWant::Unnamed => len == 2,
        UnixWant::Path(p) => {
            // l >= offsetof(sun_path) + length + 1, and memcmp() of
            // length + 1 bytes: `p` holds those.
            p.len() <= 126 && len as usize >= 2 + p.len() && range_eq(name, 2, p, 0, p.len())
        },
        UnixWant::Abstract(p) => p.len() <= 126 && len as usize == 2 + p.len() && range_eq(name, 2, p, 0, p.len()),
    }
}

/// `get_invocation_from_keyring()` after `keyring_describe()`: the
/// description is `type;uid;gid;perm;description`, and the key counts
/// only if it belongs to root, group root, and gives nobody but possessor
/// and owner the rights to view, read and search.
// port: src/libsystemd/sd-id128/sd-id128.c get_invocation_from_keyring partial
pub fn invocation_key_check(description: &[u8]) -> (r: Result<(), i32>)
    ensures
        r matches Err(e) ==> is_errno(e),
{
    let d = match find_last(description, description.len(), b';') {
        Some(d) => d,
        None => return Err(EUCLEAN),
    };
    let p = match find_last(description, d, b';') {
        Some(p) => p,
        None => return Err(EUCLEAN),
    };
    // strtoul(p + 1, &e, 16) on the string that ends at d.
    let field = slice_subrange(description, p + 1, d);
    let n = strtoull(field, 0, 16);
    if n.overflow {
        return Err(ERANGE);
    }
    if n.end == 0 || n.end != field.len() {
        return Err(EUCLEAN);
    }
    let perms: u64 = if n.negative { 0u64.wrapping_sub(n.value) } else { n.value };
    // KEY_POS_VIEW|READ|SEARCH and KEY_USR_VIEW|READ|SEARCH
    if perms & !0x0b0b_0000u64 != 0 {
        return Err(EPERM);
    }
    let g = match find_last(description, p, b';') {
        Some(g) => g,
        None => return Err(EUCLEAN),
    };
    match parse_uid(slice_subrange(description, g + 1, p)) {
        Ok(gid) => if gid != 0 {
            return Err(EPERM);
        },
        Err(e) => return Err(e),
    }
    let u = match find_last(description, g, b';') {
        Some(u) => u,
        None => return Err(EUCLEAN),
    };
    match parse_uid(slice_subrange(description, u + 1, g)) {
        Ok(uid) => if uid != 0 {
            return Err(EPERM);
        },
        Err(e) => return Err(e),
    }
    Ok(())
}

} // verus!

#[cfg(test)]
#[allow(clippy::unwrap_used)]
mod tests {
    use super::*;

    #[test]
    fn listen() {
        let env = |pid: &str, fds: &str| ListenEnv { pid: Some(env_u64(pid.as_bytes())), pidfdid: None, fds: Some(env_int(fds.as_bytes())) };
        assert_eq!(listen_decide(&env("42", "3"), 42, None), Ok(3));
        assert_eq!(listen_decide(&env("43", "3"), 42, None), Ok(0));
        assert_eq!(listen_decide(&env("42", "0"), 42, None), Err(EINVAL));
        assert_eq!(listen_decide(&env("42", "-1"), 42, None), Err(EINVAL));
        assert_eq!(listen_decide(&env("42", "2147483645"), 42, None), Err(EINVAL));
        assert_eq!(listen_decide(&env("42", "2147483644"), 42, None), Ok(2147483644));
        assert_eq!(listen_decide(&env("0", "3"), 42, None), Err(ERANGE));
        assert_eq!(listen_decide(&env("x", "3"), 42, None), Err(EINVAL));
        assert_eq!(listen_decide(&env("0x2a", " 0o3"), 42, None), Ok(3));
        let with_id = ListenEnv { pid: Some(Ok(42)), pidfdid: Some(Ok(7)), fds: Some(Ok(1)) };
        assert_eq!(listen_decide(&with_id, 42, Some(7)), Ok(1));
        assert_eq!(listen_decide(&with_id, 42, Some(8)), Ok(0));
        assert_eq!(listen_decide(&with_id, 42, None), Ok(1));
    }

    #[test]
    fn names() {
        assert_eq!(split_names(b"a:b::c"), Ok(vec![b"a".to_vec(), b"b".to_vec(), Vec::new(), b"c".to_vec()]));
        // An empty variable is one empty name, not none.
        assert_eq!(split_names(b""), Ok(vec![Vec::new()]));
        assert_eq!(split_names(b"a\\:b"), Ok(vec![b"a:b".to_vec()]));
        assert_eq!(split_names(b"a\\"), Err(EINVAL));
        assert_eq!(listen_names(None, 2), Ok(vec![b"unknown".to_vec(), b"unknown".to_vec()]));
        assert_eq!(listen_names(Some(vec![b"x".to_vec()]), 2), Err(EINVAL));
        assert_eq!(listen_names(Some(vec![b"x".to_vec()]), 1), Ok(vec![b"x".to_vec()]));
    }

    #[test]
    fn addresses() {
        let a = unix_address(b"/run/x").unwrap();
        assert_eq!(a.bytes, b"\x01\0/run/x\0");
        let a = unix_address(b"@abc").unwrap();
        assert_eq!(a.bytes, b"\x01\0\0abc");
        assert_eq!(unix_address(b"/").err(), Some(EINVAL));
        assert_eq!(unix_address(b"x").err(), Some(EPROTO));
        assert_eq!(unix_address(&[b'/'; 108]).err(), Some(ENAMETOOLONG));
        assert_eq!(unix_address(&[b'@'; 108]).err(), Some(EINVAL));
        assert!(unix_address(&[b'/'; 107]).is_ok());
        let a = notify_address(b"vsock:2:1234").unwrap();
        assert_eq!(a.bytes, [40, 0, 0, 0, 0xd2, 4, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0]);
        assert_eq!(a.ty, 0);
        assert_eq!(notify_address(b"vsock-stream:host:1").map(|a| (a.ty, a.cid)), Ok((SOCK_STREAM, 2)));
        assert_eq!(notify_address(b"vsock::1").err(), Some(EINVAL));
        assert_eq!(notify_address(b"vsock:any:1").err(), Some(EINVAL));
        assert_eq!(notify_address(b"vsock:1").err(), Some(EINVAL));
        assert_eq!(notify_address(b"vsock:1:4294967295").err(), Some(EINVAL));
        assert_eq!(notify_address(b"tcp:1:2").err(), Some(EPROTO));
        assert_eq!(notify_address(b"").err(), Some(EPROTO));
    }

    #[test]
    fn control_messages() {
        assert!(control(&[], None).is_empty());
        let c = control(&[5], None);
        assert_eq!(c, [20, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0]);
        let c = control(&[5, 6], Some(Ucred { pid: 1, uid: 2, gid: 3 }));
        assert_eq!(c.len(), 24 + 32);
        assert_eq!(&c[24..], [28, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0]);
    }

    #[test]
    fn keyring_description() {
        assert_eq!(invocation_key_check(b"user;0;0;0b0b0000;invocation_id"), Ok(()));
        assert_eq!(invocation_key_check(b"user;0;0;3f010000;invocation_id"), Err(EPERM));
        assert_eq!(invocation_key_check(b"user;1000;0;0b0b0000;invocation_id"), Err(EPERM));
        assert_eq!(invocation_key_check(b"user;0;5;0b0b0000;invocation_id"), Err(EPERM));
        assert_eq!(invocation_key_check(b"user;0;0;;invocation_id"), Err(EUCLEAN));
        assert_eq!(invocation_key_check(b"invocation_id"), Err(EUCLEAN));
        assert_eq!(invocation_key_check(b"user;0;x;0b0b0000;invocation_id"), Err(EINVAL));
    }
}
