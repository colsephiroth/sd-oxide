// SPDX-License-Identifier: LGPL-2.1-or-later
//! The socket the sending functions of sd-journal share, and what systemd
//! does with it: `journal_fd_nonblock()` is not in `libsystemd.so.0`, so
//! `journal_send_differential` cannot call it. `systemd-coredump` relies on
//! it changing the very socket `sd_journal_sendv()` sends on.
//!
//! One test, because the socket is one for the process.
#![forbid(unsafe_code)]
#![cfg(not(miri))]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]

use sd_libsystemd::cabi::{IoVecC, IoVecsPtr};
use sd_libsystemd::sd_journal_send::{close_journal_fd, journal_fd_nonblock, sd_journal_sendv};

const O_NONBLOCK: u32 = 0o4000;

/// The descriptors of this process that are sockets, with their flags.
fn sockets() -> Vec<(String, u32)> {
    let mut found: Vec<(String, u32)> = std::fs::read_dir("/proc/self/fd")
        .unwrap()
        .filter_map(|e| {
            let e = e.unwrap();
            let target = std::fs::read_link(e.path()).ok()?;
            if !target.to_str()?.starts_with("socket:") {
                return None;
            }
            let fd = e.file_name().into_string().unwrap();
            let info = std::fs::read_to_string(format!("/proc/self/fdinfo/{fd}")).unwrap();
            let flags = info.lines().find_map(|l| l.strip_prefix("flags:")).unwrap();
            Some((fd, u32::from_str_radix(flags.trim(), 8).unwrap()))
        })
        .collect();
    found.sort();
    found
}

/// Sends nothing: it fails before the message goes out, or nobody listens.
/// On a machine with a journald it leaves an entry there.
fn send() -> i32 {
    let list = [IoVecC::of(b"MESSAGE=test of sd-oxide"), IoVecC::of(b"PRIORITY=7")];
    let (iov, n) = IoVecsPtr::from_slice(&list);
    sd_journal_sendv(iov, n)
}

#[test]
fn one_socket_for_all() {
    let before = sockets();
    let opened = || sockets().into_iter().filter(|s| !before.iter().any(|b| b.0 == s.0)).collect::<Vec<_>>();

    // Many threads that all find no socket end up with the same one.
    std::thread::scope(|scope| {
        for _ in 0..16 {
            scope.spawn(|| assert_eq!(send(), 0));
        }
    });
    let first = opened();
    assert_eq!(first.len(), 1, "{first:?}");
    assert_eq!(first[0].1 & O_NONBLOCK, 0);

    // 1 where something had to change, 0 where not.
    assert_eq!(journal_fd_nonblock(true), 1);
    assert_eq!(journal_fd_nonblock(true), 0);
    let nonblocking = opened();
    assert_eq!(nonblocking.len(), 1);
    assert_eq!(nonblocking[0].0, first[0].0);
    assert_ne!(nonblocking[0].1 & O_NONBLOCK, 0);
    assert_eq!(send(), 0);
    assert_eq!(journal_fd_nonblock(false), 1);

    close_journal_fd();
    assert_eq!(send(), 0);
    assert_eq!(opened(), first);
}
