// SPDX-License-Identifier: LGPL-2.1-or-later
//! The sending half of sd-journal, `src/libsystemd/sd-journal/journal-send.c`:
//! `sd_journal_sendv()` sends a message as one datagram to
//! `/run/systemd/journal/socket`, or, where it is too large for that, as a
//! sealed memfd; `sd_journal_stream_fd()` connects a stream to
//! `/run/systemd/journal/stdout` and writes the header journald expects.
//!
//! The message is made by [`crate::journal_send`], which Verus checks. Here
//! are the socket, the program's name, the memfd and the exported
//! functions. The six that take a `printf()` format are in `variadic.c`,
//! like the three of sd-daemon: the formatting is the C library's.
//!
//! What upstream promises about these functions, and how it is kept:
//!
//! - `sd_journal_sendv()`, `sd_journal_sendv_with_location()` and the two
//!   `sd_journal_stream_fd()` may be called from a signal handler
//!   (sd_journal_print(3), sd_journal_stream_fd(3)), so they allocate no
//!   memory and take no lock. `sd_journal_perror()` allocates none either.
//!   Where upstream uses `alloca()`, the arrays here come in a few sizes
//!   ([`sendv`], [`with_joined`]): one field needs some 500 bytes more of
//!   the stack than there, many need up to three times and a long string up
//!   to four times as much. The one exception is a string of more than 512 KiB, a function
//!   name or the message of `sd_journal_perror()`, which is joined on the
//!   heap.
//! - The sending functions leave `errno` as it was ([`ErrnoGuard`]).
//! - One socket serves the whole process ([`journal_fd`]), so a process
//!   that can open no more descriptors can still log.
//!
//! Compared with v263 by `journal_send_differential`, which also counts
//! the allocations.

use crate::cabi::{IoVecCount, IoVecs, IoVecsPtr, OptStr};
use crate::journal_send::{build, check_field, measure, Shape};
use crate::sd_daemon::fd_inc_sndbuf;
use crate::shim;
use crate::sys::{
    self, ErrnoGuard, Fd, Iovs, AF_UNIX, EAGAIN, EINTR, EINVAL, EIO, EMSGSIZE, ENOBUFS, ENOENT, ENOMEM, EREMOTE, SOCK_DGRAM,
    SOCK_STREAM,
};
use core::ffi::{c_int, CStr};
use core::fmt::Write;
use core::sync::atomic::{AtomicI32, Ordering};
use sd_unit_file::context::log_namespace_name_valid;
use sd_unit_file::lexer::string_is_safe;
use sd_verified::utf8::utf8_valid;
use std::ffi::OsStr;
use std::os::fd::{AsRawFd, IntoRawFd, OwnedFd};
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::OpenOptionsExt;

const SNDBUF_SIZE: c_int = 8 * 1024 * 1024;
const O_PATH: c_int = 0o10000000;

/// `UIO_MAXIOV`: the kernel takes no more pieces in one call.
const IOV_MAX: usize = 1024;

/// `sizeof(sun_path)`.
const SUN_PATH: usize = 108;

/// The `struct sockaddr_un` of `/run/systemd/journal/socket`: the family
/// (both architectures of this crate are little-endian), the path, its NUL.
const JOURNAL_SOCKET: &[u8] = b"\x01\0/run/systemd/journal/socket\0";

/// Bytes on the stack, at most `N`.
struct Buf<const N: usize> {
    bytes: [u8; N],
    len: usize,
}

impl<const N: usize> Buf<N> {
    fn new() -> Buf<N> {
        Buf { bytes: [0; N], len: 0 }
    }

    /// Appends `s`, or nothing and `None` if there is no room.
    fn push(&mut self, s: &[u8]) -> Option<()> {
        let end = self.len.checked_add(s.len())?;
        self.bytes.get_mut(self.len..end)?.copy_from_slice(s);
        self.len = end;
        Some(())
    }

    fn get(&self) -> &[u8] {
        self.bytes.get(..self.len).unwrap_or(&[])
    }
}

impl<const N: usize> Write for Buf<N> {
    fn write_str(&mut self, s: &str) -> core::fmt::Result {
        self.push(s.as_bytes()).ok_or(core::fmt::Error)
    }
}

/// The socket all messages of the process go through, plus one, or 0. It
/// is shared by all threads and with forked children, and never closed.
static FD_PLUS_ONE: AtomicI32 = AtomicI32::new(0);

/// `journal_fd()`: the socket, opened by whoever needs it first.
// port: src/libsystemd/sd-journal/journal-send.c journal_fd tested=journal_send_differential
fn journal_fd() -> Result<Fd, i32> {
    loop {
        if let Some(fd) = Fd::new(FD_PLUS_ONE.load(Ordering::SeqCst).wrapping_sub(1)) {
            return Ok(fd);
        }
        let fd = sys::socket_cloexec(AF_UNIX, SOCK_DGRAM)?;
        let _ = fd_inc_sndbuf(&Fd::from(&fd), SNDBUF_SIZE);
        let new = fd.as_raw_fd().wrapping_add(1);
        if FD_PLUS_ONE.compare_exchange(0, new, Ordering::SeqCst, Ordering::SeqCst).is_ok() {
            // It belongs to the process from now on.
            let _ = fd.into_raw_fd();
        }
        // Another thread was faster: `fd` is closed here, and theirs used.
    }
}

shim! {
    /// Internal to systemd: `systemd-coredump` must not block on a journald
    /// that has crashed. It changes the socket `sd_journal_sendv()` uses.
    // port: src/libsystemd/sd-journal/journal-send.c journal_fd_nonblock
    fn journal_fd_nonblock<'a>(nonblock: bool) -> c_int {
        match journal_fd().and_then(|fd| sys::fd_nonblock(&fd, nonblock)) {
            Ok(changed) => changed,
            Err(e) => -e,
        }
    }
}

shim! {
    /// Internal to systemd: nothing, as in a build of upstream's without
    /// valgrind's header. With it, a program that runs under valgrind closes
    /// the socket, so that it is not reported as left open.
    // port: src/libsystemd/sd-journal/journal-send.c close_journal_fd
    fn close_journal_fd<'a>() -> () {}
}

/// A message that takes more than [`IOV_MAX`] pieces. Upstream passes them
/// on: `sendmsg()` says `EMSGSIZE`, the memfd is made, and `writev()` says
/// `EINVAL`.
fn too_many_pieces() -> i32 {
    match journal_fd().and_then(|_| sys::memfd_sealable(c"journal-data")) {
        Ok(_) => EINVAL,
        Err(e) => e,
    }
}

/// `sd_journal_sendv()` once the pieces are there.
fn send_pieces<const P: usize>(message: &Iovs<'_, P>) -> Result<(), i32> {
    let fd = journal_fd()?;
    match sys::send_iovs(&fd, JOURNAL_SOCKET, message) {
        Ok(()) => return Ok(()),
        // Fail silently if the journal is not there.
        Err(ENOENT) => return Ok(()),
        Err(EMSGSIZE | ENOBUFS | EAGAIN) => {},
        Err(e) => return Err(e),
    }
    // It does not fit: a sealed memfd has the message, and its descriptor
    // is sent.
    let memfd = sys::memfd_sealable(c"journal-data")?;
    if sys::write_iovs(&memfd, message)? != message.total() {
        return Err(EIO);
    }
    sys::memfd_set_sealed(&memfd)?;
    match sys::send_one_fd(&fd, JOURNAL_SOCKET, &memfd) {
        Err(ENOENT) => Ok(()),
        r => r,
    }
}

/// What to send: the caller's fields, then ours.
struct Fields<'a> {
    iov: Option<IoVecs<'a>>,
    more: &'a [&'a [u8]],
}

impl<'a> Fields<'a> {
    fn len(&self) -> usize {
        self.iov.as_ref().map_or(0, IoVecs::len).saturating_add(self.more.len())
    }

    /// Field `i`, or nothing for one that is not there, which is refused
    /// like any other field without a name.
    fn get(&self, i: usize) -> &'a [u8] {
        let n = self.iov.as_ref().map_or(0, IoVecs::len);
        match &self.iov {
            Some(iov) if i < n => iov.get(i),
            _ => self.more.get(i - n).copied().unwrap_or(&[]),
        }
    }
}

/// `sd_journal_sendv()` for at most `F` fields, which are at most `P`
/// pieces or too many. Not inlined: each size has its own stack frame.
#[inline(never)]
fn sendv_sized<const F: usize, const P: usize>(all: &Fields<'_>) -> Result<(), i32> {
    let mut fields: [&[u8]; F] = [&[]; F];
    let mut shapes = [Shape { eq: 0, framed: false, size: [0; 8] }; F];
    let n = all.len();
    for (i, f) in fields.iter_mut().enumerate().take(n) {
        *f = all.get(i);
    }
    let fields = fields.get(..n).ok_or(EINVAL)?;
    let measured = measure(fields, &mut shapes)?;
    sys::with_program_name(|name| {
        let name = name.map(CStr::to_bytes).filter(|s| utf8_valid(s) && string_is_safe(s));
        let mut message = Iovs::<P>::new();
        if build(fields, &shapes, &measured, name, &mut message) {
            send_pieces(&message)
        } else {
            Err(too_many_pieces())
        }
    })
}

/// `sd_journal_sendv()`: 0, or a negative errno value.
fn sendv(all: &Fields<'_>) -> c_int {
    let _errno = ErrnoGuard::new();
    let r = match all.len() {
        0 => Err(EINVAL),
        1..=5 => sendv_sized::<5, 28>(all),
        6..=8 => sendv_sized::<8, 43>(all),
        9..=16 => sendv_sized::<16, 83>(all),
        17..=32 => sendv_sized::<32, 163>(all),
        33..=64 => sendv_sized::<64, 323>(all),
        65..=128 => sendv_sized::<128, 643>(all),
        129..=256 => sendv_sized::<256, IOV_MAX>(all),
        257..=512 => sendv_sized::<512, IOV_MAX>(all),
        // Two pieces each at the least. (Upstream ends the process where the
        // list of pieces would be over ALLOCA_MAX, from 52429 fields on.)
        n => {
            if (0..n).all(|i| check_field(all.get(i)).is_some()) {
                Err(too_many_pieces())
            } else {
                Err(EINVAL)
            }
        },
    };
    match r {
        Ok(()) => 0,
        Err(e) => -e,
    }
}

/// The bytes of a string of the caller, nothing for NULL: like that one,
/// it is refused as a field.
fn bytes(s: Option<&CStr>) -> &[u8] {
    s.map_or(&[], CStr::to_bytes)
}

/// Calls `f` with `parts` joined, on the stack: upstream's `alloca()`. Each
/// size has its own stack frame. Beyond the largest it is memory from the
/// heap, or `-ENOMEM`.
fn with_joined(parts: &[&[u8]], f: impl FnOnce(&[u8]) -> c_int) -> c_int {
    #[inline(never)]
    fn sized<const N: usize>(parts: &[&[u8]], f: impl FnOnce(&[u8]) -> c_int) -> c_int {
        let mut buf = Buf::<N>::new();
        match parts.iter().try_for_each(|p| buf.push(p)) {
            Some(()) => f(buf.get()),
            None => -EINVAL,
        }
    }
    let n = parts.iter().fold(0usize, |n, p| n.saturating_add(p.len()));
    match n {
        0..=128 => sized::<128>(parts, f),
        129..=512 => sized::<512>(parts, f),
        513..=2048 => sized::<2048>(parts, f),
        2049..=8192 => sized::<8192>(parts, f),
        8193..=32768 => sized::<32768>(parts, f),
        32769..=131_072 => sized::<131_072>(parts, f),
        131_073..=524_288 => sized::<524_288>(parts, f),
        _ => {
            // Allocating may set errno.
            let _errno = ErrnoGuard::new();
            let mut heap = Vec::new();
            if heap.try_reserve_exact(n).is_err() {
                return -ENOMEM;
            }
            for p in parts {
                heap.extend_from_slice(p);
            }
            f(&heap)
        },
    }
}

/// `ALLOCA_CODE_FUNC()`: calls `f` with `CODE_FUNC=` and the function name,
/// which is a bare `__func__` where `file` and `line` come with their field
/// names.
fn with_code_func(func: Option<&CStr>, f: impl FnOnce(&[u8]) -> c_int) -> c_int {
    with_joined(&[b"CODE_FUNC=", bytes(func)], f)
}

shim! {
    // variadic.c formats and then calls this one.
    // port: src/libsystemd/sd-journal/journal-send.c sd_journal_print tested=journal_send_differential
    // port: src/libsystemd/sd-journal/journal-send.c sd_journal_printv tested=journal_send_differential
    // port: src/libsystemd/sd-journal/journal-send.c sd_journal_send tested=journal_send_differential
    // port: src/libsystemd/sd-journal/journal-send.c sd_journal_print_with_location tested=journal_send_differential
    // port: src/libsystemd/sd-journal/journal-send.c sd_journal_printv_with_location tested=journal_send_differential
    // port: src/libsystemd/sd-journal/journal-send.c sd_journal_send_with_location tested=journal_send_differential
    // port: src/libsystemd/sd-journal/journal-send.c sd_journal_sendv tested=journal_send_differential
    fn sd_journal_sendv<'a>(iov: IoVecsPtr<'a>, n: IoVecCount) -> c_int {
        match iov.with(n) {
            Some(iov) => sendv(&Fields { iov: Some(iov), more: &[] }),
            None => -EINVAL,
        }
    }
}

shim! {
    // port: src/libsystemd/sd-journal/journal-send.c sd_journal_sendv_with_location tested=journal_send_differential
    fn sd_journal_sendv_with_location<'a>(
        file: OptStr<'a>,
        line: OptStr<'a>,
        func: OptStr<'a>,
        iov: IoVecsPtr<'a>,
        n: IoVecCount,
    ) -> c_int {
        match iov.with(n) {
            Some(iov) => with_code_func(func, |func| {
                sendv(&Fields { iov: Some(iov), more: &[bytes(file), bytes(line), func] })
            }),
            None => -EINVAL,
        }
    }
}

/// `fill_iovec_perror_and_send()`: after the fields of the location, if
/// there is one, the message for `errno` with the caller's before it, and
/// the number. Nothing is allocated: being out of memory is a typical thing
/// to report with this.
// port: src/libsystemd/sd-journal/journal-send.c fill_iovec_perror_and_send tested=journal_send_differential
fn perror(location: Option<[&[u8]; 3]>, message: Option<&CStr>) -> c_int {
    let errno = ErrnoGuard::new();
    let mut number = Buf::<{ "ERRNO=-2147483648".len() }>::new();
    if write!(number, "ERRNO={}", errno.saved()).is_err() {
        return -EINVAL;
    }
    let message = bytes(message);
    let separator: &[u8] = if message.is_empty() { b"" } else { b": " };
    sys::with_strerror(errno.saved(), |text| match text {
        Ok(text) => with_joined(&[b"MESSAGE=", message, separator, text], |message| {
            let ours: [&[u8]; 3] = [b"PRIORITY=3", message, number.get()];
            match location {
                Some([file, line, func]) => {
                    let [priority, message, number] = ours;
                    sendv(&Fields { iov: None, more: &[file, line, func, priority, message, number] })
                },
                None => sendv(&Fields { iov: None, more: &ours }),
            }
        }),
        Err(e) => -e,
    })
}

shim! {
    // port: src/libsystemd/sd-journal/journal-send.c sd_journal_perror tested=journal_send_differential
    fn sd_journal_perror<'a>(message: OptStr<'a>) -> c_int {
        perror(None, message)
    }
}

shim! {
    // port: src/libsystemd/sd-journal/journal-send.c sd_journal_perror_with_location tested=journal_send_differential
    fn sd_journal_perror_with_location<'a>(
        file: OptStr<'a>,
        line: OptStr<'a>,
        func: OptStr<'a>,
        message: OptStr<'a>,
    ) -> c_int {
        with_code_func(func, |func| perror(Some([bytes(file), bytes(line), func]), message))
    }
}

/// `connect_unix_path()` for an absolute path. One that does not fit
/// `sun_path` is opened first and reached through `/proc/self/fd/`.
// port: src/basic/socket-util.c connect_unix_path partial
fn connect_unix_path(fd: &OwnedFd, path: &[u8]) -> Result<(), i32> {
    let connect = |path: &[u8]| {
        let mut address = Buf::<{ 2 + SUN_PATH }>::new();
        address.push(b"\x01\0").and_then(|()| address.push(path)).and_then(|()| address.push(b"\0")).ok_or(EINVAL)?;
        sys::connect_addr(fd, address.get())
    };
    if path.len() < SUN_PATH {
        return connect(path);
    }
    let inode = std::fs::OpenOptions::new()
        .read(true)
        .custom_flags(O_PATH)
        .open(OsStr::from_bytes(path))
        .map_err(|e| e.raw_os_error().unwrap_or(EIO))?;
    let mut link = Buf::<32>::new();
    write!(link, "/proc/self/fd/{}", inode.as_raw_fd()).map_err(|_| EINVAL)?;
    connect(link.get())
}

/// `loop_write()` of two strings, one after the other.
fn write_both(fd: &OwnedFd, mut a: &[u8], mut b: &[u8]) -> Result<(), i32> {
    while !a.is_empty() || !b.is_empty() {
        let mut both = Iovs::<2>::new();
        both.push(a);
        both.push(b);
        match sys::write_iovs(fd, &both) {
            Ok(0) => return Err(EIO),
            Ok(n) => {
                b = b.get(n.saturating_sub(a.len())..).unwrap_or(&[]);
                a = a.get(n..).unwrap_or(&[]);
            },
            Err(EINTR) => {},
            Err(e) => return Err(e),
        }
    }
    Ok(())
}

/// `sd_journal_stream_fd_with_namespace()`.
fn stream_fd(name_space: Option<&CStr>, identifier: Option<&CStr>, priority: c_int, level_prefix: bool) -> Result<OwnedFd, i32> {
    let priority = match u8::try_from(priority) {
        Ok(p) if p <= 7 => b'0' + p,
        _ => return Err(EINVAL),
    };
    // With $LOG_NAMESPACE set, the directory of that namespace is already
    // mounted in place of the standard one.
    let name_space = match name_space {
        Some(n) => match sys::secure_env_is(c"LOG_NAMESPACE", n) {
            Some(false) => return Err(EREMOTE),
            Some(true) => None,
            None => Some(n.to_bytes()),
        },
        None => None,
    };
    // journal_stream_path() of journal-send.h.
    let mut path = Buf::<256>::new();
    match name_space {
        Some(n) if !log_namespace_name_valid(n) => None,
        Some(n) => path.push(b"/run/systemd/journal.").and_then(|()| path.push(n)).and_then(|()| path.push(b"/stdout")),
        None => path.push(b"/run/systemd/journal/stdout"),
    }
    .ok_or(EINVAL)?;

    let fd = sys::socket_cloexec(AF_UNIX, SOCK_STREAM)?;
    connect_unix_path(&fd, path.get())?;
    sys::shutdown_read(&fd)?;
    let _ = fd_inc_sndbuf(&Fd::from(&fd), SNDBUF_SIZE);

    // The identifier, no unit, the priority, whether lines have a level
    // prefix, and no forwarding to syslog, the kernel log or the console.
    let header = [b'\n', b'\n', priority, b'\n', b'0' + u8::from(level_prefix), b'\n', b'0', b'\n', b'0', b'\n', b'0', b'\n'];
    write_both(&fd, bytes(identifier), &header)?;
    Ok(fd)
}

fn ret_fd(r: Result<OwnedFd, i32>) -> c_int {
    match r {
        Ok(fd) => fd.into_raw_fd(),
        Err(e) => -e,
    }
}

shim! {
    // port: src/libsystemd/sd-journal/journal-send.c sd_journal_stream_fd_with_namespace tested=journal_send_differential
    fn sd_journal_stream_fd_with_namespace<'a>(
        name_space: OptStr<'a>,
        identifier: OptStr<'a>,
        priority: c_int,
        level_prefix: c_int,
    ) -> c_int {
        ret_fd(stream_fd(name_space, identifier, priority, level_prefix != 0))
    }
}

shim! {
    // port: src/libsystemd/sd-journal/journal-send.c sd_journal_stream_fd tested=journal_send_differential
    fn sd_journal_stream_fd<'a>(identifier: OptStr<'a>, priority: c_int, level_prefix: c_int) -> c_int {
        ret_fd(stream_fd(None, identifier, priority, level_prefix != 0))
    }
}

#[cfg(test)]
mod tests {
    #![allow(clippy::unwrap_used)]
    use super::*;

    #[test]
    fn the_address_is_the_one_of_the_path() {
        let a = crate::daemon::unix_address(b"/run/systemd/journal/socket").unwrap();
        assert_eq!(a.bytes, JOURNAL_SOCKET);
    }

    #[test]
    fn a_full_buffer_takes_nothing_more() {
        let mut b = Buf::<3>::new();
        assert_eq!(b.push(b"ab"), Some(()));
        assert_eq!(b.push(b"cd"), None);
        assert_eq!(b.push(b"c"), Some(()));
        assert_eq!(b.get(), b"abc");
        assert!(write!(Buf::<2>::new(), "{}", 123).is_err());
    }

    #[test]
    fn joined_strings_of_every_length() {
        let sizes = [128, 512, 2048, 8192, 32768, 131_072, 524_288];
        for n in [10, 11].into_iter().chain(sizes.into_iter().flat_map(|n| [n - 1, n, n + 1])).map(|n| n - 10) {
            let name = std::ffi::CString::new(vec![b'f'; n]).unwrap();
            let mut seen = 0;
            let r = with_code_func(Some(&name), |f| {
                assert!(f.starts_with(b"CODE_FUNC="));
                seen = f.len();
                7
            });
            assert_eq!((r, seen), (7, n + 10));
        }
    }
}
