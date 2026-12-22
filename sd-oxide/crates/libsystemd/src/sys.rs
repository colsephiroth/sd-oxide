// SPDX-License-Identifier: LGPL-2.1-or-later
//! The edge to the kernel and to libc: every system call the library
//! makes that Rust's `std` does not offer in safe form.
//!
//! This is one of the two modules of the crate that allow `unsafe` (the
//! other is [`crate::cabi`], the edge to the C caller). Each function here
//! wraps one libc call in a safe signature: buffers are slices or arrays,
//! so a length can never disagree with its pointer; a descriptor the
//! library opened is an [`OwnedFd`], closed when dropped; a descriptor
//! number that came from the C caller is an [`Fd`], which is only a
//! non-negative number: the kernel checks it on every call, and no call
//! here is a memory-safety hazard on a number that is closed or of the
//! wrong kind. Results are `Result<T, errno>`, the positive errno value.
//!
//! No dependency supplies these calls. `rustix` would cover most of them
//! safely, but not all (`mq_getattr()`, `secure_getenv()`, the keyring,
//! raw `getsockname()` bytes, which `sd_is_socket_unix()` compares with
//! their exact length), and it would put three crates into a library that
//! every service links, and into the path of `tools/verus.sh`, which
//! checks this crate without cargo. The price is the declarations below:
//! that each prototype is libc's is trusted, as are the layouts of
//! `struct msghdr`, `struct iovec`, `struct pollfd`, `struct timespec` and
//! `struct file_handle` (the same on every 64-bit Linux), and the constant
//! values, which are those of x86-64 and aarch64; the crate does not
//! compile elsewhere. `struct stat`, `struct statfs` and `struct mq_attr`
//! differ more between architectures and are not declared at all:
//! `statx()` is used for `fstat()`/`stat()` and fields are read at their
//! documented offsets from plain byte buffers.
//!
//! Functions without pointer arguments are declared `safe fn` in the
//! `unsafe extern` block: calling them cannot violate memory safety
//! whatever the numbers passed. `close()` is not: closing a descriptor
//! that something else owns pulls it away from that owner, so [`fd_close`]
//! takes an [`OwnedFd`].
//!
//! [`fd_cloexec`] is the one primitive verified code calls; it sits in
//! `verus!` with an `external_body` contract and a `trusted` row in
//! `docs/properties/sys.md`, which lists the other functions too. So do
//! [`env`] and [`env_unset`], the C library's `getenv()` and
//! `unsetenv()`: the library never uses `std::env`, whose lock a forked
//! child of a process with threads may wait on forever (docs/libsystemd.md,
//! "After `fork()`").
#![allow(unsafe_code)]
#![deny(unsafe_op_in_unsafe_fn)]

use core::ffi::{c_char, c_int, c_long, c_uint, c_ulong, c_void, CStr};
use std::os::fd::{AsRawFd, FromRawFd, IntoRawFd, OwnedFd};
use vstd::prelude::*;

const _: () = assert!(
    cfg!(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64"))),
    "the libc declarations in sys.rs are those of Linux on x86-64 and aarch64"
);

unsafe extern "C" {
    safe fn getuid() -> c_uint;
    safe fn geteuid() -> c_uint;
    safe fn getgid() -> c_uint;
    safe fn getegid() -> c_uint;
    safe fn socket(domain: c_int, ty: c_int, protocol: c_int) -> c_int;
    safe fn shutdown(fd: c_int, how: c_int) -> c_int;
    fn fcntl(fd: c_int, cmd: c_int, ...) -> c_int;
    fn ioctl(fd: c_int, request: c_ulong, ...) -> c_int;
    safe fn inotify_init1(flags: c_int) -> c_int;
    fn inotify_add_watch(fd: c_int, path: *const c_char, mask: u32) -> c_int;
    fn read(fd: c_int, buf: *mut c_void, count: usize) -> isize;
    fn close(fd: c_int) -> c_int;
    fn pipe2(fds: *mut [c_int; 2], flags: c_int) -> c_int;
    fn syscall(number: c_long, ...) -> c_long;
    fn statx(dirfd: c_int, path: *const c_char, flags: c_int, mask: c_uint, buf: *mut [u64; 32]) -> c_int;
    fn fstatfs(fd: c_int, buf: *mut [u64; 16]) -> c_int;
    fn getsockopt(fd: c_int, level: c_int, name: c_int, value: *mut c_void, len: *mut u32) -> c_int;
    fn setsockopt(fd: c_int, level: c_int, name: c_int, value: *const c_void, len: u32) -> c_int;
    fn getsockname(fd: c_int, addr: *mut c_void, len: *mut u32) -> c_int;
    fn mq_getattr(fd: c_int, attr: *mut [c_long; 8]) -> c_int;
    fn bind(fd: c_int, addr: *const c_void, len: u32) -> c_int;
    fn connect(fd: c_int, addr: *const c_void, len: u32) -> c_int;
    fn sendmsg(fd: c_int, msg: *const MsgHdr, flags: c_int) -> isize;
    fn recv(fd: c_int, buf: *mut c_void, len: usize, flags: c_int) -> isize;
    fn ppoll(fds: *mut PollFd, n: u64, timeout: *const TimeSpec, sigmask: *const c_void) -> c_int;
    fn name_to_handle_at(dirfd: c_int, path: *const c_char, handle: *mut FileHandle, mount_id: *mut c_int, flags: c_int) -> c_int;
    fn getrandom(buf: *mut c_void, len: usize, flags: c_uint) -> isize;
    fn memfd_create(name: *const c_char, flags: c_uint) -> c_int;
    fn write(fd: c_int, buf: *const c_void, len: usize) -> isize;
    fn strerror_r(errnum: c_int, buf: *mut c_char, buflen: usize) -> *mut c_char;
    fn secure_getenv(name: *const c_char) -> *const c_char;
    fn getenv(name: *const c_char) -> *const c_char;
    fn unsetenv(name: *const c_char) -> c_int;
    #[link_name = "program_invocation_short_name"]
    static program_invocation_short_name_ptr: *const c_char;
    safe fn getpid() -> c_int;
    safe fn fork() -> c_int;
    safe fn _exit(status: c_int) -> !;
    safe fn kill(pid: c_int, sig: c_int) -> c_int;
    safe fn usleep(usec: c_uint) -> c_int;
    fn waitpid(pid: c_int, status: *mut c_int, options: c_int) -> c_int;
}

#[repr(C)]
struct MsgHdr {
    name: *const c_void,
    namelen: u32,
    iov: *const IoVec,
    iovlen: usize,
    control: *const c_void,
    controllen: usize,
    flags: c_int,
}

#[repr(C)]
struct IoVec {
    base: *const c_void,
    len: usize,
}

#[repr(C)]
struct PollFd {
    fd: c_int,
    events: i16,
    revents: i16,
}

#[repr(C)]
struct TimeSpec {
    sec: i64,
    nsec: i64,
}

#[repr(C)]
struct FileHandle {
    handle_bytes: c_uint,
    handle_type: c_int,
    f_handle: [u8; 128],
}

pub const EPERM: i32 = 1;
pub const ENOENT: i32 = 2;
pub const EAGAIN: i32 = 11;
pub const EMSGSIZE: i32 = 90;
pub const EREMOTE: i32 = 66;
pub const EINTR: i32 = 4;
pub const EIO: i32 = 5;
pub const ENXIO: i32 = 6;
pub const E2BIG: i32 = 7;
pub const EBADF: i32 = 9;
pub const ENOMEM: i32 = 12;
pub const EACCES: i32 = 13;
pub const ENODEV: i32 = 19;
pub const ENOTDIR: i32 = 20;
pub const EINVAL: i32 = 22;
pub const ENOTTY: i32 = 25;
pub const ERANGE: i32 = 34;
pub const ENAMETOOLONG: i32 = 36;
pub const ENOSYS: i32 = 38;
pub const EPROTO: i32 = 71;
pub const EBADMSG: i32 = 74;
pub const EOVERFLOW: i32 = 75;
pub const ENOPROTOOPT: i32 = 92;
pub const EPROTONOSUPPORT: i32 = 93;
pub const ESOCKTNOSUPPORT: i32 = 94;
pub const EOPNOTSUPP: i32 = 95;
pub const EPFNOSUPPORT: i32 = 96;
pub const EAFNOSUPPORT: i32 = 97;
pub const EADDRINUSE: i32 = 98;
pub const ENOBUFS: i32 = 105;
pub const ETIMEDOUT: i32 = 110;
pub const EUCLEAN: i32 = 117;
pub const ENOMEDIUM: i32 = 123;
pub const ENOKEY: i32 = 126;

pub const AF_UNIX: u16 = 1;
pub const AF_INET: u16 = 2;
pub const AF_INET6: u16 = 10;
pub const AF_VSOCK: u16 = 40;
pub const SOCK_STREAM: c_int = 1;
pub const SOCK_DGRAM: c_int = 2;
pub const SOCK_SEQPACKET: c_int = 5;
pub const SOCK_CLOEXEC: c_int = 0o2000000;
pub const SOL_SOCKET: c_int = 1;
pub const SO_TYPE: c_int = 3;
pub const SO_SNDBUF: c_int = 7;
pub const SO_ACCEPTCONN: c_int = 30;
pub const SO_SNDBUFFORCE: c_int = 32;
pub const MSG_NOSIGNAL: c_int = 0x4000;
pub const S_IFMT: u32 = 0o170000;
pub const S_IFIFO: u32 = 0o010000;
pub const S_IFCHR: u32 = 0o020000;
pub const S_IFREG: u32 = 0o100000;
pub const S_IFSOCK: u32 = 0o140000;
pub const POLLNVAL: i16 = 0x20;
pub const PID_FS_MAGIC: u64 = 0x5049_4446;
pub const PROC_SUPER_MAGIC: u64 = 0x9fa0;

const O_CLOEXEC: c_int = 0o2000000;
const F_GETFD: c_int = 1;
const F_SETFD: c_int = 2;
const F_ADD_SEALS: c_int = 1033;
const F_SEAL_SEAL: c_uint = 0x0001;
const F_SEAL_SHRINK: c_uint = 0x0002;
const F_SEAL_GROW: c_uint = 0x0004;
const F_SEAL_WRITE: c_uint = 0x0008;
const MFD_CLOEXEC: c_uint = 0x0001;
const MFD_ALLOW_SEALING: c_uint = 0x0002;
const MFD_NOEXEC_SEAL: c_uint = 0x0008;
const FD_CLOEXEC: c_int = 1;
const AT_FDCWD: c_int = -100;
const AT_EMPTY_PATH: c_int = 0x1000;
const STATX_BASIC_STATS: c_uint = 0x7ff;
const SHUT_RD: c_int = 0;
const SHUT_WR: c_int = 1;
const GRND_INSECURE: c_uint = 4;
const SYS_PIDFD_OPEN: c_long = 434;
#[cfg(target_arch = "x86_64")]
const SYS_REQUEST_KEY: c_long = 249;
#[cfg(target_arch = "x86_64")]
const SYS_KEYCTL: c_long = 250;
#[cfg(target_arch = "aarch64")]
const SYS_REQUEST_KEY: c_long = 218;
#[cfg(target_arch = "aarch64")]
const SYS_KEYCTL: c_long = 219;
const KEYCTL_DESCRIBE: c_long = 6;
const KEYCTL_READ: c_long = 11;

/// `errno`, after a call that failed.
fn errno() -> i32 {
    match std::io::Error::last_os_error().raw_os_error() {
        Some(e) if e > 0 => e,
        _ => EIO,
    }
}

/// `RET_NERRNO()` turned positive: `Ok` for a result that is not negative.
fn check(r: c_int) -> Result<c_int, i32> {
    if r < 0 {
        Err(errno())
    } else {
        Ok(r)
    }
}

verus! {

/// A positive errno value.
pub open spec fn is_errno(e: i32) -> bool {
    0 < e < 4096
}

/// A file descriptor number that is not negative. Whether it is open, and
/// on what, only the kernel knows: every call checks.
pub struct Fd {
    n: i32,
}

impl Fd {
    pub closed spec fn view(&self) -> int {
        self.n as int
    }

    pub fn new(n: i32) -> (r: Option<Fd>)
        ensures
            match r {
                Some(fd) => n >= 0 && fd@ == n,
                None => n < 0,
            },
    {
        if n >= 0 {
            Some(Fd { n })
        } else {
            None
        }
    }

    pub fn raw(&self) -> (r: i32)
        ensures
            r == self@,
            r >= 0,
    {
        proof {
            use_type_invariant(self);
        }
        self.n
    }

    #[verifier::type_invariant]
    spec fn inv(&self) -> bool {
        self.n >= 0
    }
}

/// `fd_cloexec(fd, true)`: sets `FD_CLOEXEC` unless it is set.
// port: src/basic/fd-util.c fd_cloexec partial
#[verifier::external_body]
pub fn fd_cloexec(fd: &Fd) -> (r: Result<(), i32>)
    ensures
        r matches Err(e) ==> is_errno(e),
{
    // SAFETY: fcntl() with F_GETFD takes no third argument and with
    // F_SETFD an int; neither touches memory.
    let flags = check(unsafe { fcntl(fd.n, F_GETFD, 0 as c_int) }).map_err(clamp)?;
    if flags & FD_CLOEXEC != 0 {
        return Ok(());
    }
    // SAFETY: as above.
    check(unsafe { fcntl(fd.n, F_SETFD, flags | FD_CLOEXEC) }).map_err(clamp)?;
    Ok(())
}

/// A C string is opaque to Verus: only passed on.
#[verifier::external_type_specification]
#[verifier::external_body]
#[allow(dead_code)]
pub struct ExCStr(CStr);

/// `getenv(name)`, copied: `None` when unset.
///
/// This is the C library's `getenv()` and not `std::env::var_os()`,
/// which takes a lock of Rust's standard library first: in the child of
/// a `fork()` of a process with several threads, that lock may be held
/// by a thread that does not exist in the child, and the call would
/// never return. `getenv()` takes no lock (glibc), as in upstream's C.
#[verifier::external_body]
pub fn env(name: &CStr) -> (r: Option<Vec<u8>>)
    ensures
        r matches Some(v) ==> forall|i: int| 0 <= i < v@.len() ==> v@[i] != 0,
{
    // SAFETY: `name` is a NUL-terminated string.
    let p = unsafe { getenv(name.as_ptr()) };
    if p.is_null() {
        return None;
    }
    // SAFETY: as in secure_env(): the result points to the
    // NUL-terminated value in the environment and is copied at once.
    Some(unsafe { CStr::from_ptr(p) }.to_bytes().to_vec())
}

} // verus!

/// An errno value inside the range upstream's `-ERRNO_MAX..-1` covers.
fn clamp(e: i32) -> i32 {
    if 0 < e && e < 4096 {
        e
    } else {
        EIO
    }
}

impl From<&OwnedFd> for Fd {
    fn from(fd: &OwnedFd) -> Fd {
        // An OwnedFd is never negative.
        Fd::new(fd.as_raw_fd()).unwrap_or_else(|| std::process::abort())
    }
}

/// `fd_validate()`: `fcntl(fd, F_GETFD)` succeeds.
// port: src/basic/fd-util.c fd_validate
pub fn fd_validate(fd: &Fd) -> Result<(), i32> {
    // SAFETY: F_GETFD takes no argument and touches no memory.
    check(unsafe { fcntl(fd.raw(), F_GETFD, 0 as c_int) }).map(|_| ())
}

/// What `fstat()` and `stat()` are asked for here.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Stat {
    pub mode: u32,
    pub ino: u64,
    pub dev: (u32, u32),
    pub rdev: (u32, u32),
}

fn statx_call(fd: c_int, path: &CStr, flags: c_int) -> Result<Stat, i32> {
    // struct statx is 256 bytes on every architecture, by the kernel's ABI.
    let mut buf = [0u64; 32];
    // SAFETY: `path` is a NUL-terminated string that outlives the call and
    // `buf` is writable storage of the 256 bytes statx() fills, aligned for
    // its 64-bit fields.
    check(unsafe { statx(fd, path.as_ptr(), flags, STATX_BASIC_STATS, &mut buf) })?;
    // Offsets of struct statx: stx_mode at 28 (16 bits), stx_ino at 32,
    // stx_rdev_major/minor at 128/132, stx_dev_major/minor at 136/140.
    let word = |i: usize| buf.get(i).copied().unwrap_or(0).to_ne_bytes();
    let u32_at = |i: usize, hi: bool| {
        let w = word(i);
        let h = if hi { [w[4], w[5], w[6], w[7]] } else { [w[0], w[1], w[2], w[3]] };
        u32::from_ne_bytes(h)
    };
    let w3 = word(3);
    Ok(Stat {
        mode: u32::from(u16::from_ne_bytes([w3[4], w3[5]])),
        ino: u64::from_ne_bytes(word(4)),
        rdev: (u32_at(16, false), u32_at(16, true)),
        dev: (u32_at(17, false), u32_at(17, true)),
    })
}

/// `fstat(fd)`.
pub fn fstat(fd: &Fd) -> Result<Stat, i32> {
    statx_call(fd.raw(), c"", AT_EMPTY_PATH)
}

/// `stat(path)`, following symlinks.
pub fn stat(path: &CStr) -> Result<Stat, i32> {
    statx_call(AT_FDCWD, path, 0)
}

/// `f_type` of `fstatfs(fd)`.
pub fn fstatfs_type(fd: &Fd) -> Result<u64, i32> {
    // struct statfs is 120 bytes on x86-64 and aarch64, f_type its first
    // long.
    let mut buf = [0u64; 16];
    // SAFETY: `buf` is writable, aligned storage larger than struct statfs.
    check(unsafe { fstatfs(fd.raw(), &mut buf) })?;
    Ok(buf[0])
}

/// `getsockopt_int()`: an `int` socket option, `EIO` if the kernel
/// returns another size.
// port: src/basic/socket-util.c getsockopt_int
pub fn getsockopt_int(fd: &Fd, level: c_int, name: c_int) -> Result<c_int, i32> {
    let mut v: c_int = 0;
    let mut len: u32 = 4;
    // SAFETY: `v` is writable storage of the 4 bytes `len` announces, and
    // `len` is writable.
    check(unsafe { getsockopt(fd.raw(), level, name, (&raw mut v).cast::<c_void>(), &mut len) })?;
    if len != 4 {
        return Err(EIO);
    }
    Ok(v)
}

/// `setsockopt_int()`.
pub fn setsockopt_int(fd: &Fd, level: c_int, name: c_int, v: c_int) -> Result<(), i32> {
    // SAFETY: `v` is readable storage of the 4 bytes announced.
    check(unsafe { setsockopt(fd.raw(), level, name, (&raw const v).cast::<c_void>(), 4) }).map(|_| ())
}

/// A socket address as the kernel wrote it: `union sockaddr_union`, which
/// is 128 bytes, and the length the kernel reported, which may be larger
/// than what fit.
pub struct SockName {
    pub bytes: [u8; 128],
    pub len: u32,
}

/// The storage a socket address is passed in. Aligned like the C union.
#[repr(C, align(8))]
struct AddrBuf([u8; 128]);

/// `getsockname(fd)` into a zeroed `union sockaddr_union`.
pub fn sockname(fd: &Fd) -> Result<SockName, i32> {
    let mut buf = AddrBuf([0u8; 128]);
    let mut len: u32 = 128;
    // SAFETY: `buf` is writable storage of the 128 bytes `len` announces;
    // the kernel writes no more than that.
    check(unsafe { getsockname(fd.raw(), (&raw mut buf).cast::<c_void>(), &mut len) })?;
    Ok(SockName { bytes: buf.0, len })
}

/// Whether `mq_getattr(fd)` succeeds.
pub fn mq_getattr_ok(fd: &Fd) -> Result<(), i32> {
    // struct mq_attr is eight longs.
    let mut attr: [c_long; 8] = [0; 8];
    // SAFETY: `attr` is writable storage of the size of struct mq_attr.
    check(unsafe { mq_getattr(fd.raw(), &mut attr) }).map(|_| ())
}

/// `socket(family, type | SOCK_CLOEXEC, 0)`.
pub fn socket_cloexec(family: u16, ty: c_int) -> Result<OwnedFd, i32> {
    let fd = check(socket(c_int::from(family), ty | SOCK_CLOEXEC, 0))?;
    // SAFETY: socket() just returned this descriptor, open, to this call
    // alone; nothing else owns it.
    Ok(unsafe { OwnedFd::from_raw_fd(fd) })
}

/// A copy of an address in aligned storage, and its length, at most 128.
fn addr_buf(addr: &[u8]) -> Result<(AddrBuf, u32), i32> {
    let mut buf = AddrBuf([0u8; 128]);
    let dst = buf.0.get_mut(..addr.len()).ok_or(EINVAL)?;
    dst.copy_from_slice(addr);
    Ok((buf, addr.len() as u32))
}

/// `bind(fd, addr)`.
pub fn bind_addr(fd: &OwnedFd, addr: &[u8]) -> Result<(), i32> {
    let (buf, len) = addr_buf(addr)?;
    // SAFETY: `buf` holds `len` readable bytes (`len <= 128`).
    check(unsafe { bind(fd.as_raw_fd(), (&raw const buf).cast::<c_void>(), len) }).map(|_| ())
}

/// `connect(fd, addr)`.
pub fn connect_addr(fd: &OwnedFd, addr: &[u8]) -> Result<(), i32> {
    let (buf, len) = addr_buf(addr)?;
    // SAFETY: `buf` holds `len` readable bytes (`len <= 128`).
    check(unsafe { connect(fd.as_raw_fd(), (&raw const buf).cast::<c_void>(), len) }).map(|_| ())
}

/// `sendmsg(fd, ..., MSG_NOSIGNAL)` of one buffer, to `name` if given,
/// with the control messages in `control`. Returns the bytes sent.
pub fn send_msg(fd: &OwnedFd, name: Option<&[u8]>, data: &[u8], control: &[u8]) -> Result<usize, i32> {
    let name_buf = match name {
        Some(n) => Some(addr_buf(n)?),
        None => None,
    };
    let iov = IoVec { base: data.as_ptr().cast::<c_void>(), len: data.len() };
    let msg = MsgHdr {
        name: name_buf.as_ref().map_or(core::ptr::null(), |(b, _)| (&raw const *b).cast::<c_void>()),
        namelen: name_buf.as_ref().map_or(0, |(_, l)| *l),
        iov: &raw const iov,
        iovlen: 1,
        control: if control.is_empty() { core::ptr::null() } else { control.as_ptr().cast::<c_void>() },
        controllen: control.len(),
        flags: 0,
    };
    // SAFETY: every pointer in `msg` is NULL with a length of zero or
    // points to live storage of the length next to it: `name_buf`, `iov`
    // (one entry, over `data`) and `control` are borrowed for the call.
    // The kernel only reads them.
    let n = unsafe { sendmsg(fd.as_raw_fd(), &raw const msg, MSG_NOSIGNAL) };
    if n < 0 {
        Err(errno())
    } else {
        Ok(n as usize)
    }
}

/// `pipe2(O_CLOEXEC)`: the read end and the write end.
pub fn pipe_cloexec() -> Result<(OwnedFd, OwnedFd), i32> {
    let mut fds: [c_int; 2] = [-1; 2];
    // SAFETY: `fds` is writable storage for the two descriptors pipe2()
    // returns.
    check(unsafe { pipe2(&raw mut fds, O_CLOEXEC) })?;
    let [r, w] = fds;
    // SAFETY: pipe2() succeeded, so both are descriptors it just opened
    // for this call alone; nothing else owns them.
    Ok(unsafe { (OwnedFd::from_raw_fd(r), OwnedFd::from_raw_fd(w)) })
}

/// `shutdown(fd, SHUT_WR)`.
pub fn shutdown_write(fd: &OwnedFd) -> Result<(), i32> {
    check(shutdown(fd.as_raw_fd(), SHUT_WR)).map(|_| ())
}

/// `shutdown(fd, SHUT_RD)`.
pub fn shutdown_read(fd: &OwnedFd) -> Result<(), i32> {
    check(shutdown(fd.as_raw_fd(), SHUT_RD)).map(|_| ())
}

/// `recv(fd, &c, 1, MSG_NOSIGNAL)`: how many bytes came, 0 or 1.
pub fn recv_one(fd: &OwnedFd) -> Result<usize, i32> {
    let mut c = [0u8; 1];
    // SAFETY: `c` is writable storage of the one byte asked for.
    let n = unsafe { recv(fd.as_raw_fd(), c.as_mut_ptr().cast::<c_void>(), 1, MSG_NOSIGNAL) };
    if n < 0 {
        Err(errno())
    } else {
        Ok(n as usize)
    }
}

/// `fd_wait_for_event(fd, events, timeout)`: `ppoll()` of one descriptor
/// for `timeout` microseconds, forever for `u64::MAX`. Returns the events
/// that came, 0 on a timeout; `EBADF` for `POLLNVAL`.
// port: src/basic/io-util.c fd_wait_for_event partial
// port: src/basic/io-util.c ppoll_usec_full partial
pub fn wait_for_event(fd: &OwnedFd, events: i16, timeout_usec: u64) -> Result<i16, i32> {
    wait_for_event_fd(&Fd::from(fd), events, timeout_usec)
}

/// The same for a descriptor that is the caller's.
pub fn wait_for_event_fd(fd: &Fd, events: i16, timeout_usec: u64) -> Result<i16, i32> {
    let mut p = PollFd { fd: fd.raw(), events, revents: 0 };
    let ts = TimeSpec { sec: (timeout_usec / 1_000_000) as i64, nsec: ((timeout_usec % 1_000_000) * 1000) as i64 };
    let tsp = if timeout_usec == u64::MAX { core::ptr::null() } else { &raw const ts };
    // SAFETY: `p` is writable storage for the one pollfd announced, `tsp`
    // is NULL or points to `ts`, which lives through the call, and a NULL
    // signal mask is allowed.
    let r = check(unsafe { ppoll(&raw mut p, 1, tsp, core::ptr::null()) })?;
    if r == 0 {
        return Ok(0);
    }
    if p.revents & POLLNVAL != 0 {
        return Err(EBADF);
    }
    Ok(p.revents)
}

/// `inotify_init1(IN_NONBLOCK|IN_CLOEXEC)`.
pub fn inotify_new() -> Result<OwnedFd, i32> {
    const IN_NONBLOCK: c_int = 0o4000;
    const IN_CLOEXEC: c_int = 0o2000000;
    let fd = check(inotify_init1(IN_NONBLOCK | IN_CLOEXEC))?;
    // SAFETY: the kernel just returned this descriptor, open, to this call
    // alone; nothing else owns it.
    Ok(unsafe { OwnedFd::from_raw_fd(fd) })
}

/// `inotify_add_watch()`.
pub fn inotify_watch(fd: &OwnedFd, path: &CStr, mask: u32) -> Result<(), i32> {
    // SAFETY: `path` is a NUL-terminated string.
    check(unsafe { inotify_add_watch(fd.as_raw_fd(), path.as_ptr(), mask) }).map(|_| ())
}

/// `read()` of up to `LINE_MAX` bytes that are thrown away: how many
/// there were.
pub fn read_discard(fd: &Fd) -> Result<usize, i32> {
    let mut buf = [0u8; 2048];
    // SAFETY: `buf` is writable storage of the length passed.
    let n = unsafe { read(fd.raw(), (&raw mut buf).cast::<c_void>(), buf.len()) };
    usize::try_from(n).map_err(|_| errno())
}

/// Gives a descriptor to the C caller, who closes it from now on: its
/// number.
pub fn fd_release(fd: OwnedFd) -> i32 {
    fd.into_raw_fd()
}

/// `close()`, whatever the result, as upstream's `(void) close()`. Not by
/// dropping the descriptor: std takes one that is not open for a bug and
/// may end the process, and here C may have passed such a number.
pub fn fd_close(fd: OwnedFd) {
    // SAFETY: `fd` was the only owner of the descriptor and no longer is:
    // into_raw_fd() took it apart without closing it.
    let _ = unsafe { close(fd.into_raw_fd()) };
}

pub fn uid() -> u32 {
    getuid()
}

pub fn euid() -> u32 {
    geteuid()
}

pub fn gid() -> u32 {
    getgid()
}

pub fn egid() -> u32 {
    getegid()
}

/// `pidfd_open(pid, 0)`.
pub fn pidfd_open(pid: u32) -> Result<OwnedFd, i32> {
    // SAFETY: pidfd_open(2) takes two integers and touches no memory.
    let r = unsafe { syscall(SYS_PIDFD_OPEN, pid as c_long, 0 as c_long) };
    if r < 0 {
        return Err(errno());
    }
    // SAFETY: the kernel just returned this descriptor, open, to this call
    // alone; nothing else owns it.
    Ok(unsafe { OwnedFd::from_raw_fd(r as c_int) })
}

/// `ioctl(PIDFD_GET_INFO)` with `PIDFD_INFO_PID`: the process a pidfd
/// refers to, as the caller's pid namespace numbers it. The errno value
/// is the kernel's: `ESRCH` for a process that was reaped, `ENOTTY` or
/// the like for a descriptor or a kernel (before 6.13) without it.
// port: src/basic/pidfd-util.c pidfd_get_pid_ioctl tested=login_differential
pub fn pidfd_info_pid(fd: &Fd) -> Result<i32, i32> {
    // struct pidfd_info as upstream's copy of linux/pidfd.h has it, 88
    // bytes: mask (u64), cgroupid (u64), pid (u32), ... The request number
    // carries that size, and the kernel fills no more than it.
    const PIDFD_GET_INFO: c_ulong = 0xc058_ff0b;
    const PIDFD_INFO_PID: u64 = 1;
    let mut info = [0u64; 11];
    info[0] = PIDFD_INFO_PID;
    // SAFETY: `info` is writable, aligned storage of the 88 bytes the
    // request number announces.
    check(unsafe { ioctl(fd.raw(), PIDFD_GET_INFO, &raw mut info) })?;
    // The pid is the first 32 bits of the third word in memory order.
    let b = info[2].to_ne_bytes();
    Ok(i32::from_ne_bytes([b[0], b[1], b[2], b[3]]))
}

/// `getpeerpidfd()`: a new pidfd of the process at the other end of a
/// socket (`SO_PEERPIDFD`).
// port: src/basic/socket-util.c getpeerpidfd_full partial
pub fn peer_pidfd(fd: &Fd) -> Result<OwnedFd, i32> {
    const SO_PEERPIDFD: c_int = 77;
    let n = getsockopt_int(fd, SOL_SOCKET, SO_PEERPIDFD)?;
    if n < 0 {
        // Not a descriptor; the kernel returns none such on success.
        return Err(EBADF);
    }
    // SAFETY: the kernel just returned this descriptor, open, to this call
    // alone; nothing else owns it.
    Ok(unsafe { OwnedFd::from_raw_fd(n) })
}

/// `getpeercred()`: the process id among the credentials of the other
/// end of a socket (`SO_PEERCRED`), which is 0 where there are none.
/// `EIO` if the kernel returns another size.
// port: src/basic/socket-util.c getpeercred partial
pub fn peer_cred_pid(fd: &Fd) -> Result<i32, i32> {
    const SO_PEERCRED: c_int = 17;
    // struct ucred: pid, uid, gid, 4 bytes each.
    let mut cred = [0u32; 3];
    let mut len: u32 = 12;
    // SAFETY: `cred` is writable storage of the 12 bytes `len` announces,
    // and `len` is writable.
    check(unsafe { getsockopt(fd.raw(), SOL_SOCKET, SO_PEERCRED, (&raw mut cred).cast::<c_void>(), &mut len) })?;
    if len != 12 {
        return Err(EIO);
    }
    Ok(cred[0] as i32)
}

/// `fd_to_handle_u64()`: the first 64 bits of the file handle of `fd`.
/// `EBADMSG` for a shorter handle.
// port: src/basic/mountpoint-util.c name_to_handle_at_u64 partial
pub fn fd_handle_u64(fd: &Fd) -> Result<u64, i32> {
    let mut h = FileHandle { handle_bytes: 128, handle_type: 0, f_handle: [0u8; 128] };
    let mut mount_id: c_int = 0;
    // SAFETY: `h` is writable and announces the 128 bytes of handle it has
    // room for; the path is an empty NUL-terminated string; `mount_id` is
    // writable.
    check(unsafe { name_to_handle_at(fd.raw(), c"".as_ptr(), &raw mut h, &raw mut mount_id, AT_EMPTY_PATH) })?;
    if h.handle_bytes < 8 {
        return Err(EBADMSG);
    }
    let b = h.f_handle;
    Ok(u64::from_ne_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]))
}

/// `request_key("user", description, NULL, 0)`: the key's serial.
pub fn request_user_key(description: &CStr) -> Result<i32, i32> {
    // SAFETY: both strings are NUL-terminated and outlive the call; a NULL
    // callout string and keyring 0 are allowed.
    let r = unsafe { syscall(SYS_REQUEST_KEY, c"user".as_ptr(), description.as_ptr(), core::ptr::null::<c_char>(), 0 as c_long) };
    if r < 0 {
        Err(errno())
    } else {
        Ok(r as i32)
    }
}

/// `keyring_describe()`: the description of a key, without its NUL.
// port: src/basic/keyring-util.c keyring_describe
pub fn keyring_describe(key: i32) -> Result<Vec<u8>, i32> {
    let mut size: usize = 64;
    loop {
        let mut buf = vec![0u8; size];
        // SAFETY: `buf` is writable storage of the `size` bytes announced.
        let c = unsafe { syscall(SYS_KEYCTL, KEYCTL_DESCRIBE, key as c_long, buf.as_mut_ptr(), buf.len(), 0 as c_long) };
        if c < 0 {
            return Err(errno());
        }
        let c = c as usize;
        if c <= size {
            // The kernel counts the final NUL.
            buf.truncate(c.saturating_sub(1));
            return Ok(buf);
        }
        size = c;
    }
}

/// `keyctl(KEYCTL_READ, key, buf, 16)`: the payload's size, and its first
/// 16 bytes.
pub fn keyring_read16(key: i32) -> Result<(usize, [u8; 16]), i32> {
    let mut buf = [0u8; 16];
    // SAFETY: `buf` is writable storage of the 16 bytes announced.
    let c = unsafe { syscall(SYS_KEYCTL, KEYCTL_READ, key as c_long, buf.as_mut_ptr(), 16usize, 0 as c_long) };
    if c < 0 {
        Err(errno())
    } else {
        Ok((c as usize, buf))
    }
}

/// `getrandom(buf, GRND_INSECURE)`: how many bytes were filled, or the
/// negative result.
pub fn getrandom_insecure(buf: &mut [u8]) -> isize {
    // SAFETY: `buf` is writable storage of the length passed.
    unsafe { getrandom(buf.as_mut_ptr().cast::<c_void>(), buf.len(), GRND_INSECURE) }
}

/// `memfd_create(name, MFD_CLOEXEC | MFD_ALLOW_SEALING | MFD_NOEXEC_SEAL)`,
/// `memfd_new_full()` with the compat retry for a kernel before 6.3 that
/// does not know `MFD_NOEXEC_SEAL`.
// port: src/basic/memfd-util.c memfd_create_wrapper partial
pub fn memfd_sealable(name: &CStr) -> Result<OwnedFd, i32> {
    let base = MFD_CLOEXEC | MFD_ALLOW_SEALING;
    // SAFETY: `name` is a NUL-terminated string; memfd_create() returns a
    // new descriptor or -1, and touches no memory of ours.
    let mut fd = unsafe { memfd_create(name.as_ptr(), base | MFD_NOEXEC_SEAL) };
    if fd < 0 && errno() == EINVAL {
        // SAFETY: as above.
        fd = unsafe { memfd_create(name.as_ptr(), base) };
    }
    if fd < 0 {
        return Err(errno());
    }
    // SAFETY: memfd_create() just returned this descriptor for this call
    // alone; nothing else owns it.
    Ok(unsafe { OwnedFd::from_raw_fd(fd) })
}

/// `memfd_set_sealed()`: `fcntl(fd, F_ADD_SEALS, F_SEAL_SEAL | SHRINK |
/// GROW | WRITE)`.
// port: src/basic/memfd-util.c memfd_set_sealed
pub fn memfd_set_sealed(fd: &OwnedFd) -> Result<(), i32> {
    let seals = F_SEAL_SEAL | F_SEAL_SHRINK | F_SEAL_GROW | F_SEAL_WRITE;
    // SAFETY: F_ADD_SEALS takes an int (the seal bits) and touches no
    // memory; `fd` is a live descriptor for the call.
    check(unsafe { fcntl(fd.as_raw_fd(), F_ADD_SEALS, seals as c_int) }).map(|_| ())
}

/// Writes all of `buf` to `fd`, retrying short writes and `EINTR`, as
/// `loop_write()` does for a blocking descriptor.
pub fn write_all(fd: &OwnedFd, buf: &[u8]) -> Result<(), i32> {
    let mut off: usize = 0;
    while off < buf.len() {
        // SAFETY: `buf[off..]` is readable storage of the length passed;
        // write() only reads it and returns how many bytes it took.
        let n = unsafe { write(fd.as_raw_fd(), buf.as_ptr().add(off).cast::<c_void>(), buf.len() - off) };
        if n < 0 {
            let e = errno();
            if e == EINTR {
                continue;
            }
            return Err(e);
        }
        if n == 0 {
            return Err(EIO);
        }
        off += n as usize;
    }
    Ok(())
}

/// The current value of the C library's `errno`, raw: unlike [`errno`] it
/// does not clamp, so `sd_journal_perror()` sees the value the caller set,
/// even 0 or a negative one, as upstream's `_saved_errno_` does.
pub fn last_errno() -> i32 {
    std::io::Error::last_os_error().raw_os_error().unwrap_or(0)
}

/// `strerror_r()` (the GNU variant): the message for `errnum`, copied.
pub fn strerror(errnum: i32) -> Vec<u8> {
    let mut buf = [0i8; 256];
    // SAFETY: `buf` is writable storage of 256 bytes; the GNU strerror_r()
    // returns a pointer to a NUL-terminated string, either `buf` or a
    // static one, which is read at once and not kept.
    let p = unsafe { strerror_r(errnum, buf.as_mut_ptr(), buf.len()) };
    if p.is_null() {
        return Vec::new();
    }
    // SAFETY: a non-NULL return is a NUL-terminated string.
    unsafe { CStr::from_ptr(p) }.to_bytes().to_vec()
}

/// `program_invocation_short_name`, glibc's basename of `argv[0]`: a copy,
/// or `None` when it is NULL or empty. Read for the implicit
/// `SYSLOG_IDENTIFIER` of `sd_journal_sendv()`.
pub fn program_invocation_short_name() -> Option<Vec<u8>> {
    // SAFETY: glibc sets this global to a NUL-terminated string (the
    // basename of argv[0]) before main() and does not change it; it is
    // copied at once.
    let p = unsafe { program_invocation_short_name_ptr };
    if p.is_null() {
        return None;
    }
    // SAFETY: a non-NULL value points to glibc's NUL-terminated string.
    let s = unsafe { CStr::from_ptr(p) }.to_bytes();
    if s.is_empty() {
        None
    } else {
        Some(s.to_vec())
    }
}

/// `secure_getenv(name)`, copied: `None` when unset or when the process
/// runs with elevated privileges.
pub fn secure_env(name: &CStr) -> Option<Vec<u8>> {
    // SAFETY: `name` is a NUL-terminated string.
    let p = unsafe { secure_getenv(name.as_ptr()) };
    if p.is_null() {
        return None;
    }
    // SAFETY: a result that is not NULL points to the NUL-terminated value
    // in the environment; it is copied before anything can change it on
    // this thread (as with getenv(), another thread calling setenv() at
    // the same moment is the caller's problem, as it is in C).
    Some(unsafe { CStr::from_ptr(p) }.to_bytes().to_vec())
}

/// `unsetenv(name)`, the C library's, for the reason [`env`] gives. It
/// takes the C library's own lock of the environment, exactly as
/// upstream's call does. It fails only for a name that is empty or has a
/// `=` in it, which upstream answers with `assert_se()`: the process
/// ends.
pub fn env_unset(name: &CStr) {
    // SAFETY: `name` is a NUL-terminated string; unsetenv() keeps no
    // pointer to it.
    if unsafe { unsetenv(name.as_ptr()) } != 0 {
        std::process::abort();
    }
}

/// `getpid()`.
pub fn pid() -> i32 {
    getpid()
}

/// How the child of [`fork_run`] ended.
#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum Forked {
    /// It returned this value (the low 8 bits of it).
    Exited(i32),
    /// It was ended by this signal.
    Signaled(i32),
    /// It had not ended after the time given and was killed.
    TimedOut,
}

/// For tests: `fork()`s, runs `child` in the child process, which then
/// ends with `_exit()` of what `child` returned, and waits for it for at
/// most `timeout_ms` milliseconds; a child that is still there then is
/// killed. The library itself never forks.
///
/// Safe for any `child`: it runs in a copy of the process, on a copy of
/// this thread's stack, and never returns into the caller's frames. What
/// it can meet is a lock that another thread held at the moment of the
/// `fork()`, and then it hangs: that is what the timeout is for, and what
/// `tests/fork_safety.rs` looks for.
#[doc(hidden)]
pub fn fork_run(child: fn() -> i32, timeout_ms: u32) -> Result<Forked, i32> {
    const WNOHANG: c_int = 1;
    const SIGKILL: c_int = 9;
    let pid = fork();
    if pid < 0 {
        return Err(errno());
    }
    if pid == 0 {
        _exit(child() & 0xff);
    }
    let mut waited: u32 = 0;
    let mut killed = false;
    loop {
        let mut status: c_int = 0;
        // SAFETY: `status` is writable storage for one int.
        let r = unsafe { waitpid(pid, &mut status, WNOHANG) };
        if r < 0 {
            let e = errno();
            if e == EINTR {
                continue;
            }
            return Err(e);
        }
        if r == pid {
            if killed {
                return Ok(Forked::TimedOut);
            }
            return Ok(if status & 0x7f == 0 { Forked::Exited((status >> 8) & 0xff) } else { Forked::Signaled(status & 0x7f) });
        }
        if waited >= timeout_ms && !killed {
            kill(pid, SIGKILL);
            killed = true;
        }
        usleep(1000);
        waited = waited.saturating_add(1);
    }
}
