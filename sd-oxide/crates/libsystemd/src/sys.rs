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
//! "After `fork()`"). [`locale_messages`], the C library's
//! `setlocale(LC_MESSAGES, NULL)`, copies its static result the same way.
#![allow(unsafe_code)]
#![deny(unsafe_op_in_unsafe_fn)]

use core::marker::PhantomData;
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
    fn writev(fd: c_int, iov: *const IoVec, n: c_int) -> isize;
    fn strerror_r(errnum: c_int, buf: *mut c_char, buflen: usize) -> *mut c_char;
    fn secure_getenv(name: *const c_char) -> *const c_char;
    fn getenv(name: *const c_char) -> *const c_char;
    fn setlocale(category: c_int, locale: *const c_char) -> *const c_char;
    fn unsetenv(name: *const c_char) -> c_int;
    safe fn __errno_location() -> *mut c_int;
    static mut program_invocation_short_name: *const c_char;
    safe fn getpid() -> c_int;
    safe fn fork() -> c_int;
    safe fn _exit(status: c_int) -> !;
    safe fn kill(pid: c_int, sig: c_int) -> c_int;
    safe fn usleep(usec: c_uint) -> c_int;
    fn waitpid(pid: c_int, status: *mut c_int, options: c_int) -> c_int;
    fn getpwuid_r(uid: c_uint, pwd: *mut Passwd, buf: *mut c_char, buflen: usize, result: *mut *mut Passwd) -> c_int;
}

/// `struct passwd` of glibc on Linux.
#[repr(C)]
struct Passwd {
    name: *mut c_char,
    passwd: *mut c_char,
    uid: c_uint,
    gid: c_uint,
    gecos: *mut c_char,
    dir: *mut c_char,
    shell: *mut c_char,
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
#[derive(Clone, Copy)]
struct IoVec {
    base: *const c_void,
    len: usize,
}

/// The one control message that passes one descriptor: `struct cmsghdr`,
/// the descriptor, and the padding to `CMSG_SPACE(sizeof(int))`.
#[repr(C)]
struct PassFd {
    len: usize,
    level: c_int,
    ty: c_int,
    fd: c_int,
    pad: c_int,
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
pub const ESRCH: i32 = 3;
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
const SCM_RIGHTS: c_int = 1;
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
const F_GETFL: c_int = 3;
const F_SETFL: c_int = 4;
const O_NONBLOCK: c_int = 0o4000;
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
const AT_NO_AUTOMOUNT: c_int = 0x800;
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

/// `setlocale(LC_MESSAGES, NULL)`, copied: the name of the locale the
/// program's messages use now, or `None` when the call returns NULL. A
/// NULL locale argument queries the current value without changing it.
///
/// Used by the message-catalog lookup to pick a translation, matching
/// `find_id()` in `src/libsystemd/sd-journal/catalog.c`. Like [`env`],
/// this copies the static string the C library returns and takes no lock
/// of Rust's standard library.
#[verifier::external_body]
pub fn locale_messages() -> (r: Option<Vec<u8>>)
    ensures
        r matches Some(v) ==> forall|i: int| 0 <= i < v@.len() ==> v@[i] != 0,
{
    // glibc's LC_MESSAGES; verified against <locale.h>.
    const LC_MESSAGES: c_int = 5;
    // SAFETY: a NULL locale makes setlocale() query, not set; the pointer
    // it returns is a NUL-terminated static string owned by the C library,
    // copied at once and never freed.
    let p = unsafe { setlocale(LC_MESSAGES, core::ptr::null()) };
    if p.is_null() {
        return None;
    }
    Some(unsafe { CStr::from_ptr(p) }.to_bytes().to_vec())
}

/// A list of at most `N` byte strings, laid out as the `struct iovec`
/// array the kernel joins into one message. It borrows the strings.
#[verifier::external_body]
pub struct Iovs<'a, const N: usize> {
    v: [IoVec; N],
    n: usize,
    life: PhantomData<&'a [u8]>,
}

impl<'a, const N: usize> Iovs<'a, N> {
    pub uninterp spec fn view(&self) -> Seq<Seq<u8>>;

    #[allow(clippy::new_without_default)]
    #[verifier::external_body]
    pub fn new() -> (r: Iovs<'a, N>)
        ensures
            r@.len() == 0,
    {
        Iovs { v: [IoVec { base: core::ptr::null(), len: 0 }; N], n: 0, life: PhantomData }
    }

    /// Appends `s`, or says no if the list is full.
    #[verifier::external_body]
    pub fn push(&mut self, s: &'a [u8]) -> (r: bool)
        ensures
            r == (old(self)@.len() < N),
            final(self)@ == if r {
                old(self)@.push(s@)
            } else {
                old(self)@
            },
    {
        match self.v.get_mut(self.n) {
            Some(slot) => {
                *slot = IoVec { base: s.as_ptr().cast::<c_void>(), len: s.len() };
                self.n += 1;
                true
            },
            None => false,
        }
    }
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

/// `fstatat(AT_FDCWD, path, AT_NO_AUTOMOUNT)`: as [`stat`], and an
/// automount point on the way is not mounted for it.
pub fn stat_no_automount(path: &CStr) -> Result<Stat, i32> {
    statx_call(AT_FDCWD, path, AT_NO_AUTOMOUNT)
}

/// `getpwuid_malloc()` as far as the home directory: `pw_dir` of the
/// entry the user database (NSS) has for `uid`, `None` where the entry
/// has no such field. `ESRCH` when there is no such user, `EINVAL` for a
/// `uid` that cannot be one.
// port: src/basic/user-util.c getpwuid_malloc partial
pub fn passwd_dir(uid: u32) -> Result<Option<Vec<u8>>, i32> {
    if !crate::login::uid_is_valid(uid) {
        return Err(EINVAL);
    }
    let mut size: usize = 4096;
    loop {
        let mut buf = vec![0u8; size];
        let null = core::ptr::null_mut::<c_char>();
        let mut pw = Passwd { name: null, passwd: null, uid: 0, gid: 0, gecos: null, dir: null, shell: null };
        let mut found = core::ptr::null_mut::<Passwd>();
        // SAFETY: `pw` and `found` are writable for the call, and `buf` is
        // writable storage of the length passed.
        let r = unsafe { getpwuid_r(uid, &mut pw, buf.as_mut_ptr().cast::<c_char>(), buf.len(), &mut found) };
        if r == 0 {
            if found.is_null() {
                return Err(ESRCH);
            }
            if pw.dir.is_null() {
                return Ok(None);
            }
            // SAFETY: getpwuid_r() succeeded and found the entry, so
            // `pw.dir` points to a NUL-terminated string inside `buf`,
            // which is alive and unchanged until the end of this block.
            return Ok(Some(unsafe { CStr::from_ptr(pw.dir) }.to_bytes().to_vec()));
        }
        // errno_is_user_doesnt_exist()
        if r == ENOENT || r == ESRCH || r == EBADF || r == EPERM {
            return Err(ESRCH);
        }
        if r != ERANGE {
            return Err(clamp(r));
        }
        if size > usize::MAX / 4 {
            return Err(ENOMEM);
        }
        size *= 2;
    }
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

impl<const N: usize> Iovs<'_, N> {
    /// The number of bytes of all strings.
    pub fn total(&self) -> usize {
        self.v.iter().take(self.n).fold(0, |sum, v| sum.saturating_add(v.len))
    }

    /// The strings, joined: for tests.
    pub fn to_vec(&self) -> Vec<u8> {
        let mut out = Vec::new();
        for v in self.v.iter().take(self.n) {
            // SAFETY: push() made the entry from a slice that is borrowed
            // for as long as `self` lives.
            out.extend_from_slice(unsafe { core::slice::from_raw_parts(v.base.cast::<u8>(), v.len) });
        }
        out
    }
}

/// `sendmsg(fd, ..., MSG_NOSIGNAL)` of the strings of `data`, joined, to
/// the address `name`.
pub fn send_iovs<const N: usize>(fd: &Fd, name: &[u8], data: &Iovs<'_, N>) -> Result<(), i32> {
    let (name, namelen) = addr_buf(name)?;
    let msg = MsgHdr {
        name: (&raw const name).cast::<c_void>(),
        namelen,
        iov: data.v.as_ptr(),
        iovlen: data.n,
        control: core::ptr::null(),
        controllen: 0,
        flags: 0,
    };
    // SAFETY: `name` holds `namelen` bytes; the first `n` entries of
    // `data` were made by push() from slices borrowed for as long as
    // `data` lives. The kernel only reads them.
    let n = unsafe { sendmsg(fd.raw(), &raw const msg, MSG_NOSIGNAL) };
    if n < 0 {
        Err(errno())
    } else {
        Ok(())
    }
}

/// One `writev()` of the strings of `data`: how many bytes were taken.
pub fn write_iovs<const N: usize>(fd: &OwnedFd, data: &Iovs<'_, N>) -> Result<usize, i32> {
    // SAFETY: as in send_iovs(); `n` is at most N, and more than IOV_MAX
    // entries are an error the kernel reports.
    let n = unsafe { writev(fd.as_raw_fd(), data.v.as_ptr(), data.n as c_int) };
    if n < 0 {
        Err(errno())
    } else {
        Ok(n as usize)
    }
}

/// `send_one_fd_sa()`: a message without data to the address `name` that
/// passes the descriptor `what`.
// port: src/basic/socket-util.c send_one_fd_sa tested=journal_send_differential
pub fn send_one_fd(fd: &Fd, name: &[u8], what: &OwnedFd) -> Result<(), i32> {
    let (name, namelen) = addr_buf(name)?;
    let control = PassFd { len: 20, level: SOL_SOCKET, ty: SCM_RIGHTS, fd: what.as_raw_fd(), pad: 0 };
    let msg = MsgHdr {
        name: (&raw const name).cast::<c_void>(),
        namelen,
        iov: core::ptr::null(),
        iovlen: 0,
        control: (&raw const control).cast::<c_void>(),
        controllen: size_of::<PassFd>(),
        flags: 0,
    };
    // SAFETY: `name` holds `namelen` bytes and `control` is one whole
    // control message of the length stated; there is no data. The kernel
    // only reads them.
    let n = unsafe { sendmsg(fd.raw(), &raw const msg, MSG_NOSIGNAL) };
    if n < 0 {
        Err(errno())
    } else {
        Ok(())
    }
}

/// `fd_nonblock()`: 1 if `O_NONBLOCK` had to be changed, else 0.
// port: src/basic/fd-util.c fd_nonblock
pub fn fd_nonblock(fd: &Fd, nonblock: bool) -> Result<c_int, i32> {
    // SAFETY: F_GETFL takes no third argument and F_SETFL an int; neither
    // touches memory.
    let flags = check(unsafe { fcntl(fd.raw(), F_GETFL, 0 as c_int) })?;
    let new = if nonblock { flags | O_NONBLOCK } else { flags & !O_NONBLOCK };
    if new == flags {
        return Ok(0);
    }
    // SAFETY: as above.
    check(unsafe { fcntl(fd.raw(), F_SETFL, new) })?;
    Ok(1)
}

/// `PROTECT_ERRNO`: puts the C library's `errno` back to what it was when
/// the value was made, once it goes out of scope. A negative one, which no
/// function sets, is not put back, as upstream does not either.
pub struct ErrnoGuard {
    saved: c_int,
}

impl ErrnoGuard {
    #[allow(clippy::new_without_default)]
    pub fn new() -> ErrnoGuard {
        // SAFETY: the location of this thread's errno is always readable.
        ErrnoGuard { saved: unsafe { *__errno_location() } }
    }

    /// The value that will be put back.
    pub fn saved(&self) -> i32 {
        self.saved
    }
}

impl Drop for ErrnoGuard {
    fn drop(&mut self) {
        if self.saved < 0 {
            return;
        }
        // SAFETY: the location of this thread's errno is always writable,
        // and no reference to it exists.
        unsafe { *__errno_location() = self.saved };
    }
}

/// Calls `f` with the message for `errnum` of `strerror_r()` (the GNU
/// variant), or with the `errno` it sets. `errno` is 0 while `f` runs, as in
/// upstream.
pub fn with_strerror<T>(errnum: i32, f: impl FnOnce(Result<&[u8], i32>) -> T) -> T {
    let mut buf = [0 as c_char; 257];
    // SAFETY: this thread's errno is writable; `buf` is writable storage of
    // the length passed. The GNU strerror_r() returns a NUL-terminated
    // string, `buf` or one of the C library's own, which stays as it is
    // while `f` has it.
    let text = unsafe {
        *__errno_location() = 0;
        let p = strerror_r(errnum, buf.as_mut_ptr(), buf.len());
        if *__errno_location() != 0 || p.is_null() {
            Err(errno())
        } else {
            Ok(CStr::from_ptr(p).to_bytes())
        }
    };
    f(text)
}

/// Calls `f` with the program's name, `program_invocation_short_name`, or
/// `None` if that is NULL.
///
/// It is not copied, because a signal handler may be asking, and so not
/// returned: the program may change the variable, and `rename_process()`
/// the string it points to.
pub fn with_program_name<T>(f: impl FnOnce(Option<&CStr>) -> T) -> T {
    // SAFETY: the C library sets this global to a NUL-terminated string
    // before main(), and whoever changes it owes the same to every reader.
    // It is read once, as a value. That no other thread changes it or the
    // string during the call is what upstream relies on as well.
    unsafe {
        let p = program_invocation_short_name;
        f(if p.is_null() { None } else { Some(CStr::from_ptr(p)) })
    }
}

/// Whether `secure_getenv(name)` is `value`, or `None` when it is unset.
/// Nothing is copied.
pub fn secure_env_is(name: &CStr, value: &CStr) -> Option<bool> {
    // SAFETY: `name` is a NUL-terminated string.
    let p = unsafe { secure_getenv(name.as_ptr()) };
    if p.is_null() {
        return None;
    }
    // SAFETY: as in secure_env(); it is compared at once and not kept.
    Some(unsafe { CStr::from_ptr(p) } == value)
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
