// SPDX-License-Identifier: LGPL-2.1-or-later
//! The exported functions of systemd v263's
//! `src/libsystemd/sd-daemon/sd-daemon.c`, under upstream's names and
//! prototypes (`src/systemd/sd-daemon.h`): seventeen of the twenty that
//! `libsystemd.sym` lists. The other three, `sd_notifyf()`,
//! `sd_pid_notifyf()` and `sd_pid_notifyf_with_fds()`, take a format and
//! variable arguments; they are C, for the reason docs/libsystemd.md gives,
//! (`variadic.c`) and call [`sd_oxide_pid_notify`] with the formatted
//! string.
//!
//! This module reads the environment, makes the system calls through
//! [`crate::sys`] and leaves every decision to [`crate::daemon`]. It
//! holds no `unsafe`.
//!
//! Behaviour at the edges, compared with the C code:
//!
//! - nothing is logged (upstream logs failures at debug level);
//! - the inode number of the process's own pidfd, which `sd_listen_fds()`
//!   compares with `$LISTEN_PIDFDID`, is looked up on each call that needs
//!   it, where upstream caches it per process;
//! - `sd_booted()` asks with `lstat()` where upstream uses
//!   `faccessat(F_OK, AT_SYMLINK_NOFOLLOW)`: the same answer and the same
//!   errors for a path that ends in a slash.
// `unsafe` is denied crate-wide; `shim!` allows it for `no_mangle` alone and
// forbids it in each body.

use crate::cabi::{names_out, ret_out, AddrLen, FdCount, FdSize, FdsPtr, OptStr, Out, OutNames, PathLen, PathPtr, SockAddrPtr, UnixPath};
use crate::daemon::{self, Address, ListenEnv, Ucred, UnixWant, SCM_MAX_FD};
use crate::sd_id128::{errno_is_not_supported, errno_is_privilege};
use crate::shim;
use crate::sys::{self, Fd, Stat, AF_INET, AF_INET6, AF_UNIX, AF_VSOCK, E2BIG, EADDRINUSE, EBADF, EINVAL, EIO, ENOBUFS, ENODEV, ENOENT, ENOTDIR, EOPNOTSUPP, EOVERFLOW, EPFNOSUPPORT, EPROTO, ETIMEDOUT, S_IFCHR, S_IFIFO, S_IFMT, S_IFREG, S_IFSOCK};
use core::ffi::{c_int, CStr};
use std::ffi::CString;
use std::os::fd::OwnedFd;

const SNDBUF_SIZE: c_int = 8 * 1024 * 1024;

/// `getenv()`: the C library's, not `std::env`, which would take a lock
/// that a forked child may never get (see [`sys::env`]).
fn env(name: &CStr) -> Option<Vec<u8>> {
    sys::env(name)
}

/// `unsetenv()` for each name, if asked to.
fn unset(unset_environment: c_int, names: &[&CStr]) {
    if unset_environment != 0 {
        for name in names {
            sys::env_unset(name);
        }
    }
}

/// A result as C gets it: the value, or the negative errno value.
fn ret(r: Result<c_int, i32>) -> c_int {
    match r {
        Ok(v) => v,
        Err(e) if 0 < e && e < 4096 => -e,
        Err(_) => -EIO,
    }
}

/// `getpid_cached()`, not cached: the system call each time, so there is
/// no cache to reset in a forked child.
fn pid() -> i32 {
    sys::pid()
}

/// `is_name_to_handle_at_fatal_error()`, for a positive errno value.
// port: src/basic/mountpoint-util.c is_name_to_handle_at_fatal_error
fn handle_error_is_fatal(e: i32) -> bool {
    !(errno_is_not_supported(e) || errno_is_privilege(e) || e == EOVERFLOW || e == EINVAL)
}

/// `pidfd_get_inode_id_impl()`: the file handle, or the inode number
/// where the kernel has no handles for pidfds yet.
// port: src/basic/pidfd-util.c pidfd_get_inode_id_impl partial
fn pidfd_inode_id(fd: &Fd) -> Result<u64, i32> {
    match sys::fd_handle_u64(fd) {
        Ok(id) => Ok(id),
        Err(e) if handle_error_is_fatal(e) => Err(e),
        Err(_) => Ok(sys::fstat(fd)?.ino),
    }
}

/// `pidfd_get_inode_id_self_cached()`, not cached.
// port: src/basic/pidfd-util.c pidfd_get_inode_id_self_cached partial
// port: src/basic/pidfd-util.c pidfd_get_inode_id partial
// port: src/basic/pidfd-util.c pidfd_check_pidfs partial
fn own_pidfd_id() -> Result<u64, i32> {
    let own = sys::pidfd_open(pid() as u32)?;
    let fd = Fd::from(&own);
    if sys::fstatfs_type(&fd)? != sys::PID_FS_MAGIC {
        return Err(EOPNOTSUPP);
    }
    pidfd_inode_id(&fd)
}

fn listen_fds() -> Result<c_int, i32> {
    let env = ListenEnv {
        pid: env(c"LISTEN_PID").map(|e| daemon::env_u64(&e)),
        pidfdid: env(c"LISTEN_PIDFDID").map(|e| daemon::env_u64(&e)),
        fds: env(c"LISTEN_FDS").map(|e| daemon::env_int(&e)),
    };
    // Upstream asks for its own id only when it has one to compare with.
    let own = match env.pidfdid {
        Some(Ok(_)) => own_pidfd_id().ok(),
        _ => None,
    };
    let n = daemon::listen_decide(&env, pid(), own)?;
    if n <= 0 {
        return Ok(n);
    }
    daemon::cloexec_passed(n)
}

const LISTEN_VARS: [&CStr; 4] = [c"LISTEN_PID", c"LISTEN_PIDFDID", c"LISTEN_FDS", c"LISTEN_FDNAMES"];

shim! {
    /// `int sd_listen_fds(int unset_environment)`
    fn sd_listen_fds<'a>(unset_environment: c_int) -> c_int {
        let r = listen_fds();
        unset(unset_environment, &LISTEN_VARS);
        ret(r)
    }
}

shim! {
    /// `int sd_listen_fds_with_names(int unset_environment, char ***ret_names)`
    fn sd_listen_fds_with_names<'a>(unset_environment: c_int, ret_names: OutNames<'a>) -> c_int {
        let Some(mut out) = ret_names else {
            let r = listen_fds();
            unset(unset_environment, &LISTEN_VARS);
            return ret(r);
        };
        let names = match env(c"LISTEN_FDNAMES").map(|e| daemon::split_names(&e)) {
            Some(Err(e)) => {
                unset(unset_environment, &LISTEN_VARS);
                return ret(Err(e));
            },
            Some(Ok(l)) => Some(l),
            None => None,
        };
        let r = listen_fds();
        unset(unset_environment, &LISTEN_VARS);
        let n = match r {
            Ok(n) if n > 0 => n,
            other => return ret(other),
        };
        ret(daemon::listen_names(names, n).and_then(|l| names_out(&l, &mut out)).map(|()| n))
    }
}

/// `stat_inode_same()`.
// port: src/basic/stat-util.c stat_inode_same
pub(crate) fn inode_same(a: &Stat, b: &Stat) -> bool {
    a.dev != (0, 0) && b.dev != (0, 0) && (a.mode ^ b.mode) & S_IFMT == 0 && a.dev == b.dev && a.ino == b.ino
}

/// `stat()` of the path given with a descriptor: `None` if there is
/// nothing there.
fn stat_path(path: &CStr) -> Result<Option<Stat>, i32> {
    match sys::stat(path) {
        Ok(st) => Ok(Some(st)),
        Err(ENOENT | ENOTDIR) => Ok(None),
        Err(e) => Err(e),
    }
}

// port: src/libsystemd/sd-daemon/sd-daemon.c sd_is_fifo tested=daemon_differential
fn is_fifo(fd: c_int, path: Option<&CStr>) -> Result<c_int, i32> {
    let fd = Fd::new(fd).ok_or(EBADF)?;
    let st_fd = sys::fstat(&fd)?;
    if st_fd.mode & S_IFMT != S_IFIFO {
        return Ok(0);
    }
    let Some(path) = path else {
        return Ok(1);
    };
    Ok(stat_path(path)?.map_or(0, |st_path| c_int::from(inode_same(&st_path, &st_fd))))
}

// port: src/libsystemd/sd-daemon/sd-daemon.c sd_is_special tested=daemon_differential
fn is_special(fd: c_int, path: Option<&CStr>) -> Result<c_int, i32> {
    let fd = Fd::new(fd).ok_or(EBADF)?;
    let st_fd = sys::fstat(&fd)?;
    let reg = |st: &Stat| st.mode & S_IFMT == S_IFREG;
    let chr = |st: &Stat| st.mode & S_IFMT == S_IFCHR;
    if !reg(&st_fd) && !chr(&st_fd) {
        return Ok(0);
    }
    let Some(path) = path else {
        return Ok(1);
    };
    let Some(st_path) = stat_path(path)? else {
        return Ok(0);
    };
    if reg(&st_fd) && reg(&st_path) {
        return Ok(c_int::from(inode_same(&st_path, &st_fd)));
    }
    if chr(&st_fd) && chr(&st_path) {
        return Ok(c_int::from(st_path.rdev == st_fd.rdev));
    }
    Ok(0)
}

// port: src/libsystemd/sd-daemon/sd-daemon.c is_socket_internal tested=daemon_differential
fn is_socket_internal(fd: &Fd, ty: c_int, listening: c_int) -> Result<bool, i32> {
    if ty < 0 {
        return Err(EINVAL);
    }
    if sys::fstat(fd)?.mode & S_IFMT != S_IFSOCK {
        return Ok(false);
    }
    if ty != 0 && sys::getsockopt_int(fd, sys::SOL_SOCKET, sys::SO_TYPE)? != ty {
        return Ok(false);
    }
    if listening >= 0 {
        let accepting = sys::getsockopt_int(fd, sys::SOL_SOCKET, sys::SO_ACCEPTCONN)?;
        if (accepting == 0) != (listening == 0) {
            return Ok(false);
        }
    }
    Ok(true)
}

// port: src/libsystemd/sd-daemon/sd-daemon.c sd_is_socket tested=daemon_differential
fn is_socket(fd: c_int, family: c_int, ty: c_int, listening: c_int) -> Result<c_int, i32> {
    let fd = Fd::new(fd).ok_or(EBADF)?;
    if family < 0 {
        return Err(EINVAL);
    }
    if !is_socket_internal(&fd, ty, listening)? {
        return Ok(0);
    }
    if family > 0 {
        let name = sys::sockname(&fd)?;
        return Ok(c_int::from(c_int::from(daemon::family_of(&name.bytes, name.len)?) == family));
    }
    Ok(1)
}

fn is_socket_inet(fd: c_int, family: c_int, ty: c_int, listening: c_int, port: u16) -> Result<c_int, i32> {
    let fd = Fd::new(fd).ok_or(EBADF)?;
    if family != 0 && family != c_int::from(AF_INET) && family != c_int::from(AF_INET6) {
        return Err(EINVAL);
    }
    if !is_socket_internal(&fd, ty, listening)? {
        return Ok(0);
    }
    let name = sys::sockname(&fd)?;
    Ok(c_int::from(daemon::inet_match(&name.bytes, name.len, family, port)?))
}

fn is_socket_sockaddr(fd: c_int, ty: c_int, addr: Option<&[u8]>, listening: c_int) -> Result<c_int, i32> {
    let fd = Fd::new(fd).ok_or(EBADF)?;
    let addr = addr.ok_or(EINVAL)?;
    let family = match addr {
        [a, b, ..] => u16::from_ne_bytes([*a, *b]),
        _ => return Err(ENOBUFS),
    };
    if family != AF_INET && family != AF_INET6 {
        return Err(EPFNOSUPPORT);
    }
    if !is_socket_internal(&fd, ty, listening)? {
        return Ok(0);
    }
    let name = sys::sockname(&fd)?;
    Ok(c_int::from(daemon::sockaddr_match(&name.bytes, name.len, addr)?))
}

fn is_socket_unix(fd: c_int, ty: c_int, listening: c_int, path: UnixPath<'_>) -> Result<c_int, i32> {
    let fd = Fd::new(fd).ok_or(EBADF)?;
    if !is_socket_internal(&fd, ty, listening)? {
        return Ok(0);
    }
    let name = sys::sockname(&fd)?;
    if daemon::family_of(&name.bytes, name.len)? != AF_UNIX {
        return Ok(0);
    }
    let want = match &path {
        UnixPath::Null => UnixWant::Any,
        UnixPath::Str(s) if s.is_empty() => UnixWant::Unnamed,
        UnixPath::Str(s) => UnixWant::Path(s.to_bytes_with_nul()),
        // l >= offsetof(sun_path) + length + 1, or it is not this socket.
        UnixPath::Path(p) => match p.if_fits((name.len as usize).saturating_sub(2)) {
            Some(bytes) => UnixWant::Path(bytes),
            None => return Ok(0),
        },
        UnixPath::Abstract(p) => UnixWant::Abstract(p),
    };
    Ok(c_int::from(daemon::unix_match(&name.bytes, name.len, &want)))
}

// port: src/libsystemd/sd-daemon/sd-daemon.c sd_is_mq tested=daemon_differential
fn is_mq(fd: c_int, path: Option<&CStr>) -> Result<c_int, i32> {
    let fd = Fd::new(fd).ok_or(EBADF)?;
    sys::fd_validate(&fd)?;
    match sys::mq_getattr_ok(&fd) {
        Ok(()) => {},
        // A descriptor that is not a message queue.
        Err(EBADF) => return Ok(0),
        Err(e) => return Err(e),
    }
    if let Some(path) = path {
        if !path.to_bytes().starts_with(b"/") {
            return Err(EINVAL);
        }
        let a = sys::fstat(&fd)?;
        // path_join("/dev/mqueue", path)
        let mut fpath = b"/dev/mqueue".to_vec();
        fpath.extend_from_slice(path.to_bytes());
        let fpath = CString::new(fpath).map_err(|_| EINVAL)?;
        let b = sys::stat(&fpath)?;
        if !inode_same(&a, &b) {
            return Ok(0);
        }
    }
    Ok(1)
}

shim! {
    /// `int sd_is_fifo(int fd, const char *path)`
    fn sd_is_fifo<'a>(fd: c_int, path: OptStr<'a>) -> c_int {
        ret(is_fifo(fd, path))
    }
}

shim! {
    /// `int sd_is_special(int fd, const char *path)`
    fn sd_is_special<'a>(fd: c_int, path: OptStr<'a>) -> c_int {
        ret(is_special(fd, path))
    }
}

shim! {
    /// `int sd_is_socket(int fd, int family, int type, int listening)`
    fn sd_is_socket<'a>(fd: c_int, family: c_int, ty: c_int, listening: c_int) -> c_int {
        ret(is_socket(fd, family, ty, listening))
    }
}

shim! {
    /// `int sd_is_socket_inet(int fd, int family, int type, int listening, uint16_t port)`
    fn sd_is_socket_inet<'a>(fd: c_int, family: c_int, ty: c_int, listening: c_int, port: u16) -> c_int {
        ret(is_socket_inet(fd, family, ty, listening, port))
    }
}

shim! {
    /// `int sd_is_socket_sockaddr(int fd, int type, const struct sockaddr *addr, unsigned addr_len, int listening)`
    fn sd_is_socket_sockaddr<'a>(fd: c_int, ty: c_int, addr: SockAddrPtr<'a>, addr_len: AddrLen, listening: c_int) -> c_int {
        ret(is_socket_sockaddr(fd, ty, addr.with_len(addr_len), listening))
    }
}

shim! {
    /// `int sd_is_socket_unix(int fd, int type, int listening, const char *path, size_t length)`
    fn sd_is_socket_unix<'a>(fd: c_int, ty: c_int, listening: c_int, path: PathPtr<'a>, length: PathLen) -> c_int {
        // assert_return(fd >= 0, -EBADF) comes before anything is read.
        if fd < 0 {
            return -EBADF;
        }
        ret(is_socket_unix(fd, ty, listening, path.with_len(length)))
    }
}

shim! {
    /// `int sd_is_mq(int fd, const char *path)`
    fn sd_is_mq<'a>(fd: c_int, path: OptStr<'a>) -> c_int {
        ret(is_mq(fd, path))
    }
}

/// `vsock_bind_privileged_port()`: the highest free port below 1024.
// port: src/libsystemd/sd-daemon/sd-daemon.c vsock_bind_privileged_port
fn vsock_bind_privileged_port(fd: &OwnedFd) -> Result<(), i32> {
    let mut port: u32 = 1023;
    loop {
        // struct sockaddr_vm with VMADDR_CID_ANY.
        let mut sa = vec![40u8, 0, 0, 0];
        sa.extend_from_slice(&port.to_ne_bytes());
        sa.extend_from_slice(&u32::MAX.to_ne_bytes());
        sa.extend_from_slice(&[0; 4]);
        match sys::bind_addr(fd, &sa) {
            Err(EADDRINUSE) if port > 1 => port -= 1,
            r => return r,
        }
    }
}

/// `fd_inc_sndbuf()`.
// port: src/basic/socket-util.c fd_set_sndbuf partial
pub(crate) fn fd_inc_sndbuf(fd: &Fd, n: c_int) -> Result<(), i32> {
    let enough = |fd: &Fd| matches!(sys::getsockopt_int(fd, sys::SOL_SOCKET, sys::SO_SNDBUF), Ok(v) if i64::from(v) >= i64::from(n) * 2);
    if enough(fd) {
        return Ok(());
    }
    sys::setsockopt_int(fd, sys::SOL_SOCKET, sys::SO_SNDBUF, n)?;
    if enough(fd) {
        return Ok(());
    }
    sys::setsockopt_int(fd, sys::SOL_SOCKET, sys::SO_SNDBUFFORCE, n)
}

/// The socket for a notification: of the type the address asks for, a
/// datagram socket if it asks for none, and for `AF_VSOCK`, where
/// datagrams may not exist, a sequenced-packet or a stream socket.
fn notify_socket(address: &Address) -> Result<(OwnedFd, c_int), i32> {
    let ty = if address.ty == 0 { daemon::SOCK_DGRAM } else { address.ty };
    match sys::socket_cloexec(address.family, ty) {
        Ok(fd) => Ok((fd, ty)),
        Err(e) => {
            if !(errno_is_not_supported(e) || e == ENODEV) || address.family != AF_VSOCK || address.ty > 0 {
                return Err(e);
            }
            match sys::socket_cloexec(address.family, daemon::SOCK_SEQPACKET) {
                Ok(fd) => Ok((fd, daemon::SOCK_SEQPACKET)),
                Err(e) if errno_is_not_supported(e) => Ok((sys::socket_cloexec(address.family, daemon::SOCK_STREAM)?, daemon::SOCK_STREAM)),
                Err(e) => Err(e),
            }
        },
    }
}

/// `pid_notify_with_fds_internal()`: 0 if `$NOTIFY_SOCKET` is unset, 1
/// once `state` has been sent, whole and unchanged.
// port: src/libsystemd/sd-daemon/sd-daemon.c pid_notify_with_fds_internal tested=daemon_differential
fn pid_notify_with_fds_internal(pid_arg: i32, state: Option<&[u8]>, fds: Option<&[c_int]>) -> Result<c_int, i32> {
    let state = state.ok_or(EINVAL)?;
    let fds = fds.ok_or(EINVAL)?;
    if fds.len() > SCM_MAX_FD {
        return Err(E2BIG);
    }
    let Some(e) = env(c"NOTIFY_SOCKET") else {
        return Ok(0);
    };
    let address = daemon::notify_address(&e)?;
    let (fd, ty) = notify_socket(&address)?;
    if address.family == AF_VSOCK {
        match vsock_bind_privileged_port(&fd) {
            Err(e) if !errno_is_privilege(e) => return Err(e),
            _ => {},
        }
    }
    let connected = ty == daemon::SOCK_STREAM || ty == daemon::SOCK_SEQPACKET;
    if connected {
        sys::connect_addr(&fd, &address.bytes)?;
    }
    let name = if connected { None } else { Some(address.bytes.as_slice()) };
    let _ = fd_inc_sndbuf(&Fd::from(&fd), SNDBUF_SIZE);

    let mut send_ucred = (pid_arg != 0 && pid_arg != pid()) || sys::uid() != sys::euid() || sys::gid() != sys::egid();
    let ucred = || Ucred { pid: if pid_arg != 0 { pid_arg } else { pid() }, uid: sys::uid(), gid: sys::gid() };
    let mut control = daemon::control(fds, send_ucred.then(ucred));
    let mut rest = state;
    loop {
        // First with the credentials asked for; if the kernel refuses
        // them, once more with our own, which it adds by itself.
        let n = match sys::send_msg(&fd, name, rest, &control) {
            Ok(n) => {
                // Unless this is a stream, all of it goes out at once.
                if ty != daemon::SOCK_STREAM && n < rest.len() {
                    return Err(EIO);
                }
                // Descriptors and credentials are sent once.
                control = Vec::new();
                n
            },
            Err(e) => {
                if !send_ucred {
                    return Err(e);
                }
                send_ucred = false;
                control = daemon::control(fds, None);
                0
            },
        };
        // iovec_inc_many()
        if rest.is_empty() {
            break;
        }
        rest = rest.get(n..).unwrap_or(&[]);
        if n > 0 && rest.is_empty() {
            break;
        }
    }

    if address.family == AF_VSOCK && connected {
        // The end of the message is the end of the stream; wait for the
        // other side to close.
        sys::shutdown_write(&fd)?;
        if sys::recv_one(&fd)? > 0 {
            return Err(EPROTO);
        }
    }
    Ok(1)
}

/// What every notify function is: send, then drop `$NOTIFY_SOCKET` if
/// asked to.
fn pid_notify(pid: i32, unset_environment: c_int, state: Option<&CStr>, fds: Option<&[c_int]>) -> c_int {
    let r = pid_notify_with_fds_internal(pid, state.map(CStr::to_bytes), fds);
    unset(unset_environment, &[c"NOTIFY_SOCKET"]);
    ret(r)
}

shim! {
    /// The function under `sd_notifyf()`, `sd_pid_notifyf()` and
    /// `sd_pid_notifyf_with_fds()` in `variadic.c`: not part of the
    /// interface of the library, and not exported from it. The three
    /// count as ported here: what they do beyond `vasprintf()`, which
    /// stays C, is this function.
    // port: src/libsystemd/sd-daemon/sd-daemon.c sd_notifyf
    // port: src/libsystemd/sd-daemon/sd-daemon.c sd_pid_notifyf
    // port: src/libsystemd/sd-daemon/sd-daemon.c sd_pid_notifyf_with_fds
    fn sd_oxide_pid_notify<'a>(pid: c_int, unset_environment: c_int, state: OptStr<'a>, fds: FdsPtr<'a>, n_fds: FdSize) -> c_int {
        pid_notify(pid, unset_environment, state, fds.with_size(n_fds))
    }
}

shim! {
    /// `int sd_pid_notify_with_fds(pid_t pid, int unset_environment, const char *state, const int *fds, unsigned n_fds)`
    // port: src/libsystemd/sd-daemon/sd-daemon.c sd_pid_notify_with_fds tested=daemon_differential
    fn sd_pid_notify_with_fds<'a>(pid: c_int, unset_environment: c_int, state: OptStr<'a>, fds: FdsPtr<'a>, n_fds: FdCount) -> c_int {
        pid_notify(pid, unset_environment, state, fds.with_count(n_fds))
    }
}

shim! {
    /// `int sd_pid_notify(pid_t pid, int unset_environment, const char *state)`
    // port: src/libsystemd/sd-daemon/sd-daemon.c sd_pid_notify tested=daemon_differential
    fn sd_pid_notify<'a>(pid: c_int, unset_environment: c_int, state: OptStr<'a>) -> c_int {
        pid_notify(pid, unset_environment, state, Some(&[]))
    }
}

shim! {
    /// `int sd_notify(int unset_environment, const char *state)`
    // port: src/libsystemd/sd-daemon/sd-daemon.c sd_notify tested=daemon_differential
    fn sd_notify<'a>(unset_environment: c_int, state: OptStr<'a>) -> c_int {
        pid_notify(0, unset_environment, state, Some(&[]))
    }
}

// port: src/libsystemd/sd-daemon/sd-daemon.c sd_pid_notify_barrier tested=daemon_differential
fn pid_notify_barrier(pid: i32, timeout: u64) -> Result<c_int, i32> {
    let (reader, writer) = sys::pipe_cloexec()?;
    let r = pid_notify_with_fds_internal(pid, Some(b"BARRIER=1"), Some(&[Fd::from(&writer).raw()]))?;
    if r <= 0 {
        return Ok(r);
    }
    drop(writer);
    // POLLHUP is implicit: the manager closes its copy once it has seen
    // everything sent before.
    if sys::wait_for_event(&reader, 0, timeout)? == 0 {
        return Err(ETIMEDOUT);
    }
    Ok(1)
}

shim! {
    /// `int sd_pid_notify_barrier(pid_t pid, int unset_environment, uint64_t timeout)`
    fn sd_pid_notify_barrier<'a>(pid: c_int, unset_environment: c_int, timeout: u64) -> c_int {
        let r = pid_notify_barrier(pid, timeout);
        unset(unset_environment, &[c"NOTIFY_SOCKET"]);
        ret(r)
    }
}

shim! {
    /// `int sd_notify_barrier(int unset_environment, uint64_t timeout)`
    // port: src/libsystemd/sd-daemon/sd-daemon.c sd_notify_barrier tested=daemon_differential
    fn sd_notify_barrier<'a>(unset_environment: c_int, timeout: u64) -> c_int {
        let r = pid_notify_barrier(0, timeout);
        unset(unset_environment, &[c"NOTIFY_SOCKET"]);
        ret(r)
    }
}

// port: src/libsystemd/sd-daemon/sd-daemon.c sd_pidfd_get_inode_id tested=daemon_differential
fn pidfd_get_inode_id(pidfd: c_int) -> Result<u64, i32> {
    let fd = Fd::new(pidfd).ok_or(EBADF)?;
    // Are pidfds backed by pidfs at all? Ask with one of our own, not
    // with the one passed in, which is not to be trusted.
    if own_pidfd_id().is_err() {
        return Err(EOPNOTSUPP);
    }
    if sys::fstatfs_type(&fd)? != sys::PID_FS_MAGIC {
        // pidfs is around, so it is the descriptor that is of another kind.
        return Err(EBADF);
    }
    pidfd_inode_id(&fd)
}

shim! {
    /// `int sd_pidfd_get_inode_id(int pidfd, uint64_t *ret)`
    fn sd_pidfd_get_inode_id<'a>(pidfd: c_int, ret: Out<'a, u64>) -> c_int {
        ret_out(0, pidfd_get_inode_id(pidfd), ret)
    }
}

shim! {
    /// `int sd_booted(void)`
    // port: src/libsystemd/sd-daemon/sd-daemon.c sd_booted tested=daemon_differential
    fn sd_booted<'a>() -> c_int {
        // The runtime unit file directory is made very early during boot.
        match std::fs::symlink_metadata("/run/systemd/system/") {
            Ok(_) => 1,
            Err(e) => match e.raw_os_error() {
                Some(ENOENT) => 0,
                Some(e) if 0 < e && e < 4096 => -e,
                _ => -EIO,
            },
        }
    }
}

shim! {
    /// `int sd_watchdog_enabled(int unset_environment, uint64_t *usec)`
    fn sd_watchdog_enabled<'a>(unset_environment: c_int, usec: Out<'a, u64>) -> c_int {
        let r = daemon::watchdog_decide(
            env(c"WATCHDOG_USEC").map(|e| daemon::env_u64(&e)),
            env(c"WATCHDOG_PID").map(|e| daemon::env_u64(&e)),
            pid(),
        );
        unset(unset_environment, &[c"WATCHDOG_USEC", c"WATCHDOG_PID"]);
        match r {
            Ok(Some(u)) => ret_out(1, Ok(u), usec),
            Ok(None) => 0,
            Err(e) => ret(Err(e)),
        }
    }
}
