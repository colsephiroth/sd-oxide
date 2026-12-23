// SPDX-License-Identifier: LGPL-2.1-or-later
//! The functions of systemd v263's `src/libsystemd/sd-login/sd-login.c`:
//! those that read the files logind and machined keep under
//! `/run/systemd`, for a user, session, seat or machine that the caller
//! names; those that read the control group of a process from `/proc`
//! (`sd_pid_get_*()`), also of the process of a pidfd or at the other end
//! of a socket (`sd_pidfd_get_*()`, `sd_peer_get_*()`); and the monitor
//! (`sd_login_monitor_*()`). These are the seventy-one sd-login functions
//! `libsystemd.sym` lists.
//!
//! They are methods of [`Login`], which knows the directories to read
//! and returns the value or the list itself, with `None` where upstream
//! returns a `NULL` list. The exported functions at the end of the file
//! call them on `/run/systemd` and `/proc` and hand the results to C: a
//! string or an array as a block from `malloc()`, which the caller
//! frees, and the count upstream returns.
//!
//! A session or a seat is `Some(name)` or `None`, upstream's `NULL`: the
//! caller's own session, found through the caller's control group
//! (`sd_pid_get_session(0)`), and the seat of that session.
//!
//! This module reads the files and lists the directories; every decision
//! is in [`crate::login`]. It holds no `unsafe`.
//!
//! Behaviour at the edges, compared with the C code:
//!
//! - as upstream, the seat of the caller's session is the value of `SEAT`
//!   in the session's file as it is, not checked to be a file name the
//!   way a seat that is passed in is: with `SEAT=../sessions/c1` the
//!   functions asked about the caller's seat read that session's file.
//!   Only root can write the file, and logind writes a valid seat name;
//!   `docs/properties/login.md` limits its first property to names that
//!   are passed in;
//! - nothing is logged (upstream warns about a file that is not UTF-8);
//! - upstream's `pidfd_get_info()` also skips the ioctl once another
//!   part of the library has found that pidfds are not on pidfs
//!   (`have_pidfs`); nothing here sets that, as nothing does in these
//!   functions upstream;
//! - when memory runs out upstream returns `-ENOMEM`. So does this where
//!   the contents of a file are read and where a block for the caller is
//!   made, and nothing has been written to the caller then. Everything
//!   between the two (the values, the lists, the paths) is allocated by
//!   Rust, which ends the process when there is no memory for it;
//! - how large a file may be depends upstream on what `malloc()` makes of
//!   an allocation of 64 MiB: `E2BIG` starts here where it does with glibc
//!   and pages of 4 KiB, a little under 4 KiB above 64 MiB.

use crate::cabi::{
    array_out, cbuf_copy, cstr_out, names_out, out_put, ptr_put, ptr_put_null, ret_out, strv_copy, strv_put,
    strv_put_null, Handle, OptStr, Out, OutArr, OutCStr, OutNames, OutPtr, OutStr, OutStrv, OwnedHandle,
};
use crate::login::{self, SeatActive, SeatSessions, EBADF, EINVAL, EIO, ENODATA, ENOENT, ENOMEM};
use crate::sys::{self, Fd};
use std::os::fd::OwnedFd;
use std::sync::atomic::{AtomicBool, Ordering};
use crate::shim;
use core::ffi::{c_int, c_uint, CStr};
use sd_unit_file::parse::parse_uid;
use std::ffi::{CString, OsStr};
use std::io::Read;
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::path::{Path, PathBuf};

/// The size from which a file is `E2BIG`. `read_full_stream_full()`
/// allocates `READ_FULL_BYTES_MAX` and two bytes, which is 64 MiB and one,
/// and then fills what `malloc()` gave it but for one byte. It fails when
/// that is full, not when `READ_FULL_BYTES_MAX` is reached. glibc rounds
/// the allocation up to whole pages and keeps 16 bytes of them.
const TOO_BIG: u64 = 64 * 1024 * 1024 + 4096 - 16 - 1;
const E2BIG: i32 = 7;
const EOVERFLOW: i32 = 75;

/// A file, whole, or the errno value of reading it.
type File = Result<Vec<u8>, i32>;

/// A key of a file: see [`login::lookup`].
type Value = Result<Option<Vec<u8>>, i32>;

/// The errno value of an error of `std`. One it makes itself has none;
/// that is only the lack of memory for the contents of a file.
pub(crate) fn io_errno(e: &std::io::Error) -> i32 {
    match e.raw_os_error() {
        Some(e) if 0 < e && e < 4096 => e,
        _ if e.kind() == std::io::ErrorKind::OutOfMemory => ENOMEM,
        _ => EIO,
    }
}

/// `read_full_file()`: the contents of a file or the errno value.
// port: src/basic/fileio.c read_full_file_full partial
// port: src/basic/fileio.c read_full_stream_full partial
pub(crate) fn read_full_file(path: &Path) -> Result<Vec<u8>, i32> {
    let file = std::fs::File::open(path).map_err(|e| io_errno(&e))?;
    let mut contents = Vec::new();
    file.take(TOO_BIG).read_to_end(&mut contents).map_err(|e| io_errno(&e))?;
    if contents.len() as u64 == TOO_BIG {
        return Err(E2BIG);
    }
    Ok(contents)
}

/// Upstream's `cached_supported` of `pidfd_get_info()`: once the kernel
/// has refused `ioctl(PIDFD_GET_INFO)` as unsupported, for whatever
/// descriptor, the process asks `fdinfo` from then on. Which of the two
/// is asked shows where they differ: a descriptor that is not open is
/// `EBADF` from the ioctl, and from `fdinfo` `ENOSYS` if `/proc` is not
/// mounted.
static PIDFD_GET_INFO_SUPPORTED: AtomicBool = AtomicBool::new(true);

/// Where logind's and machined's files are.
pub struct Login {
    run: PathBuf,
    proc: PathBuf,
}

impl Login {
    /// The files of this system: `/run/systemd`.
    pub fn system() -> Login {
        Login { run: PathBuf::from("/run/systemd"), proc: PathBuf::from("/proc") }
    }

    /// The files under another directory, laid out as under
    /// `/run/systemd`, with what stands for `/proc` in its directory
    /// `proc`: for tests.
    pub fn at(run: impl Into<PathBuf>) -> Login {
        let run = run.into();
        let proc = run.join("proc");
        Login { run, proc }
    }

    /// The contents of `DIR/NAME` or the errno value.
    fn read(&self, dir: &str, name: &[u8]) -> Result<Vec<u8>, i32> {
        // path_join(): the name follows the directory and a slash as it is,
        // also one that starts with a slash.
        let mut path = self.run.join(dir).into_os_string();
        path.push("/");
        path.push(OsStr::from_bytes(name));
        read_full_file(Path::new(&path))
    }

    /// `get_files_in_directory()`: the names in `DIR` that are files or
    /// symbolic links and neither hidden nor backups, in the directory's
    /// order. `None`, upstream's `NULL` list, when there are none.
    // port: src/basic/fs-util.c get_files_in_directory tested=login_differential
    // port: src/basic/dirent-util.c dirent_is_file tested=login_differential
    fn files(&self, dir: &str) -> Result<Option<Vec<Vec<u8>>>, i32> {
        let mut names = Vec::new();
        for entry in std::fs::read_dir(self.run.join(dir)).map_err(|e| io_errno(&e))? {
            let entry = entry.map_err(|e| io_errno(&e))?;
            let file_type = match entry.file_type() {
                Ok(t) => t,
                // readdir_ensure_type(): gone since it was listed.
                Err(e) if io_errno(&e) == ENOENT => continue,
                Err(e) => return Err(io_errno(&e)),
            };
            let name = entry.file_name();
            if (file_type.is_file() || file_type.is_symlink()) && !sd_unit_file::hidden_or_backup_file(name.as_bytes()) {
                names.push(name.as_bytes().to_vec());
            }
        }
        Ok(if names.is_empty() { None } else { Some(names) })
    }

    fn user(&self, uid: u32, key: &[u8]) -> Value {
        let name = login::uid_file(uid)?;
        login::lookup(&self.read("users", &name), key)
    }

    /// `file_of_session()`: the name of a session's file. `None`,
    /// upstream's `NULL`, is the session of the caller, which
    /// `sd_pid_get_session(0)` finds; its errors are returned as they are.
    fn session_name(&self, session: Option<&[u8]>) -> Result<Vec<u8>, i32> {
        match session {
            Some(session) => login::session_file(session),
            None => self.pid_get_session(0),
        }
    }

    /// `file_of_seat()`: the name of a seat's file. `None`, upstream's
    /// `NULL`, is the seat of the caller's session: the value of `SEAT`
    /// in that session's file, which upstream joins to the directory
    /// without looking at it. So does this; see the head of the file.
    fn seat_name(&self, seat: Option<&[u8]>) -> Result<Vec<u8>, i32> {
        match seat {
            Some(seat) => login::seat_file(seat),
            None => self.session_get_seat(None),
        }
    }

    fn session(&self, session: Option<&[u8]>, key: &[u8]) -> Value {
        let name = self.session_name(session)?;
        login::lookup(&self.read("sessions", &name), key)
    }

    fn seat(&self, seat: Option<&[u8]>, key: &[u8]) -> Value {
        let name = self.seat_name(seat)?;
        login::lookup(&self.read("seats", &name), key)
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_uid_get_state tested=login_differential
    pub fn uid_get_state(&self, uid: u32) -> Result<Vec<u8>, i32> {
        let name = login::uid_file(uid)?;
        login::uid_state(login::lookup(&self.read("users", &name), b"STATE"))
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_uid_get_display tested=login_differential
    pub fn uid_get_display(&self, uid: u32) -> Result<Vec<u8>, i32> {
        let name = login::uid_file(uid)?;
        login::uid_display(login::lookup(&self.read("users", &name), b"DISPLAY"))
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_uid_get_login_time tested=login_differential
    pub fn uid_get_login_time(&self, uid: u32) -> Result<u64, i32> {
        let name = login::uid_file(uid)?;
        let file = self.read("users", &name);
        login::uid_login_time(login::lookup(&file, b"STATE"), login::lookup(&file, b"REALTIME"))
    }

    /// Whether the user has a session on the seat; with `require_active`,
    /// whether the user's session is the active one there.
    // port: src/libsystemd/sd-login/sd-login.c sd_uid_is_on_seat tested=login_differential
    pub fn uid_is_on_seat(&self, uid: u32, require_active: bool, seat: Option<&[u8]>) -> Result<bool, i32> {
        login::uid_file(uid)?;
        let name = self.seat_name(seat)?;
        let key: &[u8] = if require_active { b"ACTIVE_UID" } else { b"UIDS" };
        login::uid_on_seat(uid, login::lookup(&self.read("seats", &name), key))
    }

    /// `require_active` as upstream: 0 for the sessions that are online,
    /// above 0 for the active ones, below 0 for all.
    // port: src/libsystemd/sd-login/sd-login.c sd_uid_get_sessions tested=login_differential
    pub fn uid_get_sessions(&self, uid: u32, require_active: i32) -> Result<Option<Vec<Vec<u8>>>, i32> {
        let key: &[u8] = match require_active {
            0 => b"ONLINE_SESSIONS",
            1.. => b"ACTIVE_SESSIONS",
            _ => b"SESSIONS",
        };
        login::uid_array(self.user(uid, key))
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_uid_get_seats tested=login_differential
    pub fn uid_get_seats(&self, uid: u32, require_active: i32) -> Result<Option<Vec<Vec<u8>>>, i32> {
        let key: &[u8] = match require_active {
            0 => b"ONLINE_SEATS",
            1.. => b"ACTIVE_SEATS",
            _ => b"SEATS",
        };
        login::uid_array(self.user(uid, key))
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_session_is_active tested=login_differential
    pub fn session_is_active(&self, session: Option<&[u8]>) -> Result<bool, i32> {
        login::boolean(self.session(session, b"ACTIVE"), EIO)
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_session_is_remote tested=login_differential
    pub fn session_is_remote(&self, session: Option<&[u8]>) -> Result<bool, i32> {
        login::boolean(self.session(session, b"REMOTE"), ENODATA)
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_session_get_state tested=login_differential
    pub fn session_get_state(&self, session: Option<&[u8]>) -> Result<Vec<u8>, i32> {
        login::string(self.session(session, b"STATE"), EIO)
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_session_get_uid tested=login_differential
    pub fn session_get_uid(&self, session: Option<&[u8]>) -> Result<u32, i32> {
        login::session_uid(self.session(session, b"UID"))
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_session_get_start_time tested=login_differential
    pub fn session_get_start_time(&self, session: Option<&[u8]>) -> Result<u64, i32> {
        login::session_start_time(self.session(session, b"REALTIME"))
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_session_get_vt tested=login_differential
    pub fn session_get_vt(&self, session: Option<&[u8]>) -> Result<u32, i32> {
        login::session_vt(self.session(session, b"VTNR"))
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_session_get_leader tested=login_differential
    pub fn session_get_leader(&self, session: Option<&[u8]>) -> Result<i32, i32> {
        login::session_leader(self.session(session, b"LEADER"))
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_session_get_extra_device_access tested=login_differential
    pub fn session_get_extra_device_access(&self, session: Option<&[u8]>) -> Result<Option<Vec<Vec<u8>>>, i32> {
        login::session_extra_device_access(self.session(session, b"EXTRA_DEVICE_ACCESS"))
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_session_get_username tested=login_differential
    pub fn session_get_username(&self, session: Option<&[u8]>) -> Result<Vec<u8>, i32> {
        login::string(self.session(session, b"USER"), ENODATA)
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_session_get_seat tested=login_differential
    pub fn session_get_seat(&self, session: Option<&[u8]>) -> Result<Vec<u8>, i32> {
        login::string(self.session(session, b"SEAT"), ENODATA)
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_session_get_tty tested=login_differential
    pub fn session_get_tty(&self, session: Option<&[u8]>) -> Result<Vec<u8>, i32> {
        login::string(self.session(session, b"TTY"), ENODATA)
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_session_get_service tested=login_differential
    pub fn session_get_service(&self, session: Option<&[u8]>) -> Result<Vec<u8>, i32> {
        login::string(self.session(session, b"SERVICE"), ENODATA)
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_session_get_type tested=login_differential
    pub fn session_get_type(&self, session: Option<&[u8]>) -> Result<Vec<u8>, i32> {
        login::string(self.session(session, b"TYPE"), ENODATA)
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_session_get_class tested=login_differential
    pub fn session_get_class(&self, session: Option<&[u8]>) -> Result<Vec<u8>, i32> {
        login::string(self.session(session, b"CLASS"), ENODATA)
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_session_get_desktop tested=login_differential
    pub fn session_get_desktop(&self, session: Option<&[u8]>) -> Result<Vec<u8>, i32> {
        login::string(self.session(session, b"DESKTOP"), ENODATA)
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_session_get_display tested=login_differential
    pub fn session_get_display(&self, session: Option<&[u8]>) -> Result<Vec<u8>, i32> {
        login::string(self.session(session, b"DISPLAY"), ENODATA)
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_session_get_remote_user tested=login_differential
    pub fn session_get_remote_user(&self, session: Option<&[u8]>) -> Result<Vec<u8>, i32> {
        login::string(self.session(session, b"REMOTE_USER"), ENODATA)
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_session_get_remote_host tested=login_differential
    pub fn session_get_remote_host(&self, session: Option<&[u8]>) -> Result<Vec<u8>, i32> {
        login::string(self.session(session, b"REMOTE_HOST"), ENODATA)
    }

    /// The seat's active session and its user, each only if asked for.
    // port: src/libsystemd/sd-login/sd-login.c sd_seat_get_active tested=login_differential
    pub fn seat_get_active(&self, seat: Option<&[u8]>, want_session: bool, want_uid: bool) -> Result<SeatActive, i32> {
        let name = self.seat_name(seat)?;
        let file = self.read("seats", &name);
        login::seat_active(login::lookup(&file, b"ACTIVE"), login::lookup(&file, b"ACTIVE_UID"), want_session, want_uid)
    }

    /// The seat's sessions and, if asked for, their users.
    // port: src/libsystemd/sd-login/sd-login.c sd_seat_get_sessions tested=login_differential
    pub fn seat_get_sessions(&self, seat: Option<&[u8]>, want_uids: bool) -> Result<SeatSessions, i32> {
        let name = self.seat_name(seat)?;
        let file = self.read("seats", &name);
        login::seat_sessions(login::lookup(&file, b"SESSIONS"), login::lookup(&file, b"UIDS"), want_uids)
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_seat_can_tty tested=login_differential
    pub fn seat_can_tty(&self, seat: Option<&[u8]>) -> Result<bool, i32> {
        login::boolean(self.seat(seat, b"CAN_TTY"), ENODATA)
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_seat_can_graphical tested=login_differential
    pub fn seat_can_graphical(&self, seat: Option<&[u8]>) -> Result<bool, i32> {
        login::boolean(self.seat(seat, b"CAN_GRAPHICAL"), ENODATA)
    }

    /// Always true, and the seat is not looked at.
    // port: src/libsystemd/sd-login/sd-login.c sd_seat_can_multi_session tested=login_differential
    pub fn seat_can_multi_session(&self, _seat: Option<&[u8]>) -> bool {
        true
    }

    /// A directory that does not exist has no files.
    fn list(&self, dir: &str) -> Result<Option<Vec<Vec<u8>>>, i32> {
        match self.files(dir) {
            Err(ENOENT) => Ok(None),
            r => r,
        }
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_get_seats tested=login_differential
    pub fn get_seats(&self) -> Result<Option<Vec<Vec<u8>>>, i32> {
        self.list("seats")
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_get_sessions tested=login_differential
    pub fn get_sessions(&self) -> Result<Option<Vec<Vec<u8>>>, i32> {
        self.list("sessions")
    }

    /// The users that have a file: the names in `users` that are user ids.
    // port: src/libsystemd/sd-login/sd-login.c sd_get_uids tested=login_differential
    pub fn get_uids(&self) -> Result<Option<Vec<u32>>, i32> {
        let uids: Vec<u32> =
            self.list("users")?.unwrap_or_default().iter().filter_map(|name| parse_uid(name).ok()).collect();
        Ok(if uids.is_empty() { None } else { Some(uids) })
    }

    /// The machines that have a file. `None` when the directory has no
    /// files at all; an empty list when it has none of a machine.
    // port: src/libsystemd/sd-login/sd-login.c sd_get_machine_names tested=login_differential
    pub fn get_machine_names(&self) -> Result<Option<Vec<Vec<u8>>>, i32> {
        Ok(self.list("machines")?.map(|l| l.into_iter().filter(|name| login::machine_listed(name)).collect()))
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_machine_get_class tested=login_differential
    pub fn machine_get_class(&self, machine: &[u8]) -> Result<Vec<u8>, i32> {
        let value = login::machine_class_file(machine)?.map(|name| login::lookup(&self.read("machines", &name), b"CLASS"));
        login::machine_class(value)
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_machine_get_ifindices tested=login_differential
    pub fn machine_get_ifindices(&self, machine: &[u8]) -> Result<Option<Vec<i32>>, i32> {
        let name = login::machine_file(machine)?;
        login::machine_ifindices(login::lookup(&self.read("machines", &name), b"NETIF"))
    }

    /// The `cgroup` file of a process in `/proc`, whole, or the errno
    /// value: what `cg_pid_get_path()` reads line by line.
    fn cgroup_file(&self, pid: i32) -> Result<Vec<u8>, i32> {
        let dir = login::pid_dir(pid)?;
        let path = self.proc.join(OsStr::from_bytes(&dir)).join("cgroup");
        let mut file = std::fs::File::open(path).map_err(|e| io_errno(&e))?;
        let mut contents = Vec::new();
        file.read_to_end(&mut contents).map_err(|e| io_errno(&e))?;
        Ok(contents)
    }

    /// The `cgroup` files of a process and of pid 1. A pid below zero is
    /// `EINVAL` before anything is read.
    fn cgroup_files(&self, pid: i32) -> Result<(File, File), i32> {
        login::pid_dir(pid)?;
        Ok((self.cgroup_file(pid), self.cgroup_file(1)))
    }

    /// `public`: as `sd_pid_get_session()` and the like return errors,
    /// not as the `cg_pid_get_*()` under them do.
    fn pid_string(&self, what: login::Of, pid: i32, public: bool) -> Result<Vec<u8>, i32> {
        let (own, init) = self.cgroup_files(pid)?;
        login::pid_string(what, &own, &init, public)
    }

    fn machine_name(&self, pid: i32, public: bool) -> Result<Vec<u8>, i32> {
        let unit = self.pid_string(login::Of::Unit, pid, public)?;
        let mut name = b"unit:".to_vec();
        name.extend_from_slice(&unit);
        match std::fs::read_link(self.run.join("machines").join(OsStr::from_bytes(&name))) {
            Ok(target) => Ok(target.as_os_str().as_bytes().to_vec()),
            Err(e) => Err(login::machine_link_error(io_errno(&e), public)),
        }
    }

    fn owner_uid(&self, pid: i32, public: bool) -> Result<u32, i32> {
        let (own, init) = self.cgroup_files(pid)?;
        login::pid_owner_uid(&own, &init, public)
    }

    /// The session of a process, 0 for the caller.
    // port: src/libsystemd/sd-login/sd-login.c sd_pid_get_session tested=login_differential
    pub fn pid_get_session(&self, pid: i32) -> Result<Vec<u8>, i32> {
        self.pid_string(login::Of::Session, pid, true)
    }

    /// The unit of the system manager a process is in.
    // port: src/libsystemd/sd-login/sd-login.c sd_pid_get_unit tested=login_differential
    pub fn pid_get_unit(&self, pid: i32) -> Result<Vec<u8>, i32> {
        self.pid_string(login::Of::Unit, pid, true)
    }

    /// The unit of a user manager a process is in.
    // port: src/libsystemd/sd-login/sd-login.c sd_pid_get_user_unit tested=login_differential
    pub fn pid_get_user_unit(&self, pid: i32) -> Result<Vec<u8>, i32> {
        self.pid_string(login::Of::UserUnit, pid, true)
    }

    /// The machine a process is in: what the link
    /// `machines/unit:UNIT` of its unit names.
    // port: src/libsystemd/sd-login/sd-login.c sd_pid_get_machine_name tested=login_differential
    // port: src/basic/cgroup-util.c cg_pid_get_machine_name tested=login_differential
    // port: src/basic/cgroup-util.c cg_path_get_machine_name tested=login_differential
    pub fn pid_get_machine_name(&self, pid: i32) -> Result<Vec<u8>, i32> {
        self.machine_name(pid, true)
    }

    /// The slice of the system manager a process is in.
    // port: src/libsystemd/sd-login/sd-login.c sd_pid_get_slice tested=login_differential
    pub fn pid_get_slice(&self, pid: i32) -> Result<Vec<u8>, i32> {
        self.pid_string(login::Of::Slice, pid, true)
    }

    /// The slice of a user manager a process is in.
    // port: src/libsystemd/sd-login/sd-login.c sd_pid_get_user_slice tested=login_differential
    pub fn pid_get_user_slice(&self, pid: i32) -> Result<Vec<u8>, i32> {
        self.pid_string(login::Of::UserSlice, pid, true)
    }

    /// The user whose slice a process is in.
    // port: src/libsystemd/sd-login/sd-login.c sd_pid_get_owner_uid tested=login_differential
    pub fn pid_get_owner_uid(&self, pid: i32) -> Result<u32, i32> {
        self.owner_uid(pid, true)
    }

    /// The control group of a process, `/` for the root.
    // port: src/libsystemd/sd-login/sd-login.c sd_pid_get_cgroup tested=login_differential
    pub fn pid_get_cgroup(&self, pid: i32) -> Result<Vec<u8>, i32> {
        login::pid_dir(pid)?;
        login::pid_cgroup(&self.cgroup_file(pid))
    }

    /// The control group of the unit of the system manager a process is in.
    // port: src/libsystemd/sd-login/sd-login.c sd_pid_get_unit_cgroup tested=login_differential
    pub fn pid_get_unit_cgroup(&self, pid: i32) -> Result<Vec<u8>, i32> {
        let (own, init) = self.cgroup_files(pid)?;
        login::pid_unit_cgroup(false, &own, &init)
    }

    /// The control group of the unit of a user manager a process is in.
    // port: src/libsystemd/sd-login/sd-login.c sd_pid_get_user_unit_cgroup tested=login_differential
    pub fn pid_get_user_unit_cgroup(&self, pid: i32) -> Result<Vec<u8>, i32> {
        let (own, init) = self.cgroup_files(pid)?;
        login::pid_unit_cgroup(true, &own, &init)
    }

    /// Whether `/proc` is the proc file system: `proc_mounted()` is not 0.
    // port: src/basic/stat-util.c proc_mounted partial
    fn proc_mounted(&self) -> bool {
        const PROC_SUPER_MAGIC: u64 = 0x9fa0;
        match std::fs::File::open(&self.proc) {
            Ok(dir) => !matches!(sys::fstatfs_type(&Fd::from(&OwnedFd::from(dir))), Ok(t) if t != PROC_SUPER_MAGIC),
            Err(e) => io_errno(&e) != ENOENT,
        }
    }

    /// `pidfd_get_pid()`: the process a pidfd names, from the kernel
    /// (6.13 and later) or else from the descriptor's `fdinfo`.
    // port: src/basic/pidfd-util.c pidfd_get_pid tested=login_differential
    // port: src/basic/pidfd-util.c pidfd_get_info partial
    fn pidfd_pid(&self, fd: &Fd) -> Result<i32, i32> {
        if PIDFD_GET_INFO_SUPPORTED.load(Ordering::Relaxed) {
            match sys::pidfd_info_pid(fd) {
                Err(e) if login::ioctl_not_supported(e) => PIDFD_GET_INFO_SUPPORTED.store(false, Ordering::Relaxed),
                r => return r,
            }
        }
        let path = self.proc.join("self/fdinfo").join(fd.raw().to_string());
        let file = std::fs::read(path).map_err(|e| io_errno(&e));
        let mounted = !matches!(file, Err(ENOENT)) || self.proc_mounted();
        login::fdinfo_pid(&file, mounted)
    }

    /// What `get` reads about the process of a pidfd, if the pidfd names
    /// the same process afterwards: a process id may have been given to
    /// another process while its files were read.
    fn with_pidfd<T>(&self, pidfd: i32, get: impl Fn(&Self, i32) -> Result<T, i32>) -> Result<T, i32> {
        let fd = Fd::new(pidfd).ok_or(EBADF)?;
        let pid = self.pidfd_pid(&fd)?;
        let value = get(self, pid)?;
        login::pidfd_verify(pid, &self.pidfd_pid(&fd))?;
        Ok(value)
    }

    /// `getpeerpidref()`: the process at the other end of a socket and a
    /// pidfd of it, from `SO_PEERPIDFD`, or where the kernel or the
    /// socket has none, from `SO_PEERCRED`.
    // port: src/basic/socket-util.c getpeerpidref tested=login_differential
    // port: src/basic/pidref.c pidref_set_pidfd_take tested=login_differential
    // port: src/basic/pidref.c pidref_set_pidfd_consume tested=login_differential
    // port: src/basic/pidref.c pidref_set_pid_full partial
    fn peer(&self, fd: i32) -> Result<(i32, Option<OwnedFd>), i32> {
        let fd = Fd::new(fd).ok_or(EBADF)?;
        match sys::peer_pidfd(&fd) {
            Ok(pidfd) => {
                let pid = self.pidfd_pid(&Fd::from(&pidfd))?;
                Ok((pid, Some(pidfd)))
            },
            Err(e) if !login::not_supported(e) => Err(e),
            Err(_) => {
                let pid = sys::peer_cred_pid(&fd)?;
                let Some(n) = u32::try_from(pid).ok().filter(|n| *n > 0) else {
                    return Err(ENODATA);
                };
                match sys::pidfd_open(n) {
                    Ok(pidfd) => Ok((pid, Some(pidfd))),
                    // Out of descriptors: the process id alone.
                    Err(e) if login::resource(e) => Ok((pid, None)),
                    Err(e) => Err(e),
                }
            },
        }
    }

    /// What `get` reads about the peer of a socket, checked afterwards
    /// as `pidref_verify()` does: pid 1 never goes away, and without a
    /// pidfd there is nothing to check.
    // port: src/basic/pidref.c pidref_verify partial
    fn with_peer<T>(&self, fd: i32, get: impl Fn(&Self, i32) -> Result<T, i32>) -> Result<T, i32> {
        let (pid, pidfd) = self.peer(fd)?;
        let value = get(self, pid)?;
        if pid != 1 {
            if let Some(pidfd) = &pidfd {
                login::pidfd_verify(pid, &self.pidfd_pid(&Fd::from(pidfd)))?;
            }
        }
        Ok(value)
    }

    /// The session a process is in, the process named by a pidfd.
    // port: src/libsystemd/sd-login/sd-login.c sd_pidfd_get_session tested=login_differential
    pub fn pidfd_get_session(&self, pidfd: i32) -> Result<Vec<u8>, i32> {
        self.with_pidfd(pidfd, Self::pid_get_session)
    }

    /// The unit of the system manager a process is in, the process named by a pidfd.
    // port: src/libsystemd/sd-login/sd-login.c sd_pidfd_get_unit tested=login_differential
    pub fn pidfd_get_unit(&self, pidfd: i32) -> Result<Vec<u8>, i32> {
        self.with_pidfd(pidfd, Self::pid_get_unit)
    }

    /// The unit of a user manager a process is in, the process named by a pidfd.
    // port: src/libsystemd/sd-login/sd-login.c sd_pidfd_get_user_unit tested=login_differential
    pub fn pidfd_get_user_unit(&self, pidfd: i32) -> Result<Vec<u8>, i32> {
        self.with_pidfd(pidfd, Self::pid_get_user_unit)
    }

    /// The machine a process is in, the process named by a pidfd.
    // port: src/libsystemd/sd-login/sd-login.c sd_pidfd_get_machine_name tested=login_differential
    pub fn pidfd_get_machine_name(&self, pidfd: i32) -> Result<Vec<u8>, i32> {
        self.with_pidfd(pidfd, Self::pid_get_machine_name)
    }

    /// The slice of the system manager a process is in, the process named by a pidfd.
    // port: src/libsystemd/sd-login/sd-login.c sd_pidfd_get_slice tested=login_differential
    pub fn pidfd_get_slice(&self, pidfd: i32) -> Result<Vec<u8>, i32> {
        self.with_pidfd(pidfd, Self::pid_get_slice)
    }

    /// The slice of a user manager a process is in, the process named by a pidfd.
    // port: src/libsystemd/sd-login/sd-login.c sd_pidfd_get_user_slice tested=login_differential
    pub fn pidfd_get_user_slice(&self, pidfd: i32) -> Result<Vec<u8>, i32> {
        self.with_pidfd(pidfd, Self::pid_get_user_slice)
    }

    /// The user whose slice holds a process, the process named by a pidfd.
    // port: src/libsystemd/sd-login/sd-login.c sd_pidfd_get_owner_uid tested=login_differential
    pub fn pidfd_get_owner_uid(&self, pidfd: i32) -> Result<u32, i32> {
        self.with_pidfd(pidfd, Self::pid_get_owner_uid)
    }

    /// The control group of a process, the process named by a pidfd.
    // port: src/libsystemd/sd-login/sd-login.c sd_pidfd_get_cgroup tested=login_differential
    pub fn pidfd_get_cgroup(&self, pidfd: i32) -> Result<Vec<u8>, i32> {
        self.with_pidfd(pidfd, Self::pid_get_cgroup)
    }

    /// The control group of the unit of the system manager a process is in, the process named by a pidfd.
    // port: src/libsystemd/sd-login/sd-login.c sd_pidfd_get_unit_cgroup tested=login_differential
    pub fn pidfd_get_unit_cgroup(&self, pidfd: i32) -> Result<Vec<u8>, i32> {
        self.with_pidfd(pidfd, Self::pid_get_unit_cgroup)
    }

    /// The control group of the unit of a user manager a process is in, the process named by a pidfd.
    // port: src/libsystemd/sd-login/sd-login.c sd_pidfd_get_user_unit_cgroup tested=login_differential
    pub fn pidfd_get_user_unit_cgroup(&self, pidfd: i32) -> Result<Vec<u8>, i32> {
        self.with_pidfd(pidfd, Self::pid_get_user_unit_cgroup)
    }

    /// The same for the process at the other end of a socket.
    // port: src/libsystemd/sd-login/sd-login.c sd_peer_get_session tested=login_differential
    // port: src/basic/cgroup-util.c cg_pidref_get_session tested=login_differential
    pub fn peer_get_session(&self, fd: i32) -> Result<Vec<u8>, i32> {
        self.with_peer(fd, |l, pid| l.pid_string(login::Of::Session, pid, false))
    }

    /// The same for the process at the other end of a socket.
    // port: src/libsystemd/sd-login/sd-login.c sd_peer_get_unit tested=login_differential
    // port: src/basic/cgroup-util.c cg_pidref_get_unit_full partial
    pub fn peer_get_unit(&self, fd: i32) -> Result<Vec<u8>, i32> {
        self.with_peer(fd, |l, pid| l.pid_string(login::Of::Unit, pid, false))
    }

    /// The same for the process at the other end of a socket.
    // port: src/libsystemd/sd-login/sd-login.c sd_peer_get_user_unit tested=login_differential
    // port: src/basic/cgroup-util.c cg_pidref_get_user_unit_full partial
    pub fn peer_get_user_unit(&self, fd: i32) -> Result<Vec<u8>, i32> {
        self.with_peer(fd, |l, pid| l.pid_string(login::Of::UserUnit, pid, false))
    }

    /// The same for the process at the other end of a socket.
    // port: src/libsystemd/sd-login/sd-login.c sd_peer_get_machine_name tested=login_differential
    // port: src/basic/cgroup-util.c cg_pidref_get_machine_name tested=login_differential
    pub fn peer_get_machine_name(&self, fd: i32) -> Result<Vec<u8>, i32> {
        self.with_peer(fd, |l, pid| l.machine_name(pid, false))
    }

    /// The same for the process at the other end of a socket.
    // port: src/libsystemd/sd-login/sd-login.c sd_peer_get_slice tested=login_differential
    // port: src/basic/cgroup-util.c cg_pidref_get_slice tested=login_differential
    pub fn peer_get_slice(&self, fd: i32) -> Result<Vec<u8>, i32> {
        self.with_peer(fd, |l, pid| l.pid_string(login::Of::Slice, pid, false))
    }

    /// The same for the process at the other end of a socket.
    // port: src/libsystemd/sd-login/sd-login.c sd_peer_get_user_slice tested=login_differential
    // port: src/basic/cgroup-util.c cg_pidref_get_user_slice tested=login_differential
    pub fn peer_get_user_slice(&self, fd: i32) -> Result<Vec<u8>, i32> {
        self.with_peer(fd, |l, pid| l.pid_string(login::Of::UserSlice, pid, false))
    }

    /// The same for the process at the other end of a socket.
    // port: src/libsystemd/sd-login/sd-login.c sd_peer_get_owner_uid tested=login_differential
    // port: src/basic/cgroup-util.c cg_pidref_get_owner_uid tested=login_differential
    pub fn peer_get_owner_uid(&self, fd: i32) -> Result<u32, i32> {
        self.with_peer(fd, |l, pid| l.owner_uid(pid, false))
    }

    /// The same for the process at the other end of a socket.
    // port: src/libsystemd/sd-login/sd-login.c sd_peer_get_cgroup tested=login_differential
    // port: src/basic/cgroup-util.c cg_pidref_get_path tested=login_differential
    pub fn peer_get_cgroup(&self, fd: i32) -> Result<Vec<u8>, i32> {
        self.with_peer(fd, Self::pid_get_cgroup)
    }

    /// The same for the process at the other end of a socket.
    // port: src/libsystemd/sd-login/sd-login.c sd_peer_get_unit_cgroup tested=login_differential
    // port: src/basic/cgroup-util.c cg_pidref_get_unit_path tested=login_differential
    pub fn peer_get_unit_cgroup(&self, fd: i32) -> Result<Vec<u8>, i32> {
        self.with_peer(fd, Self::pid_get_unit_cgroup)
    }

    /// The same for the process at the other end of a socket.
    // port: src/libsystemd/sd-login/sd-login.c sd_peer_get_user_unit_cgroup tested=login_differential
    // port: src/basic/cgroup-util.c cg_pidref_get_user_unit_path tested=login_differential
    pub fn peer_get_user_unit_cgroup(&self, fd: i32) -> Result<Vec<u8>, i32> {
        self.with_peer(fd, Self::pid_get_user_unit_cgroup)
    }

    /// `sd_login_monitor_new()`: an inotify descriptor that becomes
    /// readable when a file is moved into or deleted from the
    /// directories of `category` (`seat`, `session`, `uid`, `machine`),
    /// of all four for `None`. `EINVAL` for another category.
    // port: src/libsystemd/sd-login/sd-login.c sd_login_monitor_new tested=login_differential
    pub fn monitor_new(&self, category: Option<&[u8]>) -> Result<OwnedFd, i32> {
        const IN_MOVED_TO: u32 = 0x80;
        const IN_DELETE: u32 = 0x200;
        let fd = sys::inotify_new()?;
        let mut good = false;
        for (name, dir) in [("seat", "seats/"), ("session", "sessions/"), ("uid", "users/"), ("machine", "machines/")] {
            if category.is_some_and(|c| c != name.as_bytes()) {
                continue;
            }
            let path = CString::new(self.run.join(dir).into_os_string().into_vec()).map_err(|_| EINVAL)?;
            sys::inotify_watch(&fd, &path, IN_MOVED_TO | IN_DELETE)?;
            good = true;
        }
        if good { Ok(fd) } else { Err(EINVAL) }
    }
}

/// `MONITOR_TO_FD()`: the descriptor a monitor is, one less than the low
/// 32 bits of the pointer C holds.
// port: src/libsystemd/sd-login/sd-login.c MONITOR_TO_FD tested=login_differential
pub fn monitor_to_fd(m: usize) -> i32 {
    (m as u32 as i32).wrapping_sub(1)
}

/// `FD_TO_MONITOR()`.
// port: src/libsystemd/sd-login/sd-login.c FD_TO_MONITOR tested=login_differential
pub fn fd_to_monitor(fd: i32) -> usize {
    // (sd_login_monitor*) (unsigned long) (fd + 1): the int is
    // sign-extended.
    i64::from(fd.wrapping_add(1)) as usize
}

/// `flush_fd()`: reads and throws away what a descriptor has until it has
/// no more, and returns how many bytes that were, `INT_MAX` at most. It
/// waits for nothing, so it ends on a descriptor that does not block.
// port: src/basic/io-util.c flush_fd tested=login_differential
pub fn flush_fd(fd: &Fd) -> Result<i32, i32> {
    const POLLIN: i16 = 1;
    const EAGAIN: i32 = 11;
    let mut count: i32 = 0;
    loop {
        match sys::wait_for_event_fd(fd, POLLIN, 0) {
            Err(sys::EINTR) => continue,
            Err(e) => return Err(e),
            Ok(0) => return Ok(count),
            Ok(_) => {},
        }
        let n = match sys::read_discard(fd) {
            Err(sys::EINTR) => continue,
            Err(EAGAIN) => return Ok(count),
            Err(e) => return Err(e),
            Ok(0) => return Ok(count),
            Ok(n) => n,
        };
        match i32::try_from(n).ok().and_then(|n| count.checked_add(n)) {
            Some(sum) => count = sum,
            None => return Ok(i32::MAX),
        }
    }
}

// ---------------------------------------------------------------------------
// The exported functions: upstream's names and prototypes, on the files of
// this system.
// ---------------------------------------------------------------------------

/// A negative errno value. An error outside upstream's range of errno
/// values, which no port returns, is `EIO`.
pub(crate) fn errno(e: i32) -> c_int {
    if 0 < e && e < 4096 { -e } else { -EIO }
}

/// A session, seat or machine as C names it: NULL is `None`.
fn name(s: Option<&CStr>) -> Option<&[u8]> {
    s.map(CStr::to_bytes)
}

fn ret_bool(r: Result<bool, i32>) -> c_int {
    match r {
        Ok(b) => c_int::from(b),
        Err(e) => errno(e),
    }
}

/// The end of a function that returns 0 and a string from `malloc()`:
/// the string is worked out whether or not it is asked for, as upstream
/// does.
fn ret_string(r: Result<Vec<u8>, i32>, out: Option<OutCStr<'_>>) -> c_int {
    match (r, out) {
        (Err(e), _) => errno(e),
        (Ok(_), None) => 0,
        (Ok(s), Some(mut out)) => match cstr_out(&s, &mut out) {
            Ok(()) => 0,
            Err(e) => errno(e),
        },
    }
}

/// The end of a function that returns the number of strings of a list
/// and the list: `None` is upstream's `NULL` list, which counts 0.
fn ret_list(r: Result<Option<Vec<Vec<u8>>>, i32>, out: Option<OutStrv<'_>>) -> c_int {
    let list = match r {
        Ok(list) => list,
        Err(e) => return errno(e),
    };
    let Ok(n) = c_int::try_from(list.as_ref().map_or(0, Vec::len)) else {
        return errno(EOVERFLOW);
    };
    match (list, out) {
        (_, None) => n,
        (None, Some(mut out)) => {
            strv_put_null(&mut out);
            n
        },
        (Some(list), Some(mut out)) => match names_out(&list, &mut out) {
            Ok(()) => n,
            Err(e) => errno(e),
        },
    }
}

/// The same for an array of numbers.
fn ret_array<T: Copy>(r: Result<Option<Vec<T>>, i32>, out: Option<OutPtr<'_, T>>) -> c_int {
    let array = match r {
        Ok(array) => array,
        Err(e) => return errno(e),
    };
    let Ok(n) = c_int::try_from(array.as_ref().map_or(0, Vec::len)) else {
        return errno(EOVERFLOW);
    };
    match (array, out) {
        (_, None) => n,
        (None, Some(mut out)) => {
            ptr_put_null(&mut out);
            n
        },
        (Some(array), Some(mut out)) => match array_out(&array, &mut out) {
            Ok(()) => n,
            Err(e) => errno(e),
        },
    }
}

shim! {
    /// `int sd_pid_get_session(pid_t pid, char **ret_session)`
    fn sd_pid_get_session<'a>(pid: c_int, ret_session: OutStr<'a>) -> c_int {
        ret_string(Login::system().pid_get_session(pid), ret_session)
    }
}

shim! {
    /// `int sd_pid_get_unit(pid_t pid, char **ret_unit)`
    fn sd_pid_get_unit<'a>(pid: c_int, ret_unit: OutStr<'a>) -> c_int {
        ret_string(Login::system().pid_get_unit(pid), ret_unit)
    }
}

shim! {
    /// `int sd_pid_get_user_unit(pid_t pid, char **ret_unit)`
    fn sd_pid_get_user_unit<'a>(pid: c_int, ret_unit: OutStr<'a>) -> c_int {
        ret_string(Login::system().pid_get_user_unit(pid), ret_unit)
    }
}

shim! {
    /// `int sd_pid_get_machine_name(pid_t pid, char **ret_machine)`
    fn sd_pid_get_machine_name<'a>(pid: c_int, ret_machine: OutStr<'a>) -> c_int {
        ret_string(Login::system().pid_get_machine_name(pid), ret_machine)
    }
}

shim! {
    /// `int sd_pid_get_slice(pid_t pid, char **ret_slice)`
    fn sd_pid_get_slice<'a>(pid: c_int, ret_slice: OutStr<'a>) -> c_int {
        ret_string(Login::system().pid_get_slice(pid), ret_slice)
    }
}

shim! {
    /// `int sd_pid_get_user_slice(pid_t pid, char **ret_slice)`
    fn sd_pid_get_user_slice<'a>(pid: c_int, ret_slice: OutStr<'a>) -> c_int {
        ret_string(Login::system().pid_get_user_slice(pid), ret_slice)
    }
}

shim! {
    /// `int sd_pid_get_cgroup(pid_t pid, char **ret_cgroup)`
    fn sd_pid_get_cgroup<'a>(pid: c_int, ret_cgroup: OutStr<'a>) -> c_int {
        ret_string(Login::system().pid_get_cgroup(pid), ret_cgroup)
    }
}

shim! {
    /// `int sd_pid_get_unit_cgroup(pid_t pid, char **ret_cgroup)`
    fn sd_pid_get_unit_cgroup<'a>(pid: c_int, ret_cgroup: OutStr<'a>) -> c_int {
        ret_string(Login::system().pid_get_unit_cgroup(pid), ret_cgroup)
    }
}

shim! {
    /// `int sd_pid_get_user_unit_cgroup(pid_t pid, char **ret_cgroup)`
    fn sd_pid_get_user_unit_cgroup<'a>(pid: c_int, ret_cgroup: OutStr<'a>) -> c_int {
        ret_string(Login::system().pid_get_user_unit_cgroup(pid), ret_cgroup)
    }
}

shim! {
    /// `int sd_pid_get_owner_uid(pid_t pid, uid_t *ret_uid)`
    fn sd_pid_get_owner_uid<'a>(pid: c_int, ret_uid: Out<'a, c_uint>) -> c_int {
        ret_out(0, Login::system().pid_get_owner_uid(pid), ret_uid)
    }
}

shim! {
    /// `int sd_uid_get_state(uid_t uid, char **ret_state)`
    fn sd_uid_get_state<'a>(uid: c_uint, ret_state: OutStr<'a>) -> c_int {
        ret_string(Login::system().uid_get_state(uid), ret_state)
    }
}

shim! {
    /// `int sd_uid_get_display(uid_t uid, char **ret_display)`
    fn sd_uid_get_display<'a>(uid: c_uint, ret_display: OutStr<'a>) -> c_int {
        ret_string(Login::system().uid_get_display(uid), ret_display)
    }
}

shim! {
    /// `int sd_uid_get_login_time(uid_t uid, uint64_t *ret_usec)`
    fn sd_uid_get_login_time<'a>(uid: c_uint, ret_usec: Out<'a, u64>) -> c_int {
        ret_out(0, Login::system().uid_get_login_time(uid), ret_usec)
    }
}

shim! {
    /// `int sd_uid_is_on_seat(uid_t uid, int require_active, const char *seat)`
    fn sd_uid_is_on_seat<'a>(uid: c_uint, require_active: c_int, seat: OptStr<'a>) -> c_int {
        ret_bool(Login::system().uid_is_on_seat(uid, require_active != 0, name(seat)))
    }
}

shim! {
    /// `int sd_uid_get_sessions(uid_t uid, int require_active, char ***ret_sessions)`
    fn sd_uid_get_sessions<'a>(uid: c_uint, require_active: c_int, ret_sessions: OutNames<'a>) -> c_int {
        ret_list(Login::system().uid_get_sessions(uid, require_active), ret_sessions)
    }
}

shim! {
    /// `int sd_uid_get_seats(uid_t uid, int require_active, char ***ret_seats)`
    fn sd_uid_get_seats<'a>(uid: c_uint, require_active: c_int, ret_seats: OutNames<'a>) -> c_int {
        ret_list(Login::system().uid_get_seats(uid, require_active), ret_seats)
    }
}

shim! {
    /// `int sd_session_is_active(const char *session)`
    fn sd_session_is_active<'a>(session: OptStr<'a>) -> c_int {
        ret_bool(Login::system().session_is_active(name(session)))
    }
}

shim! {
    /// `int sd_session_is_remote(const char *session)`
    fn sd_session_is_remote<'a>(session: OptStr<'a>) -> c_int {
        ret_bool(Login::system().session_is_remote(name(session)))
    }
}

shim! {
    /// `int sd_session_get_extra_device_access(const char *session, char ***ret_ids)`
    fn sd_session_get_extra_device_access<'a>(session: OptStr<'a>, ret_ids: OutNames<'a>) -> c_int {
        ret_list(Login::system().session_get_extra_device_access(name(session)), ret_ids)
    }
}

shim! {
    /// `int sd_session_get_state(const char *session, char **ret_state)`
    fn sd_session_get_state<'a>(session: OptStr<'a>, ret_state: OutStr<'a>) -> c_int {
        ret_string(Login::system().session_get_state(name(session)), ret_state)
    }
}

shim! {
    /// `int sd_session_get_username(const char *session, char **ret_username)`
    fn sd_session_get_username<'a>(session: OptStr<'a>, ret_username: OutStr<'a>) -> c_int {
        ret_string(Login::system().session_get_username(name(session)), ret_username)
    }
}

shim! {
    /// `int sd_session_get_seat(const char *session, char **ret_seat)`
    fn sd_session_get_seat<'a>(session: OptStr<'a>, ret_seat: OutStr<'a>) -> c_int {
        ret_string(Login::system().session_get_seat(name(session)), ret_seat)
    }
}

shim! {
    /// `int sd_session_get_tty(const char *session, char **ret_tty)`
    fn sd_session_get_tty<'a>(session: OptStr<'a>, ret_tty: OutStr<'a>) -> c_int {
        ret_string(Login::system().session_get_tty(name(session)), ret_tty)
    }
}

shim! {
    /// `int sd_session_get_service(const char *session, char **ret_service)`
    fn sd_session_get_service<'a>(session: OptStr<'a>, ret_service: OutStr<'a>) -> c_int {
        ret_string(Login::system().session_get_service(name(session)), ret_service)
    }
}

shim! {
    /// `int sd_session_get_type(const char *session, char **ret_type)`
    fn sd_session_get_type<'a>(session: OptStr<'a>, ret_type: OutStr<'a>) -> c_int {
        ret_string(Login::system().session_get_type(name(session)), ret_type)
    }
}

shim! {
    /// `int sd_session_get_class(const char *session, char **ret_clazz)`
    fn sd_session_get_class<'a>(session: OptStr<'a>, ret_clazz: OutStr<'a>) -> c_int {
        ret_string(Login::system().session_get_class(name(session)), ret_clazz)
    }
}

shim! {
    /// `int sd_session_get_desktop(const char *session, char **ret_desktop)`
    fn sd_session_get_desktop<'a>(session: OptStr<'a>, ret_desktop: OutStr<'a>) -> c_int {
        ret_string(Login::system().session_get_desktop(name(session)), ret_desktop)
    }
}

shim! {
    /// `int sd_session_get_display(const char *session, char **ret_display)`
    fn sd_session_get_display<'a>(session: OptStr<'a>, ret_display: OutStr<'a>) -> c_int {
        ret_string(Login::system().session_get_display(name(session)), ret_display)
    }
}

shim! {
    /// `int sd_session_get_remote_user(const char *session, char **ret_remote_user)`
    fn sd_session_get_remote_user<'a>(session: OptStr<'a>, ret_remote_user: OutStr<'a>) -> c_int {
        ret_string(Login::system().session_get_remote_user(name(session)), ret_remote_user)
    }
}

shim! {
    /// `int sd_session_get_remote_host(const char *session, char **ret_remote_host)`
    fn sd_session_get_remote_host<'a>(session: OptStr<'a>, ret_remote_host: OutStr<'a>) -> c_int {
        ret_string(Login::system().session_get_remote_host(name(session)), ret_remote_host)
    }
}

shim! {
    /// `int sd_session_get_uid(const char *session, uid_t *ret_uid)`
    fn sd_session_get_uid<'a>(session: OptStr<'a>, ret_uid: Out<'a, c_uint>) -> c_int {
        ret_out(0, Login::system().session_get_uid(name(session)), ret_uid)
    }
}

shim! {
    /// `int sd_session_get_start_time(const char *session, uint64_t *ret_usec)`
    fn sd_session_get_start_time<'a>(session: OptStr<'a>, ret_usec: Out<'a, u64>) -> c_int {
        ret_out(0, Login::system().session_get_start_time(name(session)), ret_usec)
    }
}

shim! {
    /// `int sd_session_get_leader(const char *session, pid_t *ret_leader)`
    fn sd_session_get_leader<'a>(session: OptStr<'a>, ret_leader: Out<'a, c_int>) -> c_int {
        ret_out(0, Login::system().session_get_leader(name(session)), ret_leader)
    }
}

shim! {
    /// `int sd_session_get_vt(const char *session, unsigned *ret_vtnr)`
    fn sd_session_get_vt<'a>(session: OptStr<'a>, ret_vtnr: Out<'a, c_uint>) -> c_int {
        ret_out(0, Login::system().session_get_vt(name(session)), ret_vtnr)
    }
}

shim! {
    /// `int sd_seat_get_active(const char *seat, char **ret_session, uid_t *ret_uid)`
    fn sd_seat_get_active<'a>(seat: OptStr<'a>, ret_session: OutStr<'a>, ret_uid: Out<'a, c_uint>) -> c_int {
        let active = match Login::system().seat_get_active(name(seat), ret_session.is_some(), ret_uid.is_some()) {
            Ok(active) => active,
            Err(e) => return errno(e),
        };
        // What was asked for is there (login::seat_active()). The string
        // first: it is the one of the two that can fail.
        if let (Some(mut out), Some(session)) = (ret_session, active.session) {
            if let Err(e) = cstr_out(&session, &mut out) {
                return errno(e);
            }
        }
        if let (Some(mut out), Some(uid)) = (ret_uid, active.uid) {
            out_put(&mut out, uid);
        }
        0
    }
}

shim! {
    /// `int sd_seat_get_sessions(const char *seat, char ***ret_sessions, uid_t **ret_uids, unsigned *ret_n_uids)`
    fn sd_seat_get_sessions<'a>(
        seat: OptStr<'a>,
        ret_sessions: OutNames<'a>,
        ret_uids: OutArr<'a, c_uint>,
        ret_n_uids: Out<'a, c_uint>,
    ) -> c_int {
        let found = match Login::system().seat_get_sessions(name(seat), ret_uids.is_some()) {
            Ok(found) => found,
            Err(e) => return errno(e),
        };
        let n = match c_uint::try_from(found.sessions.as_ref().map_or(0, Vec::len)) {
            Ok(n) if c_int::try_from(n).is_ok() => n,
            _ => return errno(EOVERFLOW),
        };
        // Both blocks are made before anything is written, so a call that
        // fails has written nothing.
        let sessions = match found.sessions.filter(|_| ret_sessions.is_some()).map(|l| strv_copy(&l)).transpose() {
            Ok(sessions) => sessions,
            Err(e) => return errno(e),
        };
        let uids = match found.uids.map(|l| cbuf_copy(&l).ok_or(ENOMEM)).transpose() {
            Ok(uids) => uids,
            Err(e) => return errno(e),
        };
        if let Some(mut out) = ret_sessions {
            match sessions {
                Some(sessions) => strv_put(&mut out, sessions),
                None => strv_put_null(&mut out),
            }
        }
        if let Some(mut out) = ret_uids {
            match uids {
                Some(uids) => ptr_put(&mut out, uids),
                None => ptr_put_null(&mut out),
            }
        }
        if let Some(mut out) = ret_n_uids {
            out_put(&mut out, n);
        }
        c_int::try_from(n).unwrap_or(c_int::MAX)
    }
}

shim! {
    /// `int sd_seat_can_multi_session(const char *seat)`
    fn sd_seat_can_multi_session<'a>(seat: OptStr<'a>) -> c_int {
        c_int::from(Login::system().seat_can_multi_session(name(seat)))
    }
}

shim! {
    /// `int sd_seat_can_tty(const char *seat)`
    fn sd_seat_can_tty<'a>(seat: OptStr<'a>) -> c_int {
        ret_bool(Login::system().seat_can_tty(name(seat)))
    }
}

shim! {
    /// `int sd_seat_can_graphical(const char *seat)`
    fn sd_seat_can_graphical<'a>(seat: OptStr<'a>) -> c_int {
        ret_bool(Login::system().seat_can_graphical(name(seat)))
    }
}

shim! {
    /// `int sd_machine_get_class(const char *machine, char **ret_clazz)`
    fn sd_machine_get_class<'a>(machine: OptStr<'a>, ret_clazz: OutStr<'a>) -> c_int {
        ret_string(Login::system().machine_get_class(name(machine).unwrap_or_default()), ret_clazz)
    }
}

shim! {
    /// `int sd_machine_get_ifindices(const char *machine, int **ret_ifindices)`
    fn sd_machine_get_ifindices<'a>(machine: OptStr<'a>, ret_ifindices: OutArr<'a, c_int>) -> c_int {
        ret_array(Login::system().machine_get_ifindices(name(machine).unwrap_or_default()), ret_ifindices)
    }
}

shim! {
    /// `int sd_get_seats(char ***ret_seats)`
    fn sd_get_seats<'a>(ret_seats: OutNames<'a>) -> c_int {
        ret_list(Login::system().get_seats(), ret_seats)
    }
}

shim! {
    /// `int sd_get_sessions(char ***ret_sessions)`
    fn sd_get_sessions<'a>(ret_sessions: OutNames<'a>) -> c_int {
        ret_list(Login::system().get_sessions(), ret_sessions)
    }
}

shim! {
    /// `int sd_get_machine_names(char ***ret_machines)`
    fn sd_get_machine_names<'a>(ret_machines: OutNames<'a>) -> c_int {
        ret_list(Login::system().get_machine_names(), ret_machines)
    }
}

shim! {
    /// `int sd_get_uids(uid_t **ret_users)`
    fn sd_get_uids<'a>(ret_users: OutArr<'a, c_uint>) -> c_int {
        ret_array(Login::system().get_uids(), ret_users)
    }
}

shim! {
    /// `int sd_pidfd_get_session(int pidfd, char **ret)`
    fn sd_pidfd_get_session<'a>(pidfd: c_int, ret: OutStr<'a>) -> c_int {
        ret_string(Login::system().pidfd_get_session(pidfd), ret)
    }
}

shim! {
    /// `int sd_pidfd_get_unit(int pidfd, char **ret)`
    fn sd_pidfd_get_unit<'a>(pidfd: c_int, ret: OutStr<'a>) -> c_int {
        ret_string(Login::system().pidfd_get_unit(pidfd), ret)
    }
}

shim! {
    /// `int sd_pidfd_get_user_unit(int pidfd, char **ret)`
    fn sd_pidfd_get_user_unit<'a>(pidfd: c_int, ret: OutStr<'a>) -> c_int {
        ret_string(Login::system().pidfd_get_user_unit(pidfd), ret)
    }
}

shim! {
    /// `int sd_pidfd_get_machine_name(int pidfd, char **ret)`
    fn sd_pidfd_get_machine_name<'a>(pidfd: c_int, ret: OutStr<'a>) -> c_int {
        ret_string(Login::system().pidfd_get_machine_name(pidfd), ret)
    }
}

shim! {
    /// `int sd_pidfd_get_slice(int pidfd, char **ret)`
    fn sd_pidfd_get_slice<'a>(pidfd: c_int, ret: OutStr<'a>) -> c_int {
        ret_string(Login::system().pidfd_get_slice(pidfd), ret)
    }
}

shim! {
    /// `int sd_pidfd_get_user_slice(int pidfd, char **ret)`
    fn sd_pidfd_get_user_slice<'a>(pidfd: c_int, ret: OutStr<'a>) -> c_int {
        ret_string(Login::system().pidfd_get_user_slice(pidfd), ret)
    }
}

shim! {
    /// `int sd_pidfd_get_owner_uid(int pidfd, uid_t *ret_uid)`
    fn sd_pidfd_get_owner_uid<'a>(pidfd: c_int, ret_uid: Out<'a, c_uint>) -> c_int {
        ret_out(0, Login::system().pidfd_get_owner_uid(pidfd), ret_uid)
    }
}

shim! {
    /// `int sd_pidfd_get_cgroup(int pidfd, char **ret)`
    fn sd_pidfd_get_cgroup<'a>(pidfd: c_int, ret: OutStr<'a>) -> c_int {
        ret_string(Login::system().pidfd_get_cgroup(pidfd), ret)
    }
}

shim! {
    /// `int sd_pidfd_get_unit_cgroup(int pidfd, char **ret)`
    fn sd_pidfd_get_unit_cgroup<'a>(pidfd: c_int, ret: OutStr<'a>) -> c_int {
        ret_string(Login::system().pidfd_get_unit_cgroup(pidfd), ret)
    }
}

shim! {
    /// `int sd_pidfd_get_user_unit_cgroup(int pidfd, char **ret)`
    fn sd_pidfd_get_user_unit_cgroup<'a>(pidfd: c_int, ret: OutStr<'a>) -> c_int {
        ret_string(Login::system().pidfd_get_user_unit_cgroup(pidfd), ret)
    }
}

shim! {
    /// `int sd_peer_get_session(int fd, char **ret)`
    fn sd_peer_get_session<'a>(fd: c_int, ret: OutStr<'a>) -> c_int {
        ret_string(Login::system().peer_get_session(fd), ret)
    }
}

shim! {
    /// `int sd_peer_get_unit(int fd, char **ret)`
    fn sd_peer_get_unit<'a>(fd: c_int, ret: OutStr<'a>) -> c_int {
        ret_string(Login::system().peer_get_unit(fd), ret)
    }
}

shim! {
    /// `int sd_peer_get_user_unit(int fd, char **ret)`
    fn sd_peer_get_user_unit<'a>(fd: c_int, ret: OutStr<'a>) -> c_int {
        ret_string(Login::system().peer_get_user_unit(fd), ret)
    }
}

shim! {
    /// `int sd_peer_get_machine_name(int fd, char **ret)`
    fn sd_peer_get_machine_name<'a>(fd: c_int, ret: OutStr<'a>) -> c_int {
        ret_string(Login::system().peer_get_machine_name(fd), ret)
    }
}

shim! {
    /// `int sd_peer_get_slice(int fd, char **ret)`
    fn sd_peer_get_slice<'a>(fd: c_int, ret: OutStr<'a>) -> c_int {
        ret_string(Login::system().peer_get_slice(fd), ret)
    }
}

shim! {
    /// `int sd_peer_get_user_slice(int fd, char **ret)`
    fn sd_peer_get_user_slice<'a>(fd: c_int, ret: OutStr<'a>) -> c_int {
        ret_string(Login::system().peer_get_user_slice(fd), ret)
    }
}

shim! {
    /// `int sd_peer_get_owner_uid(int fd, uid_t *ret_uid)`
    fn sd_peer_get_owner_uid<'a>(fd: c_int, ret_uid: Out<'a, c_uint>) -> c_int {
        ret_out(0, Login::system().peer_get_owner_uid(fd), ret_uid)
    }
}

shim! {
    /// `int sd_peer_get_cgroup(int fd, char **ret)`
    fn sd_peer_get_cgroup<'a>(fd: c_int, ret: OutStr<'a>) -> c_int {
        ret_string(Login::system().peer_get_cgroup(fd), ret)
    }
}

shim! {
    /// `int sd_peer_get_unit_cgroup(int fd, char **ret)`
    fn sd_peer_get_unit_cgroup<'a>(fd: c_int, ret: OutStr<'a>) -> c_int {
        ret_string(Login::system().peer_get_unit_cgroup(fd), ret)
    }
}

shim! {
    /// `int sd_peer_get_user_unit_cgroup(int fd, char **ret)`
    fn sd_peer_get_user_unit_cgroup<'a>(fd: c_int, ret: OutStr<'a>) -> c_int {
        ret_string(Login::system().peer_get_user_unit_cgroup(fd), ret)
    }
}

shim! {
    /// `int sd_login_monitor_new(const char *category, sd_login_monitor **ret)`
    fn sd_login_monitor_new<'a>(category: OptStr<'a>, ret: Out<'a, usize>) -> c_int {
        let Some(mut ret) = ret else {
            return errno(EINVAL);
        };
        match Login::system().monitor_new(name(category)) {
            Ok(fd) => {
                out_put(&mut ret, fd_to_monitor(sys::fd_release(fd)));
                0
            },
            Err(e) => errno(e),
        }
    }
}

shim! {
    /// `sd_login_monitor* sd_login_monitor_unref(sd_login_monitor *m)`:
    /// always NULL, returned as the pointer-sized zero it is.
    // port: src/libsystemd/sd-login/sd-login.c sd_login_monitor_unref tested=login_differential
    fn sd_login_monitor_unref<'a>(m: OwnedHandle) -> usize {
        if let Some(fd) = m {
            sys::fd_close(fd);
        }
        0
    }
}

shim! {
    /// `int sd_login_monitor_flush(sd_login_monitor *m)`
    // port: src/libsystemd/sd-login/sd-login.c sd_login_monitor_flush tested=login_differential
    fn sd_login_monitor_flush<'a>(m: Handle) -> c_int {
        if m == 0 {
            return errno(EINVAL);
        }
        // poll() skips a negative descriptor, so there is nothing to read
        // from one.
        let Some(fd) = Fd::new(monitor_to_fd(m)) else {
            return 0;
        };
        match flush_fd(&fd) {
            Ok(_) => 0,
            Err(e) => errno(e),
        }
    }
}

shim! {
    /// `int sd_login_monitor_get_fd(sd_login_monitor *m)`
    // port: src/libsystemd/sd-login/sd-login.c sd_login_monitor_get_fd tested=login_differential
    fn sd_login_monitor_get_fd<'a>(m: Handle) -> c_int {
        if m == 0 {
            return errno(EINVAL);
        }
        monitor_to_fd(m)
    }
}

shim! {
    /// `int sd_login_monitor_get_events(sd_login_monitor *m)`: `POLLIN`.
    // port: src/libsystemd/sd-login/sd-login.c sd_login_monitor_get_events tested=login_differential
    fn sd_login_monitor_get_events<'a>(m: Handle) -> c_int {
        if m == 0 {
            return errno(EINVAL);
        }
        1
    }
}

shim! {
    /// `int sd_login_monitor_get_timeout(sd_login_monitor *m, uint64_t *ret_timeout_usec)`:
    /// no timeout, `UINT64_MAX`.
    // port: src/libsystemd/sd-login/sd-login.c sd_login_monitor_get_timeout tested=login_differential
    fn sd_login_monitor_get_timeout<'a>(m: Handle, ret_timeout_usec: Out<'a, u64>) -> c_int {
        let (true, Some(mut ret)) = (m != 0, ret_timeout_usec) else {
            return errno(EINVAL);
        };
        out_put(&mut ret, u64::MAX);
        0
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::{Error, ErrorKind};

    #[test]
    fn errors_of_std() {
        assert_eq!(io_errno(&Error::from_raw_os_error(ENOENT)), ENOENT);
        assert_eq!(io_errno(&Error::from(ErrorKind::OutOfMemory)), ENOMEM);
        assert_eq!(io_errno(&Error::from(ErrorKind::InvalidData)), EIO);
    }
}
