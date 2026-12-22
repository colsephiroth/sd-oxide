// SPDX-License-Identifier: LGPL-2.1-or-later
//! The functions of systemd v263's `src/libsystemd/sd-login/sd-login.c`
//! that read the files logind and machined keep under `/run/systemd`, for
//! a user, session, seat or machine that the caller names, and those that
//! read the control group of a process from `/proc` (`sd_pid_get_*()`):
//! forty-five of the seventy-one sd-login functions `libsystemd.sym`
//! lists.
//!
//! They are methods of [`Login`], which knows the directories to read,
//! and are not exported from the library yet, so each is `partial` in the
//! port map. What is missing for that is the C functions' result
//! pointers and the counts they return as `int`: here a function returns
//! the value or the list itself, with `None` where upstream returns a
//! `NULL` list.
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
//! - how large a file may be depends upstream on what `malloc()` makes of
//!   an allocation of 64 MiB: `E2BIG` starts here where it does with glibc
//!   and pages of 4 KiB, a little under 4 KiB above 64 MiB.

use crate::login::{self, SeatActive, SeatSessions, EIO, ENODATA, ENOENT};
use sd_unit_file::parse::parse_uid;
use std::ffi::OsStr;
use std::io::Read;
use std::os::unix::ffi::OsStrExt;
use std::path::PathBuf;

/// The size from which a file is `E2BIG`. `read_full_stream_full()`
/// allocates `READ_FULL_BYTES_MAX` and two bytes, which is 64 MiB and one,
/// and then fills what `malloc()` gave it but for one byte. It fails when
/// that is full, not when `READ_FULL_BYTES_MAX` is reached. glibc rounds
/// the allocation up to whole pages and keeps 16 bytes of them.
const TOO_BIG: u64 = 64 * 1024 * 1024 + 4096 - 16 - 1;
const E2BIG: i32 = 7;

/// A file, whole, or the errno value of reading it.
type File = Result<Vec<u8>, i32>;

/// A key of a file: see [`login::lookup`].
type Value = Result<Option<Vec<u8>>, i32>;

fn io_errno(e: &std::io::Error) -> i32 {
    match e.raw_os_error() {
        Some(e) if 0 < e && e < 4096 => e,
        _ => EIO,
    }
}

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

    /// `read_full_file()`: the contents of `DIR/NAME` or the errno value.
    // port: src/basic/fileio.c read_full_file_full partial
    // port: src/basic/fileio.c read_full_stream_full partial
    fn read(&self, dir: &str, name: &[u8]) -> Result<Vec<u8>, i32> {
        // path_join(): the name follows the directory and a slash as it is,
        // also one that starts with a slash.
        let mut path = self.run.join(dir).into_os_string();
        path.push("/");
        path.push(OsStr::from_bytes(name));
        let file = std::fs::File::open(path).map_err(|e| io_errno(&e))?;
        let mut contents = Vec::new();
        file.take(TOO_BIG).read_to_end(&mut contents).map_err(|e| io_errno(&e))?;
        if contents.len() as u64 == TOO_BIG {
            return Err(E2BIG);
        }
        Ok(contents)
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

    // port: src/libsystemd/sd-login/sd-login.c sd_uid_get_state partial
    pub fn uid_get_state(&self, uid: u32) -> Result<Vec<u8>, i32> {
        let name = login::uid_file(uid)?;
        login::uid_state(login::lookup(&self.read("users", &name), b"STATE"))
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_uid_get_display partial
    pub fn uid_get_display(&self, uid: u32) -> Result<Vec<u8>, i32> {
        let name = login::uid_file(uid)?;
        login::uid_display(login::lookup(&self.read("users", &name), b"DISPLAY"))
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_uid_get_login_time partial
    pub fn uid_get_login_time(&self, uid: u32) -> Result<u64, i32> {
        let name = login::uid_file(uid)?;
        let file = self.read("users", &name);
        login::uid_login_time(login::lookup(&file, b"STATE"), login::lookup(&file, b"REALTIME"))
    }

    /// Whether the user has a session on the seat; with `require_active`,
    /// whether the user's session is the active one there.
    // port: src/libsystemd/sd-login/sd-login.c sd_uid_is_on_seat partial
    pub fn uid_is_on_seat(&self, uid: u32, require_active: bool, seat: Option<&[u8]>) -> Result<bool, i32> {
        login::uid_file(uid)?;
        let name = self.seat_name(seat)?;
        let key: &[u8] = if require_active { b"ACTIVE_UID" } else { b"UIDS" };
        login::uid_on_seat(uid, login::lookup(&self.read("seats", &name), key))
    }

    /// `require_active` as upstream: 0 for the sessions that are online,
    /// above 0 for the active ones, below 0 for all.
    // port: src/libsystemd/sd-login/sd-login.c sd_uid_get_sessions partial
    pub fn uid_get_sessions(&self, uid: u32, require_active: i32) -> Result<Option<Vec<Vec<u8>>>, i32> {
        let key: &[u8] = match require_active {
            0 => b"ONLINE_SESSIONS",
            1.. => b"ACTIVE_SESSIONS",
            _ => b"SESSIONS",
        };
        login::uid_array(self.user(uid, key))
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_uid_get_seats partial
    pub fn uid_get_seats(&self, uid: u32, require_active: i32) -> Result<Option<Vec<Vec<u8>>>, i32> {
        let key: &[u8] = match require_active {
            0 => b"ONLINE_SEATS",
            1.. => b"ACTIVE_SEATS",
            _ => b"SEATS",
        };
        login::uid_array(self.user(uid, key))
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_session_is_active partial
    pub fn session_is_active(&self, session: Option<&[u8]>) -> Result<bool, i32> {
        login::boolean(self.session(session, b"ACTIVE"), EIO)
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_session_is_remote partial
    pub fn session_is_remote(&self, session: Option<&[u8]>) -> Result<bool, i32> {
        login::boolean(self.session(session, b"REMOTE"), ENODATA)
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_session_get_state partial
    pub fn session_get_state(&self, session: Option<&[u8]>) -> Result<Vec<u8>, i32> {
        login::string(self.session(session, b"STATE"), EIO)
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_session_get_uid partial
    pub fn session_get_uid(&self, session: Option<&[u8]>) -> Result<u32, i32> {
        login::session_uid(self.session(session, b"UID"))
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_session_get_start_time partial
    pub fn session_get_start_time(&self, session: Option<&[u8]>) -> Result<u64, i32> {
        login::session_start_time(self.session(session, b"REALTIME"))
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_session_get_vt partial
    pub fn session_get_vt(&self, session: Option<&[u8]>) -> Result<u32, i32> {
        login::session_vt(self.session(session, b"VTNR"))
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_session_get_leader partial
    pub fn session_get_leader(&self, session: Option<&[u8]>) -> Result<i32, i32> {
        login::session_leader(self.session(session, b"LEADER"))
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_session_get_extra_device_access partial
    pub fn session_get_extra_device_access(&self, session: Option<&[u8]>) -> Result<Option<Vec<Vec<u8>>>, i32> {
        login::session_extra_device_access(self.session(session, b"EXTRA_DEVICE_ACCESS"))
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_session_get_username partial
    pub fn session_get_username(&self, session: Option<&[u8]>) -> Result<Vec<u8>, i32> {
        login::string(self.session(session, b"USER"), ENODATA)
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_session_get_seat partial
    pub fn session_get_seat(&self, session: Option<&[u8]>) -> Result<Vec<u8>, i32> {
        login::string(self.session(session, b"SEAT"), ENODATA)
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_session_get_tty partial
    pub fn session_get_tty(&self, session: Option<&[u8]>) -> Result<Vec<u8>, i32> {
        login::string(self.session(session, b"TTY"), ENODATA)
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_session_get_service partial
    pub fn session_get_service(&self, session: Option<&[u8]>) -> Result<Vec<u8>, i32> {
        login::string(self.session(session, b"SERVICE"), ENODATA)
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_session_get_type partial
    pub fn session_get_type(&self, session: Option<&[u8]>) -> Result<Vec<u8>, i32> {
        login::string(self.session(session, b"TYPE"), ENODATA)
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_session_get_class partial
    pub fn session_get_class(&self, session: Option<&[u8]>) -> Result<Vec<u8>, i32> {
        login::string(self.session(session, b"CLASS"), ENODATA)
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_session_get_desktop partial
    pub fn session_get_desktop(&self, session: Option<&[u8]>) -> Result<Vec<u8>, i32> {
        login::string(self.session(session, b"DESKTOP"), ENODATA)
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_session_get_display partial
    pub fn session_get_display(&self, session: Option<&[u8]>) -> Result<Vec<u8>, i32> {
        login::string(self.session(session, b"DISPLAY"), ENODATA)
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_session_get_remote_user partial
    pub fn session_get_remote_user(&self, session: Option<&[u8]>) -> Result<Vec<u8>, i32> {
        login::string(self.session(session, b"REMOTE_USER"), ENODATA)
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_session_get_remote_host partial
    pub fn session_get_remote_host(&self, session: Option<&[u8]>) -> Result<Vec<u8>, i32> {
        login::string(self.session(session, b"REMOTE_HOST"), ENODATA)
    }

    /// The seat's active session and its user, each only if asked for.
    // port: src/libsystemd/sd-login/sd-login.c sd_seat_get_active partial
    pub fn seat_get_active(&self, seat: Option<&[u8]>, want_session: bool, want_uid: bool) -> Result<SeatActive, i32> {
        let name = self.seat_name(seat)?;
        let file = self.read("seats", &name);
        login::seat_active(login::lookup(&file, b"ACTIVE"), login::lookup(&file, b"ACTIVE_UID"), want_session, want_uid)
    }

    /// The seat's sessions and, if asked for, their users.
    // port: src/libsystemd/sd-login/sd-login.c sd_seat_get_sessions partial
    pub fn seat_get_sessions(&self, seat: Option<&[u8]>, want_uids: bool) -> Result<SeatSessions, i32> {
        let name = self.seat_name(seat)?;
        let file = self.read("seats", &name);
        login::seat_sessions(login::lookup(&file, b"SESSIONS"), login::lookup(&file, b"UIDS"), want_uids)
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_seat_can_tty partial
    pub fn seat_can_tty(&self, seat: Option<&[u8]>) -> Result<bool, i32> {
        login::boolean(self.seat(seat, b"CAN_TTY"), ENODATA)
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_seat_can_graphical partial
    pub fn seat_can_graphical(&self, seat: Option<&[u8]>) -> Result<bool, i32> {
        login::boolean(self.seat(seat, b"CAN_GRAPHICAL"), ENODATA)
    }

    /// Always true, and the seat is not looked at.
    // port: src/libsystemd/sd-login/sd-login.c sd_seat_can_multi_session partial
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

    // port: src/libsystemd/sd-login/sd-login.c sd_get_seats partial
    pub fn get_seats(&self) -> Result<Option<Vec<Vec<u8>>>, i32> {
        self.list("seats")
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_get_sessions partial
    pub fn get_sessions(&self) -> Result<Option<Vec<Vec<u8>>>, i32> {
        self.list("sessions")
    }

    /// The users that have a file: the names in `users` that are user ids.
    // port: src/libsystemd/sd-login/sd-login.c sd_get_uids partial
    pub fn get_uids(&self) -> Result<Option<Vec<u32>>, i32> {
        let uids: Vec<u32> =
            self.list("users")?.unwrap_or_default().iter().filter_map(|name| parse_uid(name).ok()).collect();
        Ok(if uids.is_empty() { None } else { Some(uids) })
    }

    /// The machines that have a file. `None` when the directory has no
    /// files at all; an empty list when it has none of a machine.
    // port: src/libsystemd/sd-login/sd-login.c sd_get_machine_names partial
    pub fn get_machine_names(&self) -> Result<Option<Vec<Vec<u8>>>, i32> {
        Ok(self.list("machines")?.map(|l| l.into_iter().filter(|name| login::machine_listed(name)).collect()))
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_machine_get_class partial
    pub fn machine_get_class(&self, machine: &[u8]) -> Result<Vec<u8>, i32> {
        let value = login::machine_class_file(machine)?.map(|name| login::lookup(&self.read("machines", &name), b"CLASS"));
        login::machine_class(value)
    }

    // port: src/libsystemd/sd-login/sd-login.c sd_machine_get_ifindices partial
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

    fn pid_string(&self, what: login::Of, pid: i32) -> Result<Vec<u8>, i32> {
        let (own, init) = self.cgroup_files(pid)?;
        login::pid_string(what, &own, &init)
    }

    /// The session of a process, 0 for the caller.
    // port: src/libsystemd/sd-login/sd-login.c sd_pid_get_session partial
    pub fn pid_get_session(&self, pid: i32) -> Result<Vec<u8>, i32> {
        self.pid_string(login::Of::Session, pid)
    }

    /// The unit of the system manager a process is in.
    // port: src/libsystemd/sd-login/sd-login.c sd_pid_get_unit partial
    pub fn pid_get_unit(&self, pid: i32) -> Result<Vec<u8>, i32> {
        self.pid_string(login::Of::Unit, pid)
    }

    /// The unit of a user manager a process is in.
    // port: src/libsystemd/sd-login/sd-login.c sd_pid_get_user_unit partial
    pub fn pid_get_user_unit(&self, pid: i32) -> Result<Vec<u8>, i32> {
        self.pid_string(login::Of::UserUnit, pid)
    }

    /// The machine a process is in: what the link
    /// `machines/unit:UNIT` of its unit names.
    // port: src/libsystemd/sd-login/sd-login.c sd_pid_get_machine_name partial
    // port: src/basic/cgroup-util.c cg_pid_get_machine_name tested=login_differential
    // port: src/basic/cgroup-util.c cg_path_get_machine_name tested=login_differential
    pub fn pid_get_machine_name(&self, pid: i32) -> Result<Vec<u8>, i32> {
        let unit = self.pid_string(login::Of::Unit, pid)?;
        let mut name = b"unit:".to_vec();
        name.extend_from_slice(&unit);
        match std::fs::read_link(self.run.join("machines").join(OsStr::from_bytes(&name))) {
            Ok(target) => Ok(target.as_os_str().as_bytes().to_vec()),
            Err(e) => Err(login::machine_link_error(io_errno(&e))),
        }
    }

    /// The slice of the system manager a process is in.
    // port: src/libsystemd/sd-login/sd-login.c sd_pid_get_slice partial
    pub fn pid_get_slice(&self, pid: i32) -> Result<Vec<u8>, i32> {
        self.pid_string(login::Of::Slice, pid)
    }

    /// The slice of a user manager a process is in.
    // port: src/libsystemd/sd-login/sd-login.c sd_pid_get_user_slice partial
    pub fn pid_get_user_slice(&self, pid: i32) -> Result<Vec<u8>, i32> {
        self.pid_string(login::Of::UserSlice, pid)
    }

    /// The user whose slice a process is in.
    // port: src/libsystemd/sd-login/sd-login.c sd_pid_get_owner_uid partial
    pub fn pid_get_owner_uid(&self, pid: i32) -> Result<u32, i32> {
        let (own, init) = self.cgroup_files(pid)?;
        login::pid_owner_uid(&own, &init)
    }

    /// The control group of a process, `/` for the root.
    // port: src/libsystemd/sd-login/sd-login.c sd_pid_get_cgroup partial
    pub fn pid_get_cgroup(&self, pid: i32) -> Result<Vec<u8>, i32> {
        login::pid_dir(pid)?;
        login::pid_cgroup(&self.cgroup_file(pid))
    }

    /// The control group of the unit of the system manager a process is in.
    // port: src/libsystemd/sd-login/sd-login.c sd_pid_get_unit_cgroup partial
    pub fn pid_get_unit_cgroup(&self, pid: i32) -> Result<Vec<u8>, i32> {
        let (own, init) = self.cgroup_files(pid)?;
        login::pid_unit_cgroup(false, &own, &init)
    }

    /// The control group of the unit of a user manager a process is in.
    // port: src/libsystemd/sd-login/sd-login.c sd_pid_get_user_unit_cgroup partial
    pub fn pid_get_user_unit_cgroup(&self, pid: i32) -> Result<Vec<u8>, i32> {
        let (own, init) = self.cgroup_files(pid)?;
        login::pid_unit_cgroup(true, &own, &init)
    }
}
