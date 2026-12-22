// SPDX-License-Identifier: LGPL-2.1-or-later
// Derived from time/tzset.c and time/tzfile.c of the GNU C Library:
// Copyright (C) 1991-2024 Free Software Foundation, Inc.
//! The C library's time zone state of one process: which zone `tzset()`
//! loaded, and what `localtime_r()` and `mktime()` remember between
//! calls.
//!
//! The computing is in [`sd_verified::tz`], a port of glibc 2.39. This
//! module is the part that looks at the environment and opens files,
//! `tzset_internal()` of `time/tzset.c` and the head of `__tzfile_read()`
//! of `time/tzfile.c`:
//!
//! - `TZ` unset is `/etc/localtime`, `TZ=` is `Universal`, a leading `:`
//!   is dropped;
//! - the value names a zone file, below `$TZDIR` or
//!   `/usr/share/zoneinfo` unless it starts with `/`; a file that cannot
//!   be read or is not a zone file makes the value a POSIX `TZ` string;
//! - a string that names daylight saving time without a rule takes the
//!   transitions of the file `posixrules`;
//! - a `tzset()` with the value of the last one changes nothing, and a
//!   file with the device, inode and modification time of the one that is
//!   loaded is not read again. Neither resets `tzname[]`, which
//!   `localtime_r()` has been changing.
//!
//! When it looks: `tzset()` compares the value of `TZ`, and only while
//! `TZ` is unset does it look at the file, `/etc/localtime`, again each
//! time. `mktime()` starts with `tzset()`; `localtime_r()`, `gmtime_r()`
//! and `timegm()` do not look again once a zone is loaded. So a process
//! without `TZ` whose `/etc/localtime` changes is in the old zone up to its
//! next `mktime()` or `tzset()` and in the new one after it, and with `TZ`
//! set to a name it stays with the file it read. [`Clock`] does the same,
//! call by call. It is a [`CTime`], and the verified code of
//! [`crate::calendar`] and [`crate::timestamp`] makes its calls through
//! that, where upstream makes them. Upstream's manager watches the file
//! and calls `tzset()` when it changes (`manager_dispatch_timezone_change()`
//! of `src/core/manager.c`), so that no old fields are left to start from;
//! a manager that keeps a `Clock` calls [`Clock::tzset`] there.
//!
//! Not ported: the restrictions of a setuid program
//! (`__libc_enable_secure`).
#![forbid(unsafe_code)]

use std::fs::File;
use std::io::Read;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::MetadataExt;
use std::path::PathBuf;

use sd_verified::civil::Tm;
use sd_verified::tz::{self, CTime, LocalTm, Tz, Undefined};

/// `TZDEFAULT`
const TZDEFAULT: &[u8] = b"/etc/localtime";
/// `TZDIR`
const TZDIR: &[u8] = b"/usr/share/zoneinfo";
/// `TZDEFRULES`
const TZDEFRULES: &[u8] = b"posixrules";

/// The time zone state of a process.
#[derive(Clone, Debug)]
pub struct Clock {
    /// What glibc's functions compute with.
    pub tz: Tz,
    /// `$TZ` as the process has it now.
    env: Option<Vec<u8>>,
    /// `$TZDIR`
    tzdir: Option<Vec<u8>>,
    /// The file of the local zone, `/etc/localtime` but in tests.
    default_file: Vec<u8>,
    /// `old_tz`
    old_tz: Option<Vec<u8>>,
    /// `tzfile_dev`, `tzfile_ino`, `tzfile_mtime`
    file_key: Option<(u64, u64, i64)>,
    /// `is_initialized` of `tzset_internal()`
    initialized: bool,
    /// A [`Tz::unsupported`] that a `tzset()` has put an end to since
    /// [`Clock::watch`].
    seen: Option<Undefined>,
}

impl Clock {
    /// The state of a process that starts with these values of `TZ` and
    /// `TZDIR`. As in C, the zone is loaded by the first call that needs
    /// it.
    pub fn new(tz: Option<&[u8]>, tzdir: Option<&[u8]>) -> Clock {
        Clock::with_default_file(tz, tzdir, TZDEFAULT)
    }

    /// [`Clock::new`] for a system whose local time zone is in the file
    /// `default_file` (an absolute path) and not in `/etc/localtime`, for
    /// tests, which cannot change the latter.
    pub fn with_default_file(tz: Option<&[u8]>, tzdir: Option<&[u8]>, default_file: &[u8]) -> Clock {
        Clock {
            tz: tz::tz_new(),
            env: tz.map(<[u8]>::to_vec),
            tzdir: tzdir.map(<[u8]>::to_vec),
            default_file: default_file.to_vec(),
            old_tz: None,
            file_key: None,
            initialized: false,
            seen: None,
        }
    }

    /// From here on [`Clock::unsupported`] tells of what comes, and of the
    /// state the zone in use is in now.
    pub fn watch(&mut self) {
        self.seen = None;
    }

    /// Why an answer since [`Clock::watch`] may not be glibc's: one of the
    /// calls since met a state in which glibc's behaviour is undefined.
    pub fn unsupported(&self) -> Option<Undefined> {
        self.seen.or(self.tz.unsupported)
    }

    /// The state of this process: `TZ` and `TZDIR` from its environment.
    pub fn from_env() -> Clock {
        let get = |k: &str| std::env::var_os(k).map(|v| v.as_bytes().to_vec());
        Clock::new(get("TZ").as_deref(), get("TZDIR").as_deref())
    }

    /// `$TZ`
    pub fn env(&self) -> Option<&[u8]> {
        self.env.as_deref()
    }

    /// `setenv("TZ", tz)` (`unsetenv()` for `None`) alone: the zone in use
    /// stays until something calls `tzset()`, which `mktime()` does.
    pub fn setenv(&mut self, tz: Option<&[u8]>) {
        self.env = tz.map(<[u8]>::to_vec);
    }

    /// `setenv("TZ", tz)` (`unsetenv()` for `None`) followed by `tzset()`.
    pub fn setenv_tzset(&mut self, tz: Option<&[u8]>) {
        self.env = tz.map(<[u8]>::to_vec);
        self.tzset();
    }

    /// `get_tzname()` of `src/basic/time-util.c`: a name of the local time
    /// zone, `None` for an empty one.
    // port: src/basic/time-util.c get_tzname tested=time_differential
    pub fn tzname(&self, dst: bool) -> Option<&[u8]> {
        let n = if dst && !self.tz.tzname1.is_empty() { &self.tz.tzname1 } else { &self.tz.tzname0 };
        if n.is_empty() {
            None
        } else {
            Some(n)
        }
    }

    /// `tzset()`, then both names as `get_tzname()` gives them: what
    /// upstream's parsers compare the last word of a time with.
    pub fn local_zone(&mut self) -> crate::calendar::LocalZone {
        self.tzset();
        crate::calendar::LocalZone {
            std: self.tzname(false).map(<[u8]>::to_vec),
            dst: self.tzname(true).map(<[u8]>::to_vec),
        }
    }

    /// `mktime()`: `tzset()`, then [`tz::mktime`]. The first changes
    /// something where `TZ` has another value than at the last `tzset()`,
    /// where `TZ` is unset and `/etc/localtime` is another file than then,
    /// and where `TZ` is a string that names daylight saving time without
    /// a rule ([`Tz::default_names`]): that one is set up again by every
    /// `tzset()`, and not the same way twice, because the transitions of
    /// `posixrules` are moved by the difference to the offsets of the time
    /// before.
    pub fn mktime(&mut self, tm: &Tm) -> Option<(i64, LocalTm)> {
        self.tzset();
        tz::mktime(&mut self.tz, tm)
    }

    /// `localtime_r()`
    pub fn localtime(&mut self, t: i64) -> Option<LocalTm> {
        tz::localtime(self.state(), t)
    }

    /// `gmtime_r()`
    pub fn gmtime(&mut self, t: i64) -> Option<LocalTm> {
        tz::gmtime(self.state(), t)
    }

    /// `timegm()`
    pub fn timegm(&mut self, tm: &Tm) -> Option<(i64, LocalTm)> {
        tz::timegm(self.state(), tm)
    }

    /// The state for the functions of [`sd_verified::tz`], with the zone
    /// loaded: `tzset_internal (0)`, which every one of them but
    /// `mktime()` starts with.
    pub fn state(&mut self) -> &mut Tz {
        if !self.initialized {
            self.tzset_internal();
        }
        &mut self.tz
    }

    /// `tzset()`
    pub fn tzset(&mut self) {
        self.tzset_internal();
        if !self.tz.use_tzfile {
            self.tz.tzname0 = self.tz.rule0.name.clone();
            self.tz.tzname1 = self.tz.rule1.name.clone();
        }
    }

    /// `tzset_internal (1)`
    fn tzset_internal(&mut self) {
        self.initialized = true;
        let mut tz: Option<&[u8]> = self.env.as_deref();
        if tz == Some(b"") {
            tz = Some(b"Universal");
        }
        // A leading colon means "implementation defined syntax". We
        // ignore the colon and always use the same algorithm: try a data
        // file, and if none exists parse the 1003.1 syntax.
        if let Some(t) = tz {
            if let Some(rest) = t.strip_prefix(b":") {
                tz = Some(rest);
            }
        }
        // Check whether the value changed since the last run.
        if let (Some(old), Some(t)) = (&self.old_tz, tz) {
            if old == t {
                return;
            }
        }
        let tz: Vec<u8> = tz.unwrap_or(&self.default_file).to_vec();
        self.old_tz = Some(tz.clone());
        // Try to read a data file.
        self.tzfile_read(&tz);
        if self.tz.use_tzfile {
            return;
        }
        // No data file found. Default to UTC if nothing specified.
        if tz.is_empty() || tz == self.default_file {
            tz::tzset_utc(&mut self.tz);
            return;
        }
        // The rules of posixrules are wanted only by a string without
        // rules; reading the file for every string changes nothing else.
        let posixrules = self.read(TZDEFRULES).map(|(_, bytes)| bytes);
        tz::tzset_parse_tz(&mut self.tz, &tz, posixrules.as_deref(), true);
        if self.tz.default_names {
            // Invalidate the tzfile attribute cache to force rereading
            // TZDEFRULES the next time it is used.
            self.file_key = None;
            // __tzset_parse_tz() forgets the value, so that the next
            // tzset() does all of this again.
            self.old_tz = None;
        }
    }

    /// The path `__tzfile_read()` opens for `file`.
    fn path(&self, file: &[u8]) -> PathBuf {
        let mut p = Vec::new();
        if !file.starts_with(b"/") {
            match &self.tzdir {
                Some(d) if !d.is_empty() => p.extend_from_slice(d),
                _ => p.extend_from_slice(TZDIR),
            }
            p.push(b'/');
        }
        p.extend_from_slice(file);
        PathBuf::from(std::ffi::OsStr::from_bytes(&p))
    }

    /// The file's device, inode and modification time, and its content.
    fn read(&self, file: &[u8]) -> Option<((u64, u64, i64), Vec<u8>)> {
        let mut f = File::open(self.path(file)).ok()?;
        let m = f.metadata().ok()?;
        let bytes = content(&mut f)?;
        Some(((m.dev(), m.ino(), m.mtime()), bytes))
    }

    /// `__tzfile_read()`
    fn tzfile_read(&mut self, file: &[u8]) {
        let was_using_tzfile = self.tz.use_tzfile;
        self.tz.use_tzfile = false;
        if was_using_tzfile && !file.is_empty() {
            if let Ok(m) = std::fs::metadata(self.path(file)) {
                if self.file_key == Some((m.dev(), m.ino(), m.mtime())) {
                    // Nothing to do. What is undefined about the zone
                    // stays so.
                    self.tz.use_tzfile = true;
                    return;
                }
            }
        }
        // Another zone from here on.
        self.seen = self.unsupported();
        self.tz.unsupported = None;
        if file.is_empty() {
            return;
        }
        // A file that can be opened and not read, a directory for one,
        // is one that is not a zone file.
        let Ok(mut f) = File::open(self.path(file)) else { return };
        let Ok(m) = f.metadata() else { return };
        self.file_key = Some((m.dev(), m.ino(), m.mtime()));
        let Some(bytes) = content(&mut f) else { return };
        tz::tzfile_read(&mut self.tz, &bytes);
    }
}

/// The most that is read of a zone file. The C library reads as much as the
/// file's header says; those of the tz database have less than 4 KiB.
const ZONE_FILE_MAX: u64 = 16 * 1024 * 1024;

/// What `f` holds, up to [`ZONE_FILE_MAX`]. Of a file that does not begin
/// like a zone file no more than the header is read, so that `TZ=/dev/zero`
/// ends.
fn content(f: &mut File) -> Option<Vec<u8>> {
    let mut bytes = Vec::new();
    f.by_ref().take(44).read_to_end(&mut bytes).ok()?;
    if bytes.starts_with(b"TZif") {
        f.take(ZONE_FILE_MAX - 44).read_to_end(&mut bytes).ok()?;
    }
    Some(bytes)
}

/// What the verified code calls: the methods of the same names.
impl CTime for Clock {
    fn mktime(&mut self, tm: &Tm) -> Option<(i64, LocalTm)> {
        Clock::mktime(self, tm)
    }

    fn timegm(&mut self, tm: &Tm) -> Option<(i64, LocalTm)> {
        Clock::timegm(self, tm)
    }

    fn localtime(&mut self, t: i64) -> Option<LocalTm> {
        Clock::localtime(self, t)
    }

    fn gmtime(&mut self, t: i64) -> Option<LocalTm> {
        Clock::gmtime(self, t)
    }

    fn has_leaps(&mut self) -> bool {
        self.state().has_leaps()
    }

    fn set_unsupported(&mut self, why: Undefined) {
        self.tz.unsupported = Some(why);
    }
}

#[cfg(test)]
mod tests {
    #![allow(clippy::expect_used)]
    use super::*;

    // A string that names daylight saving time without its rules is set up
    // again by each tzset(); the next value of TZ is not, whatever it is.
    #[test]
    fn default_names_ends_with_the_value() {
        let posixrules = PathBuf::from("/usr/share/zoneinfo/posixrules").exists();
        for next in ["EST5EDT4,M3.2.0,M11.1.0", "UTC0", "Etc/UTC", "", ":"] {
            let mut clock = Clock::new(Some(b"FOO3BAR"), None);
            clock.tzset();
            assert_eq!(clock.tz.default_names, posixrules);
            assert_eq!(clock.old_tz.is_none(), posixrules);
            clock.setenv_tzset(Some(next.as_bytes()));
            assert!(!clock.tz.default_names, "{next}");
            assert!(clock.old_tz.is_some(), "{next}");
        }
    }

    // A file without end is not read to its end.
    #[test]
    fn what_is_no_zone_file_is_not_read() {
        let mut f = File::open("/dev/zero").expect("/dev/zero");
        assert_eq!(content(&mut f).map(|b| b.len()), Some(44));
        let mut clock = Clock::new(Some(b"/dev/zero"), None);
        clock.tzset();
        assert!(!clock.tz.use_tzfile);
    }
}
