// SPDX-License-Identifier: LGPL-2.1-or-later
//! The exit-status name table of upstream `src/shared/exit-status.c`: the
//! `exit_status_mappings[]` array and the `exit_status_class()`,
//! `exit_status_from_string()` lookups that `systemd-analyze exit-status`
//! prints.
//!
//! Upstream stores a 256-entry array indexed by exit status, with a hole
//! for every unmapped value. Here the defined entries are listed once, in
//! ascending status order (the order `verb_exit_status` prints them in when
//! given no argument), so the dump needs no iteration over the holes.
#![forbid(unsafe_code)]

use crate::parse::{self, AtoFlags};

/// The exit-status class, mirroring `ExitStatusClass` restricted to the four
/// values a mapping ever carries. The string is what `exit_status_class()`
/// returns.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Class {
    /// `EXIT_STATUS_LIBC`
    Libc,
    /// `EXIT_STATUS_SYSTEMD`
    Systemd,
    /// `EXIT_STATUS_LSB`
    Lsb,
    /// `EXIT_STATUS_BSD`
    Bsd,
}

impl Class {
    /// `exit_status_class()`'s string for this class.
    #[must_use]
    pub fn as_str(self) -> &'static str {
        match self {
            Class::Libc => "libc",
            Class::Systemd => "systemd",
            Class::Lsb => "LSB",
            Class::Bsd => "BSD",
        }
    }
}

use Class::{Bsd, Lsb, Libc, Systemd};

/// `exit_status_mappings[]`: the defined `(status, name, class)` entries, in
/// ascending status order. The enum values are those of
/// `src/shared/exit-status.h` and `sysexits.h` (verified against the v263
/// `systemd-analyze exit-status` oracle).
pub const MAPPINGS: &[(u8, &str, Class)] = &[
    (0, "SUCCESS", Libc),
    (1, "FAILURE", Libc),
    (2, "INVALIDARGUMENT", Lsb),
    (3, "NOTIMPLEMENTED", Lsb),
    (4, "NOPERMISSION", Lsb),
    (5, "NOTINSTALLED", Lsb),
    (6, "NOTCONFIGURED", Lsb),
    (7, "NOTRUNNING", Lsb),
    (64, "USAGE", Bsd),
    (65, "DATAERR", Bsd),
    (66, "NOINPUT", Bsd),
    (67, "NOUSER", Bsd),
    (68, "NOHOST", Bsd),
    (69, "UNAVAILABLE", Bsd),
    (70, "SOFTWARE", Bsd),
    (71, "OSERR", Bsd),
    (72, "OSFILE", Bsd),
    (73, "CANTCREAT", Bsd),
    (74, "IOERR", Bsd),
    (75, "TEMPFAIL", Bsd),
    (76, "PROTOCOL", Bsd),
    (77, "NOPERM", Bsd),
    (78, "CONFIG", Bsd),
    (200, "CHDIR", Systemd),
    (201, "NICE", Systemd),
    (202, "FDS", Systemd),
    (203, "EXEC", Systemd),
    (204, "MEMORY", Systemd),
    (205, "LIMITS", Systemd),
    (206, "OOM_ADJUST", Systemd),
    (207, "SIGNAL_MASK", Systemd),
    (208, "STDIN", Systemd),
    (209, "STDOUT", Systemd),
    (210, "CHROOT", Systemd),
    (211, "IOPRIO", Systemd),
    (212, "TIMERSLACK", Systemd),
    (213, "SECUREBITS", Systemd),
    (214, "SETSCHEDULER", Systemd),
    (215, "CPUAFFINITY", Systemd),
    (216, "GROUP", Systemd),
    (217, "USER", Systemd),
    (218, "CAPABILITIES", Systemd),
    (219, "CGROUP", Systemd),
    (220, "SETSID", Systemd),
    (221, "CONFIRM", Systemd),
    (222, "STDERR", Systemd),
    (224, "PAM", Systemd),
    (225, "NETWORK", Systemd),
    (226, "NAMESPACE", Systemd),
    (227, "NO_NEW_PRIVILEGES", Systemd),
    (228, "SECCOMP", Systemd),
    (229, "SELINUX_CONTEXT", Systemd),
    (230, "PERSONALITY", Systemd),
    (231, "APPARMOR", Systemd),
    (232, "ADDRESS_FAMILIES", Systemd),
    (233, "RUNTIME_DIRECTORY", Systemd),
    (235, "CHOWN", Systemd),
    (236, "SMACK_PROCESS_LABEL", Systemd),
    (237, "KEYRING", Systemd),
    (238, "STATE_DIRECTORY", Systemd),
    (239, "CACHE_DIRECTORY", Systemd),
    (240, "LOGS_DIRECTORY", Systemd),
    (241, "CONFIGURATION_DIRECTORY", Systemd),
    (242, "NUMA_POLICY", Systemd),
    (243, "CREDENTIALS", Systemd),
    (244, "BPF", Systemd),
    (245, "KSM", Systemd),
    (246, "MEMORY_THP", Systemd),
    (255, "EXCEPTION", Systemd),
];

/// The name of the mapping for `code`, or `None` when the status is
/// unmapped. `exit_status_mappings[code].name`.
#[must_use]
pub fn name(code: u8) -> Option<&'static str> {
    MAPPINGS.iter().find(|&&(c, ..)| c == code).map(|&(_, n, _)| n)
}

/// `exit_status_class()`: the class string of `code`, or `None` when the
/// status is unmapped.
// port: src/shared/exit-status.c exit_status_class tested=analyze_table_differential
#[must_use]
pub fn class(code: u8) -> Option<&'static str> {
    MAPPINGS.iter().find(|&&(c, ..)| c == code).map(|&(.., cl)| cl.as_str())
}

/// `exit_status_from_string()`: the status named `s`, or a plain number
/// `0..=255` (C's base guess, via `safe_atou8`), or `None` when neither.
// port: src/shared/exit-status.c exit_status_from_string tested=analyze_table_differential
#[must_use]
pub fn from_string(s: &[u8]) -> Option<u8> {
    if let Some(&(code, ..)) = MAPPINGS.iter().find(|&&(_, n, _)| n.as_bytes() == s) {
        return Some(code);
    }
    const NO_FLAGS: AtoFlags =
        AtoFlags { refuse_plus_minus: false, refuse_leading_zero: false, refuse_leading_whitespace: false };
    parse::safe_atou(s, 0, &NO_FLAGS, u8::MAX as u64).ok().map(|v| v as u8)
}
