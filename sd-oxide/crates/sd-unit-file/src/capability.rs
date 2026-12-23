// SPDX-License-Identifier: LGPL-2.1-or-later
//! The capability name table and lookups of upstream
//! `src/basic/capability-list.c` and `cap_last_cap()` of
//! `src/basic/capability-util.c`: the data `systemd-analyze capability`
//! and the `CapabilityBoundingSet=`/`AmbientCapabilities=` settings share.
//!
//! Upstream generates `capability_names[]` at build time from the kernel's
//! `linux/capability.h` macros, indexed by capability number. The numbers
//! are a stable kernel ABI, so the table is listed here by number (verified
//! against the v263 `systemd-analyze capability` oracle).
#![forbid(unsafe_code)]

use crate::parse;

/// `CAP_MASK_ALL`: every bit a `uint64_t` capability mask may hold.
pub const CAP_MASK_ALL: u64 = 0x7fff_ffff_ffff_ffff;

/// `CAP_LIMIT`: caps above 62 cannot be stored in a `uint64_t` mask.
pub const CAP_LIMIT: u32 = 62;

/// The capabilities of `linux/capability.h` that v263 is built with, by
/// number (`capability_names[]`).
pub const CAPABILITIES: &[&str] = &[
    "cap_chown", "cap_dac_override", "cap_dac_read_search", "cap_fowner", "cap_fsetid", "cap_kill", "cap_setgid",
    "cap_setuid", "cap_setpcap", "cap_linux_immutable", "cap_net_bind_service", "cap_net_broadcast", "cap_net_admin",
    "cap_net_raw", "cap_ipc_lock", "cap_ipc_owner", "cap_sys_module", "cap_sys_rawio", "cap_sys_chroot",
    "cap_sys_ptrace", "cap_sys_pacct", "cap_sys_admin", "cap_sys_boot", "cap_sys_nice", "cap_sys_resource",
    "cap_sys_time", "cap_sys_tty_config", "cap_mknod", "cap_lease", "cap_audit_write", "cap_audit_control",
    "cap_setfcap", "cap_mac_override", "cap_mac_admin", "cap_syslog", "cap_wake_alarm", "cap_block_suspend",
    "cap_audit_read", "cap_perfmon", "cap_bpf", "cap_checkpoint_restore",
];

/// `CAP_LAST_CAP`: the highest capability v263 is *compiled* with (i.e. the
/// last index of [`CAPABILITIES`]).
pub const CAP_LAST_CAP: u32 = CAPABILITIES.len() as u32 - 1;

/// `capability_list_length()`: the number of names compiled in, bounded by
/// `CAP_LIMIT + 1`.
// port: src/basic/capability-list.c capability_list_length tested=analyze_table_differential
#[must_use]
pub fn capability_list_length() -> u32 {
    (CAPABILITIES.len() as u32).min(CAP_LIMIT + 1)
}

/// `capability_to_name()`: the name of capability `id`, or `None` when it is
/// beyond the compiled-in list.
// port: src/basic/capability-list.c capability_to_name tested=analyze_table_differential
#[must_use]
pub fn capability_to_name(id: u32) -> Option<&'static str> {
    if id >= capability_list_length() {
        return None;
    }
    CAPABILITIES.get(id as usize).copied()
}

/// `cap_last_cap()`: the highest capability the running kernel supports,
/// read from `kernel.cap_last_cap` and bounded by `CAP_LIMIT`. Upstream
/// falls back to `prctl(PR_CAPBSET_READ)` probing when `/proc/` is not
/// mounted; that path needs a system call, so here an unreadable sysctl
/// falls back to the compiled-in [`CAP_LAST_CAP`] instead.
// port: src/basic/capability-util.c cap_last_cap partial
#[must_use]
pub fn cap_last_cap() -> u32 {
    std::fs::read_to_string("/proc/sys/kernel/cap_last_cap")
        .ok()
        .and_then(|s| s.trim().parse::<u32>().ok())
        .map_or(CAP_LAST_CAP, |c| c.min(CAP_LIMIT))
}

/// `all_capabilities()`: the mask of every capability the running kernel
/// supports.
// port: src/basic/capability-util.h all_capabilities tested=settings_differential
#[must_use]
pub fn all_capabilities() -> u64 {
    u64::MAX >> (63 - cap_last_cap())
}

/// `capability_from_name()`: a number up to `CAP_LIMIT` (C's base guess, via
/// `safe_atoi`), or a name in any ASCII case.
// port: src/basic/capability-list.c capability_from_name tested=settings_differential
#[must_use]
pub fn capability_from_name(name: &[u8]) -> Option<u32> {
    if let Ok(i) = parse::safe_atoi(name, i64::from(i32::MIN), i64::from(i32::MAX)) {
        return u32::try_from(i).ok().filter(|i| *i <= CAP_LIMIT);
    }
    let n = CAPABILITIES.iter().position(|c| c.as_bytes().eq_ignore_ascii_case(name))?;
    u32::try_from(n).ok()
}
