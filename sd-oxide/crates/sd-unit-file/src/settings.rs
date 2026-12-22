// SPDX-License-Identifier: LGPL-2.1-or-later
//! Typed unit settings: what the manager makes of the assignments in a
//! unit file and its drop-ins. A port of the `config_parse_*()` functions
//! of systemd v263's `src/core/load-fragment.c` and
//! `src/shared/conf-parser.c` for `[Unit]`, `[Install]` and `[Service]`,
//! of the loading around them (`unit_load_fragment()`,
//! `unit_load_dropin()` in `src/core/load-dropin.c`, `unit_load()` in
//! `src/core/unit.c`) and of what a service adds to itself once it is
//! loaded (`service_add_extras()`, `service_verify()` in
//! `src/core/service.c`).
//!
//! Which function reads which key is upstream's table, converted to
//! `settings_table.rs`. [`covers`] says which of those functions are
//! ported; an assignment of any other key is kept out of the result and
//! out of the diagnostics. Ported are all of `[Unit]` but `Tags=`, all of
//! `[Install]`, 250 of the 304 keys of `[Service]` and 58 of the 80 of
//! `[Slice]`. Not ported, in the
//! order of how often distributions use them: `SystemCallFilter=`,
//! `RestrictAddressFamilies=`, `SystemCallArchitectures=`, `Slice=`,
//! `DeviceAllow=`, `SystemCallErrorNumber=`, `IPAddressAllow=` and
//! `IPAddressDeny=`, `BindPaths=` and `BindReadOnlyPaths=`, `SocketBind*=`,
//! `TimerSlackNSec=`, `SetCredential=`, the images
//! and their policies, the two managed OOM modes, and the rest of the
//! cgroup device, I/O and BPF
//! settings. The sections of the other unit types are not read at all.
//!
//! The values of single settings are parsed by `parse.rs`, command lines
//! by `command.rs`, words split by `words.rs` and specifiers expanded by
//! `specifier.rs`; those are verified with Verus. This file is the glue,
//! and is not: it is plain Rust that is compared with v263 by
//! `tests/settings_differential.rs`, property by property as `systemctl
//! show` prints them ([`Unit::show`]).
//!
//! What the result takes for granted about the manager and the host, as
//! the differential test's manager has it:
//! - `tmp.mount` and `var.mount` are units the manager knows (this decides
//!   `PrivateTmp=` in `unit_get_private_tmp()`), and PID and cgroup
//!   namespaces are supported;
//! - percentages of memory and of tasks are taken of `/proc/meminfo`,
//!   `/sys/fs/cgroup/memory.max`, `kernel.pid_max` and `kernel.threads-max`
//!   as this process reads them, and capabilities are those up to
//!   `kernel.cap_last_cap`;
//! - no other unit claims the same `BusName=`;
//! - `exec_needs_mount_namespace()` is followed only for the settings
//!   ported here;
//! - the kernel has the scheduling policies of Linux 6.12 and later
//!   (`SCHED_EXT` from that version on; see `sched_priority_range()`);
//! - `NUMAMask=all` is the nodes `/sys/devices/system/node` has as this
//!   process reads it, and with `CPUAffinity=numa` every node of the mask
//!   that has a `cpulist` there is read. Where one has none, `systemctl
//!   show` fails for the whole unit upstream; [`Unit::show_error`] says
//!   so, and [`Unit::show`] leaves `CPUAffinity` out.
//!
//! `WatchdogSec=` is parsed but not shown, since `WatchdogUSec` reads as
//! infinity before a service has started (docs/upstream-issues.md, 20).

use crate::command::{self, ExecEnd};
use crate::facts::{self, FactsError, Getenv, UnitInput};
use crate::lexer::{lex, Sections};
use crate::lookup::{ResolvedUnit, UnitFiles};
use crate::name;
use crate::parse::{self, AtoFlags, EINVAL, ERANGE, USEC_INFINITY, USEC_PER_MSEC, USEC_PER_SEC};
use crate::path;
use crate::resolve::{self, Scope};
use crate::settings_table::{Item, ITEMS};
use crate::specifier::{self, Facts, PrintfError, Table};
use crate::unit::sections_for_unit_type;
use crate::words::{extract_first_word, ExtractError, ExtractFlags};
use sd_verified::cpu_set::CpuSet;
use std::collections::BTreeMap;
use std::os::unix::ffi::OsStrExt;
use std::path::{Path, PathBuf};

/// `sysconf(_SC_ARG_MAX)` with the usual 8M stack limit.
const ARG_MAX: usize = 2 * 1024 * 1024;
/// `SD_BUS_MAXIMUM_NAME_LENGTH`
const BUS_NAME_MAX: usize = 255;
const ENOEXEC: i32 = 8;

/// `UnitLoadState`, as far as loading from files gets.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LoadState {
    Loaded,
    NotFound,
    BadSetting,
    Error,
    Masked,
}

impl LoadState {
    pub fn as_str(self) -> &'static str {
        match self {
            LoadState::Loaded => "loaded",
            LoadState::NotFound => "not-found",
            LoadState::BadSetting => "bad-setting",
            LoadState::Error => "error",
            LoadState::Masked => "masked",
        }
    }
}

/// The value of one property.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Value {
    Bool(bool),
    I32(i32),
    U32(u32),
    U64(u64),
    /// Microseconds.
    Usec(u64),
    Str(Vec<u8>),
    Strv(Vec<Vec<u8>>),
    /// A set of CPUs or NUMA nodes: a bit for each number below what is
    /// allocated (`sd_verified::cpu_set::CpuSet`).
    CpuSet(Vec<bool>),
}

/// One command of `ExecStart=` and its relatives.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExecCommand {
    pub path: Vec<u8>,
    pub argv: Vec<Vec<u8>>,
    /// `-`
    pub ignore_failure: bool,
    /// `:`
    pub no_env_expand: bool,
    /// `+`
    pub fully_privileged: bool,
    /// `!`
    pub no_setuid: bool,
    /// `|`
    pub via_shell: bool,
}

/// One `Condition…=` or `Assert…=`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Condition {
    /// The type as `condition_type_to_string()` names it, without the
    /// `Condition` in front: `PathExists`.
    pub kind: &'static str,
    /// `|`
    pub trigger: bool,
    /// `!`
    pub negate: bool,
    pub parameter: Vec<u8>,
}

/// How much upstream makes of a line it logs about.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Severity {
    /// `LOG_INFO` and `LOG_NOTICE`: said, and the setting is used.
    Notice,
    /// `LOG_WARNING`: the assignment, or a part of it, is ignored.
    Warning,
    /// `LOG_ERR`: the unit is not loaded.
    Error,
}

/// Something upstream logs about a line of a unit file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Diagnostic {
    pub file: PathBuf,
    pub line: u32,
    pub severity: Severity,
    pub message: String,
}

/// `[Install]`, as `unit_file_load()` in `src/shared/install.c` reads it.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Install {
    pub aliases: Vec<Vec<u8>>,
    pub wanted_by: Vec<Vec<u8>>,
    pub required_by: Vec<Vec<u8>>,
    pub upheld_by: Vec<Vec<u8>>,
    pub also: Vec<Vec<u8>>,
    pub default_instance: Option<Vec<u8>>,
}

/// A unit as loaded from its files.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Unit {
    pub name: Vec<u8>,
    pub load_state: LoadState,
    /// The positive `errno` behind `Error` and `BadSetting`.
    pub load_error: i32,
    pub fragment: Option<PathBuf>,
    pub dropins: Vec<PathBuf>,
    /// The settings that are single values or lists of strings, under the
    /// name `systemctl show` gives them.
    pub values: BTreeMap<&'static str, Value>,
    /// What the unit's files say it depends on, as (`After`, name).
    /// Without the dependencies a unit gets by default.
    pub dependencies: Vec<(&'static str, Vec<u8>)>,
    /// `RequiresMountsFor=` and `WantsMountsFor=`, as (key, path).
    pub mounts_for: Vec<(&'static str, Vec<u8>)>,
    pub conditions: Vec<Condition>,
    pub asserts: Vec<Condition>,
    /// `ExecStart=` and its relatives, under their key.
    pub commands: BTreeMap<&'static str, Vec<ExecCommand>>,
    /// `EnvironmentFile=`: the path, and whether it may be missing (`-`).
    pub environment_files: Vec<(Vec<u8>, bool)>,
    pub install: Install,
    pub diagnostics: Vec<Diagnostic>,
}

/// Why nothing could be loaded.
#[derive(Debug)]
pub enum LoadError {
    /// `manager_load_unit()` refuses the name: `-EINVAL`.
    InvalidName,
    /// The facts for specifier expansion could not be gathered.
    Facts(FactsError),
}

impl std::fmt::Display for LoadError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            LoadError::InvalidName => f.write_str("not a unit name a manager can load"),
            LoadError::Facts(e) => write!(f, "{e}"),
        }
    }
}

impl std::error::Error for LoadError {}

fn find_item(section: &str, key: &str) -> Option<&'static Item> {
    ITEMS.binary_search_by(|i| (i.section, i.key).cmp(&(section, key))).ok().and_then(|i| ITEMS.get(i))
}

/// The `config_parse_*()` functions that are ported. `NULL` is `[Install]`.
const PORTED: &[&str] = &[
    "config_parse_unit_cpu_set",
    "config_parse_exec_cpu_affinity",
    "config_parse_numa_mask",
    "config_parse_concurrency_max",
    "NULL",
    "config_parse_bool",
    "config_parse_bus_name",
    "config_parse_capability_set",
    "config_parse_cg_cpu_weight",
    "config_parse_cg_weight",
    "config_parse_collect_mode",
    "config_parse_colon_separated_paths",
    "config_parse_cpu_quota",
    "config_parse_cpuset_partition",
    "config_parse_delegate",
    "config_parse_delegate_subgroup",
    "config_parse_device_policy",
    "config_parse_documentation",
    "config_parse_emergency_action",
    "config_parse_environ",
    "config_parse_exec",
    "config_parse_exec_coredump_filter",
    "config_parse_exec_cpu_sched_policy",
    "config_parse_exec_cpu_sched_prio",
    "config_parse_exec_directories",
    "config_parse_exec_input",
    "config_parse_exec_io_class",
    "config_parse_exec_io_priority",
    "config_parse_exec_keyring_mode",
    "config_parse_exec_memory_thp",
    "config_parse_exec_mount_propagation_flag",
    "config_parse_exec_nice",
    "config_parse_exec_oom_score_adjust",
    "config_parse_exec_output",
    "config_parse_exec_preserve_mode",
    "config_parse_exec_quota",
    "config_parse_exec_secure_bits",
    "config_parse_exec_utmp_mode",
    "config_parse_exit_status",
    "config_parse_import_credential",
    "config_parse_job_mode",
    "config_parse_job_mode_isolate",
    "config_parse_job_running_timeout_sec",
    "config_parse_job_timeout_sec",
    "config_parse_kill_mode",
    "config_parse_load_credential",
    "config_parse_log_facility",
    "config_parse_log_level",
    "config_parse_log_namespace",
    "config_parse_managed_oom_mem_pressure_duration_sec",
    "config_parse_managed_oom_mem_pressure_limit",
    "config_parse_managed_oom_preference",
    "config_parse_memory_limit",
    "config_parse_mode",
    "config_parse_namespace_flags",
    "config_parse_namespace_path_strv",
    "config_parse_notify_access",
    "config_parse_numa_policy",
    "config_parse_obsolete_unit_deps",
    "config_parse_oom_policy",
    "config_parse_pass_environ",
    "config_parse_personality",
    "config_parse_pid_file",
    "config_parse_pressure_watch",
    "config_parse_private_bpf",
    "config_parse_private_pids",
    "config_parse_private_tmp",
    "config_parse_private_users",
    "config_parse_proc_subset",
    "config_parse_protect_control_groups",
    "config_parse_protect_home",
    "config_parse_protect_hostname",
    "config_parse_protect_proc",
    "config_parse_protect_system",
    "config_parse_reboot_parameter",
    "config_parse_rlimit",
    "config_parse_sec",
    "config_parse_sec_def_infinity",
    "config_parse_sec_fix_0",
    "config_parse_service_exit_type",
    "config_parse_service_refresh_on_reload",
    "config_parse_service_restart",
    "config_parse_service_restart_mode",
    "config_parse_service_sockets",
    "config_parse_service_timeout",
    "config_parse_service_timeout_abort",
    "config_parse_service_timeout_failure_mode",
    "config_parse_service_type",
    "config_parse_set_status",
    "config_parse_signal",
    "config_parse_tasks_max",
    "config_parse_tristate",
    "config_parse_tty_size",
    "config_parse_unit_condition_path",
    "config_parse_unit_condition_string",
    "config_parse_unit_deps",
    "config_parse_unit_description",
    "config_parse_unit_env_file",
    "config_parse_unit_mounts_for",
    "config_parse_unit_path_printf",
    "config_parse_unit_string_printf",
    "config_parse_unset_environ",
    "config_parse_unsigned",
    "config_parse_user_group_compat",
    "config_parse_user_group_strv_compat",
    "config_parse_warn_compat",
    "config_parse_working_directory",
];

/// Whether an assignment of `key` in `section` is read into the result,
/// and into the diagnostics if something is wrong with it. `None` for a
/// key upstream does not have.
pub fn covers(section: &str, key: &str) -> Option<bool> {
    let item = find_item(section, key)?;
    Some(matches!(section, "Unit" | "Install" | "Service" | "Slice") && PORTED.contains(&item.parser))
}

// ---------------------------------------------------------------------------
// The names of things.
// ---------------------------------------------------------------------------

const SERVICE_TYPES: &[&str] = &["simple", "forking", "oneshot", "dbus", "notify", "notify-reload", "idle", "exec"];
const SERVICE_RESTARTS: &[&str] =
    &["no", "on-success", "on-failure", "on-abnormal", "on-watchdog", "on-abort", "always"];
const JOB_MODES: &[&str] = &[
    "fail",
    "lenient",
    "replace",
    "replace-irreversibly",
    "isolate",
    "flush",
    "ignore-dependencies",
    "ignore-requirements",
    "triggering",
    "restart-dependencies",
];
/// `emergency_action_table`; the first three are what a user manager may do.
const EMERGENCY_ACTIONS: &[&str] = &[
    "none",
    "exit",
    "exit-force",
    "reboot",
    "reboot-force",
    "reboot-immediate",
    "poweroff",
    "poweroff-force",
    "poweroff-immediate",
    "soft-reboot",
    "soft-reboot-force",
    "kexec",
    "kexec-force",
    "halt",
    "halt-force",
    "halt-immediate",
];
const EXEC_INPUTS: &[&str] =
    &["null", "tty", "tty-force", "tty-fail", "tty-graceful", "socket", "fd", "data", "file", "broker", "broker-log"];
const EXEC_OUTPUTS: &[&str] = &[
    "inherit",
    "null",
    "tty",
    "kmsg",
    "kmsg+console",
    "journal",
    "journal+console",
    "socket",
    "fd",
    "file",
    "append",
    "truncate",
    "broker",
    "broker-log",
];

/// A setting that is one of a list of words: the parser function, the
/// words, and what a boolean stands for if the setting takes one
/// (`DEFINE_STRING_TABLE_LOOKUP_WITH_BOOLEAN`).
const ENUMS: &[(&str, &[&str], Option<&str>)] = &[
    ("config_parse_pressure_watch", &["no", "yes", "auto", "skip"], Some("yes")),
    ("config_parse_managed_oom_preference", &["none", "avoid", "omit"], None),
    ("config_parse_exec_memory_thp", &["inherit", "disable", "madvise", "system"], None),
    ("config_parse_service_type", SERVICE_TYPES, None),
    ("config_parse_service_exit_type", &["main", "cgroup"], None),
    ("config_parse_service_restart", SERVICE_RESTARTS, None),
    ("config_parse_service_restart_mode", &["normal", "direct", "debug"], None),
    ("config_parse_service_timeout_failure_mode", &["terminate", "abort", "kill"], None),
    ("config_parse_notify_access", &["none", "main", "exec", "all"], None),
    ("config_parse_collect_mode", &["inactive", "inactive-or-failed"], None),
    ("config_parse_job_mode", JOB_MODES, None),
    ("config_parse_protect_system", &["no", "yes", "full", "strict"], Some("yes")),
    ("config_parse_protect_home", &["no", "yes", "read-only", "tmpfs"], Some("yes")),
    ("config_parse_private_tmp", &["no", "connected", "disconnected"], Some("connected")),
    ("config_parse_private_users", &["no", "self", "identity", "full", "managed"], Some("self")),
    ("config_parse_private_pids", &["no", "yes"], Some("yes")),
    ("config_parse_private_bpf", &["no", "yes"], Some("yes")),
    ("config_parse_protect_control_groups", &["no", "yes", "private", "strict"], Some("yes")),
    ("config_parse_protect_proc", &["default", "noaccess", "invisible", "ptraceable"], None),
    ("config_parse_proc_subset", &["all", "pid"], None),
    ("config_parse_exec_keyring_mode", &["inherit", "private", "shared"], None),
    ("config_parse_exec_preserve_mode", &["no", "yes", "restart", "on-success"], Some("yes")),
    ("config_parse_exec_utmp_mode", &["init", "login", "user"], None),
    ("config_parse_oom_policy", &["continue", "stop", "kill"], None),
    ("config_parse_device_policy", &["auto", "closed", "strict"], None),
];

/// `unit_dependency_table`, for the `UNIT_*` constants the table of
/// settings uses.
fn dependency_name(ltype: &str) -> Option<&'static str> {
    Some(match ltype {
        "UNIT_REQUIRES" => "Requires",
        "UNIT_REQUISITE" => "Requisite",
        "UNIT_WANTS" => "Wants",
        "UNIT_BINDS_TO" => "BindsTo",
        "UNIT_PART_OF" => "PartOf",
        "UNIT_UPHOLDS" => "Upholds",
        "UNIT_CONFLICTS" => "Conflicts",
        "UNIT_BEFORE" => "Before",
        "UNIT_AFTER" => "After",
        "UNIT_ON_SUCCESS" => "OnSuccess",
        "UNIT_ON_FAILURE" => "OnFailure",
        "UNIT_PROPAGATES_RELOAD_TO" => "PropagatesReloadTo",
        "UNIT_RELOAD_PROPAGATED_FROM" => "ReloadPropagatedFrom",
        "UNIT_PROPAGATES_STOP_TO" => "PropagatesStopTo",
        "UNIT_STOP_PROPAGATED_FROM" => "StopPropagatedFrom",
        "UNIT_JOINS_NAMESPACE_OF" => "JoinsNamespaceOf",
        _ => return None,
    })
}

/// `condition_type_table` without the `Condition` in front, for the
/// `CONDITION_*` constants.
fn condition_name(ltype: &str) -> Option<&'static str> {
    if ltype == "CONDITION_VERSION" {
        return Some("Version");
    }
    ITEMS
        .iter()
        .find(|i| i.section == "Unit" && i.ltype == ltype && i.key.starts_with("Condition"))
        .and_then(|i| i.key.strip_prefix("Condition"))
}

/// `SERVICE_EXEC_*` to the key that fills it.
fn exec_key(ltype: &str) -> Option<&'static str> {
    Some(match ltype {
        "SERVICE_EXEC_CONDITION" => "ExecCondition",
        "SERVICE_EXEC_START_PRE" => "ExecStartPre",
        "SERVICE_EXEC_START" => "ExecStart",
        "SERVICE_EXEC_START_POST" => "ExecStartPost",
        "SERVICE_EXEC_RELOAD" => "ExecReload",
        "SERVICE_EXEC_RELOAD_POST" => "ExecReloadPost",
        "SERVICE_EXEC_STOP" => "ExecStop",
        "SERVICE_EXEC_STOP_POST" => "ExecStopPost",
        _ => return None,
    })
}

/// `signal_to_string()` for the signals with a name, in number order from
/// 1; `__libc_current_sigrtmin()` is 34 and `SIGRTMAX` 64.
const SIGNALS: &[&str] = &[
    "HUP", "INT", "QUIT", "ILL", "TRAP", "ABRT", "BUS", "FPE", "KILL", "USR1", "SEGV", "USR2", "PIPE", "ALRM", "TERM",
    "STKFLT", "CHLD", "CONT", "STOP", "TSTP", "TTIN", "TTOU", "URG", "XCPU", "XFSZ", "VTALRM", "PROF", "WINCH", "IO",
    "PWR", "SYS",
];
const SIGRTMIN: i64 = 34;
const SIGRTMAX: i64 = 64;

fn atoi(s: &[u8]) -> Result<i32, i32> {
    parse::safe_atoi(s, i64::from(i32::MIN), i64::from(i32::MAX)).and_then(|v| i32::try_from(v).map_err(|_| ERANGE))
}

const NO_FLAGS: AtoFlags =
    AtoFlags { refuse_plus_minus: false, refuse_leading_zero: false, refuse_leading_whitespace: false };

fn atou(s: &[u8], max: u64) -> Result<u64, i32> {
    parse::safe_atou(s, 0, &NO_FLAGS, max)
}

/// `signal_to_string()`
// port: src/basic/signal-util.c signal_to_string tested=settings_differential
fn signal_to_string(sig: i32) -> String {
    match usize::try_from(sig).ok().and_then(|n| n.checked_sub(1)).and_then(|n| SIGNALS.get(n)) {
        Some(name) => (*name).to_owned(),
        None if (SIGRTMIN..=SIGRTMAX).contains(&i64::from(sig)) => format!("RTMIN+{}", i64::from(sig) - SIGRTMIN),
        None => sig.to_string(),
    }
}

/// `CAP_MASK_ALL`
const CAP_MASK_ALL: u64 = 0x7fff_ffff_ffff_ffff;
/// `CAP_LIMIT`
const CAP_LIMIT: u32 = 62;
/// The capabilities of `linux/capability.h` that v263 is built with, by number.
const CAPABILITIES: &[&str] = &[
    "cap_chown", "cap_dac_override", "cap_dac_read_search", "cap_fowner", "cap_fsetid", "cap_kill", "cap_setgid",
    "cap_setuid", "cap_setpcap", "cap_linux_immutable", "cap_net_bind_service", "cap_net_broadcast", "cap_net_admin",
    "cap_net_raw", "cap_ipc_lock", "cap_ipc_owner", "cap_sys_module", "cap_sys_rawio", "cap_sys_chroot",
    "cap_sys_ptrace", "cap_sys_pacct", "cap_sys_admin", "cap_sys_boot", "cap_sys_nice", "cap_sys_resource",
    "cap_sys_time", "cap_sys_tty_config", "cap_mknod", "cap_lease", "cap_audit_write", "cap_audit_control",
    "cap_setfcap", "cap_mac_override", "cap_mac_admin", "cap_syslog", "cap_wake_alarm", "cap_block_suspend",
    "cap_audit_read", "cap_perfmon", "cap_bpf", "cap_checkpoint_restore",
];
const CAP_SYS_MODULE: u32 = 16;
const CAP_SYS_RAWIO: u32 = 17;
const CAP_SYS_TIME: u32 = 25;
const CAP_MKNOD: u32 = 27;
const CAP_SYSLOG: u32 = 34;
const CAP_WAKE_ALARM: u32 = 35;

/// `cap_last_cap()`: the highest capability of the running kernel.
// port: src/basic/capability-util.c cap_last_cap partial
fn cap_last_cap() -> u32 {
    std::fs::read_to_string("/proc/sys/kernel/cap_last_cap")
        .ok()
        .and_then(|s| s.trim().parse::<u32>().ok())
        .map_or(40, |c| c.min(CAP_LIMIT))
}

/// `all_capabilities()`
// port: src/basic/capability-util.h all_capabilities tested=settings_differential
fn all_capabilities() -> u64 {
    u64::MAX >> (63 - cap_last_cap())
}

/// `capability_from_name()`: a number up to `CAP_LIMIT`, or a name in any case.
// port: src/basic/capability-list.c capability_from_name tested=settings_differential
fn capability_from_name(name: &[u8]) -> Option<u32> {
    if let Ok(i) = atoi(name) {
        return u32::try_from(i).ok().filter(|i| *i <= CAP_LIMIT);
    }
    let n = CAPABILITIES.iter().position(|c| c.as_bytes().eq_ignore_ascii_case(name))?;
    u32::try_from(n).ok()
}

/// `capability_set_to_string()`
// port: src/basic/capability-list.c capability_set_to_string tested=settings_differential
fn capability_set_to_string(set: u64) -> String {
    (0..=cap_last_cap())
        .filter(|i| set & (1 << i) != 0)
        .map(|i| match CAPABILITIES.get(i as usize) {
            Some(name) => (*name).to_owned(),
            None => format!("0x{i:x}"),
        })
        .collect::<Vec<_>>()
        .join(" ")
}

const CLONE_NEWUSER: u64 = 0x1000_0000;
/// `namespace_info[]`: the names and their clone flags.
const NAMESPACES: &[(&str, u64)] = &[
    ("cgroup", 0x0200_0000),
    ("ipc", 0x0800_0000),
    ("net", 0x4000_0000),
    ("mnt", 0x0002_0000),
    ("pid", 0x2000_0000),
    ("user", CLONE_NEWUSER),
    ("uts", 0x0400_0000),
    ("time", 0x0000_0080),
];
/// `NAMESPACE_FLAGS_ALL`
const NAMESPACE_FLAGS_ALL: u64 = 0x0200_0000 | 0x0800_0000 | 0x4000_0000 | 0x0002_0000 | 0x2000_0000 | CLONE_NEWUSER | 0x0400_0000 | 0x80;

/// `exit_status_mappings[]` of `src/shared/exit-status.c`.
const EXIT_STATUSES: &[(&str, u8)] = &[
    ("SUCCESS", 0), ("FAILURE", 1), ("INVALIDARGUMENT", 2), ("NOTIMPLEMENTED", 3), ("NOPERMISSION", 4),
    ("NOTINSTALLED", 5), ("NOTCONFIGURED", 6), ("NOTRUNNING", 7), ("USAGE", 64), ("DATAERR", 65), ("NOINPUT", 66),
    ("NOUSER", 67), ("NOHOST", 68), ("UNAVAILABLE", 69), ("SOFTWARE", 70), ("OSERR", 71), ("OSFILE", 72),
    ("CANTCREAT", 73), ("IOERR", 74), ("TEMPFAIL", 75), ("PROTOCOL", 76), ("NOPERM", 77), ("CONFIG", 78),
    ("CHDIR", 200), ("NICE", 201), ("FDS", 202),
    ("EXEC", 203), ("MEMORY", 204), ("LIMITS", 205), ("OOM_ADJUST", 206), ("SIGNAL_MASK", 207), ("STDIN", 208),
    ("STDOUT", 209), ("CHROOT", 210), ("IOPRIO", 211), ("TIMERSLACK", 212), ("SECUREBITS", 213),
    ("SETSCHEDULER", 214), ("CPUAFFINITY", 215), ("GROUP", 216), ("USER", 217), ("CAPABILITIES", 218),
    ("CGROUP", 219), ("SETSID", 220), ("CONFIRM", 221), ("STDERR", 222), ("PAM", 224), ("NETWORK", 225),
    ("NAMESPACE", 226), ("NO_NEW_PRIVILEGES", 227), ("SECCOMP", 228), ("SELINUX_CONTEXT", 229),
    ("PERSONALITY", 230), ("APPARMOR", 231), ("ADDRESS_FAMILIES", 232), ("RUNTIME_DIRECTORY", 233),
    ("CHOWN", 235), ("SMACK_PROCESS_LABEL", 236), ("KEYRING", 237), ("STATE_DIRECTORY", 238),
    ("CACHE_DIRECTORY", 239), ("LOGS_DIRECTORY", 240), ("CONFIGURATION_DIRECTORY", 241), ("NUMA_POLICY", 242),
    ("CREDENTIALS", 243), ("BPF", 244), ("KSM", 245), ("MEMORY_THP", 246), ("EXCEPTION", 255),
];

/// `signal_from_string()`
// port: src/basic/signal-util.c signal_from_string tested=settings_differential
fn signal_from_string(s: &[u8]) -> Result<i32, i32> {
    if let Ok(n) = atoi(s) {
        // SIGNAL_VALID()
        return if n > 0 && i64::from(n) <= SIGRTMAX { Ok(n) } else { Err(ERANGE) };
    }
    let s = s.strip_prefix(b"SIG").unwrap_or(s);
    // static_signal_from_string()
    if let Some(n) = SIGNALS.iter().position(|n| n.as_bytes() == s) {
        return i32::try_from(n + 1).map_err(|_| ERANGE);
    }
    if let Some(p) = s.strip_prefix(b"RTMIN") {
        if p.is_empty() {
            return Ok(SIGRTMIN as i32);
        }
        if p.first() != Some(&b'+') {
            return Err(EINVAL);
        }
        let n = i64::from(atoi(p)?);
        if !(0..=SIGRTMAX - SIGRTMIN).contains(&n) {
            return Err(ERANGE);
        }
        return i32::try_from(n + SIGRTMIN).map_err(|_| ERANGE);
    }
    if let Some(p) = s.strip_prefix(b"RTMAX") {
        if p.is_empty() {
            return Ok(SIGRTMAX as i32);
        }
        if p.first() != Some(&b'-') {
            return Err(EINVAL);
        }
        let n = i64::from(atoi(p)?);
        if !(SIGRTMIN - SIGRTMAX..=0).contains(&n) {
            return Err(ERANGE);
        }
        return i32::try_from(n + SIGRTMAX).map_err(|_| ERANGE);
    }
    Err(EINVAL)
}

// ---------------------------------------------------------------------------
// The checks upstream runs on single values.
// ---------------------------------------------------------------------------

fn ascii_is_valid(s: &[u8]) -> bool {
    s.iter().all(|&c| c != 0 && c < 128)
}

fn has_control(s: &[u8]) -> bool {
    s.iter().any(|&c| c < 32 || c == 127)
}

fn all_digits(s: &[u8]) -> bool {
    s.iter().all(u8::is_ascii_digit)
}

/// `string_is_safe()` with `STRING_ALLOW_BACKSLASHES|STRING_ALLOW_QUOTES|
/// STRING_ALLOW_GLOBS`, for a string that may be empty.
fn description_is_valid(s: &[u8]) -> bool {
    sd_verified::utf8::utf8_valid(s) && !has_control(s)
}

/// `documentation_url_is_valid()`
// port: src/basic/web-util.c documentation_url_is_valid tested=settings_differential
// port: src/basic/web-util.c http_url_is_valid tested=settings_differential
// port: src/basic/web-util.c file_url_is_valid tested=settings_differential
fn documentation_url_is_valid(url: &[u8]) -> bool {
    let rest = [&b"http://"[..], b"https://", b"file:/", b"info:", b"man:"].iter().find_map(|p| url.strip_prefix(*p));
    matches!(rest, Some(r) if !r.is_empty() && ascii_is_valid(r))
}

/// `service_refresh_on_reload_table`, in its order: the flag and its name.
const REFRESH_ON_RELOAD: &[(u8, &str)] = &[(1, "extensions"), (2, "credentials")];
/// `_SERVICE_REFRESH_ON_RELOAD_ALL`
const REFRESH_ALL: u8 = 3;
/// `SERVICE_REFRESH_ON_RELOAD_DEFAULT`
const REFRESH_DEFAULT: u8 = 1;
/// `NAME_MAX`
const NAME_MAX: usize = 255;
/// `LOG_NAMESPACE_MAX`: what is left of a file name after a machine ID
/// and a dot.
const LOG_NAMESPACE_MAX: usize = NAME_MAX - 32 - 1;

/// `service_refresh_on_reload_from_string_many()`: the flags of a list
/// of names, `None` if one of them is not a name or the list has a
/// backslash at its end.
// port: src/core/service.c service_refresh_on_reload_from_string_many tested=settings_differential
// port: src/core/service.c service_refresh_on_reload_flag_from_string tested=settings_differential
fn refresh_on_reload_from_string_many(s: &[u8]) -> Option<u8> {
    let mut flags = 0;
    let mut p = Some(s);
    while let Some(word) = extract_first_word(&mut p, None, ExtractFlags::NONE).ok()? {
        flags |= REFRESH_ON_RELOAD.iter().find(|(_, n)| n.as_bytes() == word)?.0;
    }
    Some(flags)
}

/// `service_refresh_on_reload_to_strv()`
// port: src/core/service.c service_refresh_on_reload_to_strv tested=settings_differential
fn refresh_on_reload_to_strv(flags: u8) -> Vec<Vec<u8>> {
    REFRESH_ON_RELOAD.iter().filter(|(f, _)| flags & f != 0).map(|(_, n)| n.as_bytes().to_vec()).collect()
}

/// `path_uses_vpick()` for a path that is absolute and normalized: its
/// last component ends in `.v`, or has `___` in it and sits in a
/// directory whose name ends in `.v`.
// port: src/shared/vpick.c path_uses_vpick partial
fn path_uses_vpick(path: &[u8]) -> bool {
    let mut parts = path.split(|&c| c == b'/').filter(|c| !c.is_empty()).rev();
    let Some(name) = parts.next() else {
        return false;
    };
    if name.ends_with(b".v") {
        return true;
    }
    name.windows(3).any(|w| w == b"___") && parts.next().is_some_and(|parent| parent.ends_with(b".v"))
}

/// `log_namespace_name_valid()`: a file name without control characters,
/// backslashes, quotes or glob characters, short enough to follow a
/// machine ID, and good as the instance of a unit name.
// port: src/basic/syslog-util.c log_namespace_name_valid tested=settings_differential
fn log_namespace_name_valid(s: &[u8]) -> bool {
    sd_verified::utf8::utf8_valid(s)
        && crate::lexer::string_is_safe(s)
        && crate::command::filename_is_valid(s)
        && s.len() <= LOG_NAMESPACE_MAX
        && crate::name::instance_is_valid_bytes(s)
}

/// The names `personality_from_string()` knows: that of the architecture
/// this was built for (`native_architecture()`, `PER_LINUX`) and of its
/// 32-bit companion (`ARCHITECTURE_SECONDARY`, `PER_LINUX32`), as
/// `architecture.h` pairs them. Every other name of an architecture is
/// refused, as an unknown word is. The name is kept as it was written,
/// which is what `personality_to_string()` makes of the two again.
// port: src/basic/process-util.c personality_from_string tested=settings_differential
fn personality_is_known(name: &[u8]) -> bool {
    let be = cfg!(target_endian = "big");
    let (native, secondary): (&[u8], Option<&[u8]>) = if cfg!(target_arch = "x86_64") {
        (b"x86-64", Some(b"x86"))
    } else if cfg!(target_arch = "x86") {
        (b"x86", None)
    } else if cfg!(target_arch = "powerpc64") {
        if be { (b"ppc64", Some(b"ppc")) } else { (b"ppc64-le", Some(b"ppc-le")) }
    } else if cfg!(target_arch = "powerpc") {
        if be { (b"ppc", None) } else { (b"ppc-le", None) }
    } else if cfg!(target_arch = "s390x") {
        (b"s390x", Some(b"s390"))
    } else if cfg!(target_arch = "aarch64") {
        if be { (b"arm64-be", None) } else { (b"arm64", Some(b"arm")) }
    } else if cfg!(target_arch = "arm") {
        if be { (b"arm-be", None) } else { (b"arm", None) }
    } else if cfg!(target_arch = "riscv64") {
        (b"riscv64", None)
    } else if cfg!(target_arch = "riscv32") {
        (b"riscv32", None)
    } else if cfg!(target_arch = "loongarch64") {
        (b"loongarch64", None)
    } else {
        // An architecture not listed here: no name is taken.
        (b"", None)
    };
    !name.is_empty() && (name == native || secondary == Some(name))
}

/// `env_assignment_is_valid()`
// port: src/basic/env-util.c env_assignment_is_valid tested=settings_differential
// port: src/basic/env-util.c env_value_is_valid tested=settings_differential
fn env_assignment_is_valid(e: &[u8]) -> bool {
    let Some(eq) = e.iter().position(|&c| c == b'=') else {
        return false;
    };
    let (name, value) = (e.get(..eq).unwrap_or_default(), e.get(eq + 1..).unwrap_or_default());
    env_name_is_valid(name) && sd_verified::utf8::utf8_valid(value) && e.len() < ARG_MAX
}

/// `env_name_is_valid()`
// port: src/basic/env-util.c env_name_is_valid tested=settings_differential
// port: src/basic/env-util.c env_name_is_valid_n tested=settings_differential
fn env_name_is_valid(name: &[u8]) -> bool {
    !name.is_empty()
        && !name.first().is_some_and(u8::is_ascii_digit)
        && name.len() <= ARG_MAX - 2
        && name.iter().all(|&c| c.is_ascii_alphanumeric() || c == b'_')
}

/// `parse_uid()`: decimal, no sign, no leading zero or white space, and
/// neither of the two IDs that mean "none".
// port: src/basic/user-util.c parse_uid tested=settings_differential
fn parse_uid(s: &[u8]) -> Result<u32, i32> {
    let flags = AtoFlags { refuse_plus_minus: true, refuse_leading_zero: true, refuse_leading_whitespace: true };
    let v = parse::safe_atou(s, 10, &flags, u64::from(u32::MAX))?;
    if v == 0xFFFF_FFFF || v == 0xFFFF {
        return Err(ENXIO);
    }
    u32::try_from(v).map_err(|_| ERANGE)
}
const ENXIO: i32 = 6;

/// `valid_user_group_name()` with `VALID_USER_ALLOW_NUMERIC|VALID_USER_RELAX`.
// port: src/basic/user-util.c valid_user_group_name partial
fn valid_user_group_name(u: &[u8]) -> bool {
    if u.is_empty() {
        return false;
    }
    if parse_uid(u).is_ok() {
        return true;
    }
    !(u.starts_with(b" ")
        || u.ends_with(b" ")
        || !sd_verified::utf8::utf8_valid(u)
        || has_control(u)
        || u.contains(&b':')
        || u.contains(&b'/')
        || all_digits(u)
        || (u.first() == Some(&b'-') && all_digits(u.get(1..).unwrap_or_default()))
        || u == b"."
        || u == b"..")
}

/// `fdname_is_valid()`
// port: src/basic/fd-util.c fdname_is_valid tested=settings_differential
fn fdname_is_valid(s: &[u8]) -> bool {
    s.len() <= specifier::FDNAME_MAX && s.iter().all(|&c| (32..127).contains(&c) && c != b':')
}

/// `service_name_is_valid()` in `src/libsystemd/sd-bus/bus-internal.c`.
// port: src/libsystemd/sd-bus/bus-internal.c service_name_is_valid tested=settings_differential
fn bus_service_name_is_valid(p: &[u8]) -> bool {
    if p.is_empty() || p.len() > BUS_NAME_MAX {
        return false;
    }
    let unique = p.first() == Some(&b':');
    let body = if unique { p.get(1..).unwrap_or_default() } else { p };
    let mut labels = 0;
    for label in body.split(|&c| c == b'.') {
        labels += 1;
        let Some(first) = label.first() else {
            return false;
        };
        if !unique && first.is_ascii_digit() {
            return false;
        }
        if !label.iter().all(|&c| c.is_ascii_alphanumeric() || c == b'_' || c == b'-') {
            return false;
        }
    }
    labels >= 2
}

// ---------------------------------------------------------------------------
// Printing, the way `systemctl show` does.
// ---------------------------------------------------------------------------

/// `format_timespan()` with an accuracy of 0, into a buffer of
/// `FORMAT_TIMESPAN_MAX` bytes.
// port: src/basic/time-util.c format_timespan partial
pub fn format_timespan(mut t: u64) -> String {
    const TABLE: [(&str, u64); 9] = [
        ("y", parse::USEC_PER_YEAR),
        ("month", parse::USEC_PER_MONTH),
        ("w", parse::USEC_PER_WEEK),
        ("d", parse::USEC_PER_DAY),
        ("h", parse::USEC_PER_HOUR),
        ("min", parse::USEC_PER_MINUTE),
        ("s", USEC_PER_SEC),
        ("ms", USEC_PER_MSEC),
        ("us", 1),
    ];
    if t == USEC_INFINITY {
        return "infinity".to_owned();
    }
    if t == 0 {
        return "0".to_owned();
    }
    let mut out = String::new();
    for (suffix, usec) in TABLE {
        if t == 0 {
            break;
        }
        if t < usec {
            continue;
        }
        let (a, b) = (t / usec, t % usec);
        let space = if out.is_empty() { "" } else { " " };
        // The digits of the unit: 6 for a second, 3 for a millisecond.
        let digits = usec.ilog10() as usize;
        let piece = if t < parse::USEC_PER_MINUTE && b > 0 && digits > 0 {
            t = 0;
            format!("{space}{a}.{b:0digits$}{suffix}")
        } else {
            t = b;
            format!("{space}{a}{suffix}")
        };
        // snprintf() into what is left of 64 bytes.
        let room = 63usize.saturating_sub(out.len());
        out.push_str(piece.get(..piece.len().min(room)).unwrap_or(&piece));
    }
    out
}

/// `cescape_char()`
// port: src/basic/escape.c cescape_char tested=settings_differential
fn cescape_char(c: u8, out: &mut Vec<u8>) {
    let short = match c {
        7 => Some(b'a'),
        8 => Some(b'b'),
        12 => Some(b'f'),
        b'\n' => Some(b'n'),
        b'\r' => Some(b'r'),
        b'\t' => Some(b't'),
        11 => Some(b'v'),
        b'\\' => Some(b'\\'),
        b'"' => Some(b'"'),
        b'\'' => Some(b'\''),
        _ => None,
    };
    match short {
        Some(s) => out.extend_from_slice(&[b'\\', s]),
        None if !(32..127).contains(&c) => {
            out.extend_from_slice(&[b'\\', b'0' + (c >> 6), b'0' + ((c >> 3) & 7), b'0' + (c & 7)]);
        }
        None => out.push(c),
    }
}

/// The length of the UTF-8 sequence at the start of `s`, if it is valid.
fn utf8_char_len(s: &[u8]) -> Option<usize> {
    (1..=4usize.min(s.len())).find(|&n| s.get(..n).is_some_and(|c| n == utf8_len(c) && sd_verified::utf8::utf8_valid(c)))
}

fn utf8_len(c: &[u8]) -> usize {
    match c.first() {
        Some(b) if *b < 0x80 => 1,
        Some(b) if b & 0xE0 == 0xC0 => 2,
        Some(b) if b & 0xF0 == 0xE0 => 3,
        Some(b) if b & 0xF8 == 0xF0 => 4,
        _ => 0,
    }
}

/// `shell_maybe_quote()` without flags.
// port: src/basic/escape.c shell_maybe_quote partial
pub fn shell_maybe_quote(s: &[u8]) -> Vec<u8> {
    const NEED_QUOTES: &[u8] = b" \t\n\r\"\\`$*?['()<>|&;!";
    let mut i = 0;
    while let Some(&c) = s.get(i) {
        let len = utf8_char_len(s.get(i..).unwrap_or_default());
        if c < 32 || c == 127 || len.is_none() || NEED_QUOTES.contains(&c) {
            break;
        }
        i += len.unwrap_or(1);
    }
    if i >= s.len() {
        return s.to_vec();
    }
    let mut out = vec![b'"'];
    out.extend_from_slice(s.get(..i).unwrap_or_default());
    while let Some(&c) = s.get(i) {
        match utf8_char_len(s.get(i..).unwrap_or_default()) {
            Some(1) if c >= 32 && c != 127 => {
                if b"\"\\`$".contains(&c) {
                    out.push(b'\\');
                }
                out.push(c);
                i += 1;
            }
            Some(n) if n > 1 => {
                out.extend_from_slice(s.get(i..i + n).unwrap_or_default());
                i += n;
            }
            _ => {
                cescape_char(c, &mut out);
                i += 1;
            }
        }
    }
    out.push(b'"');
    out
}

/// `bus_print_property()` for one value: what follows `NAME=`, or `None`
/// when `systemctl show` prints no line.
// port: src/shared/bus-print-properties.c bus_print_property partial
fn format_value(name: &str, v: &Value) -> Option<Vec<u8>> {
    let text = |s: String| Some(s.into_bytes());
    match v {
        Value::Bool(b) => text(if *b { "yes" } else { "no" }.to_owned()),
        Value::I32(i) => text(i.to_string()),
        Value::U32(u) if name.ends_with("DirectoryQuota") => text(format!("{}%", scale_to_percent(*u))),
        Value::U32(u) if name.contains("UMask") || name.contains("Mode") => text(format!("{u:04o}")),
        Value::U32(u) => text(u.to_string()),
        Value::Usec(USEC_INFINITY) if name == "ManagedOOMMemoryPressureDurationUSec" => text("[not set]".to_owned()),
        Value::Usec(u) => text(format_timespan(*u)),
        Value::U64(0) if matches!(name, "CPUWeight" | "StartupCPUWeight") => text("idle".to_owned()),
        Value::U64(u) if name == "CoredumpFilter" => text(format!("0x{u:x}")),
        Value::U64(u) if matches!(name, "CapabilityBoundingSet" | "AmbientCapabilities") => {
            Some(capability_set_to_string(*u).into_bytes()).filter(|t| !t.is_empty())
        }
        Value::U64(u) if name == "RestrictNamespaces" => text(if u & NAMESPACE_FLAGS_ALL == 0 {
            "yes".to_owned()
        } else if u & NAMESPACE_FLAGS_ALL == NAMESPACE_FLAGS_ALL {
            "no".to_owned()
        } else {
            NAMESPACES.iter().filter(|(_, f)| u & f == *f).map(|(n, _)| *n).collect::<Vec<_>>().join(" ")
        }),
        Value::U64(u) => {
            let limit = ["MemoryLow", "MemoryMin", "MemoryHigh", "MemoryMax", "MemorySwapMax", "MemoryZSwapMax"]
                .iter()
                .any(|s| name.ends_with(s))
                || name.ends_with("TasksMax")
                || name.starts_with("Limit");
            let weight = matches!(name, "CPUWeight" | "StartupCPUWeight" | "IOWeight" | "StartupIOWeight");
            if *u == u64::MAX && limit {
                text("infinity".to_owned())
            } else if *u == u64::MAX && weight {
                text("[not set]".to_owned())
            } else {
                text(u.to_string())
            }
        }
        Value::Str(s) if s.is_empty() => None,
        Value::Str(s) if s.contains(&b'\n') => text("[unprintable]".to_owned()),
        Value::Str(s) => Some(s.clone()),
        Value::Strv(l) if l.is_empty() => None,
        Value::Strv(l) => Some(l.iter().map(|s| shell_maybe_quote(s)).collect::<Vec<_>>().join(&b' ')),
        // systemctl knows these four as sets; the others are bytes to it.
        Value::CpuSet(bits) if matches!(name, "CPUAffinity" | "NUMAMask" | "AllowedCPUs" | "AllowedMemoryNodes") => {
            Some(cpu_set_to_range_string(&CpuSet { bits: bits.clone() }).into_bytes()).filter(|t| !t.is_empty())
        }
        Value::CpuSet(bits) => {
            let bytes = CpuSet { bits: bits.clone() }.to_bytes();
            Some(bytes.iter().map(|b| format!("{b:02x}")).collect::<String>().into_bytes()).filter(|t| !t.is_empty())
        }
    }
}

/// `cpu_set_to_range_string()`
// port: src/shared/cpu-set-util.c cpu_set_to_range_string tested=settings_differential
fn cpu_set_to_range_string(c: &CpuSet) -> String {
    let ranges: Vec<String> =
        c.ranges().iter().map(|(start, end)| if start == end { start.to_string() } else { format!("{start}-{end}") }).collect();
    ranges.join(" ")
}

/// `parse_range()`: `N` or `N-M`, each as `safe_atou()` reads it.
// port: src/basic/parse-util.c parse_range tested=settings_differential
fn parse_range(t: &[u8]) -> Result<(u32, u32), i32> {
    let flags = AtoFlags { refuse_plus_minus: false, refuse_leading_zero: false, refuse_leading_whitespace: false };
    let number = |s: &[u8]| parse::safe_atou(s, 0, &flags, u64::from(u32::MAX)).map(|v| u32::try_from(v).unwrap_or(u32::MAX));
    let mut rest = Some(t);
    let word = match extract_first_word(&mut rest, Some(b"-"), ExtractFlags::DONT_COALESCE_SEPARATORS) {
        Ok(Some(w)) => w,
        _ => return Err(EINVAL),
    };
    let lower = number(&word)?;
    let upper = match rest {
        None => lower,
        Some([]) => return Err(EINVAL),
        Some(u) => number(u)?,
    };
    Ok((lower, upper))
}

/// `config_parse_cpu_set()` without its target: the set a text names.
/// `critical` is `parse_cpu_set()`: the first bad word fails it. Otherwise
/// each bad word is reported to `warn` and left out. An error means that
/// nothing of the text is taken.
// port: src/shared/cpu-set-util.c config_parse_cpu_set tested=settings_differential
// port: src/shared/cpu-set-util.c parse_cpu_set partial
fn parse_cpu_set(text: &[u8], critical: bool, warn: &mut dyn FnMut(String)) -> Result<CpuSet, ()> {
    let mut set = CpuSet::new();
    let mut p = Some(text);
    loop {
        let word = match extract_first_word(&mut p, Some(b" \t\n\r,"), ExtractFlags::UNQUOTE) {
            Ok(Some(w)) => w,
            Ok(None) => break,
            Err(_) => return Err(()),
        };
        let shown = String::from_utf8_lossy(&word).into_owned();
        let problem = match parse_range(&word) {
            Err(_) => format!("Failed to parse CPU range, ignoring assignment: {shown}"),
            Ok((lower, upper)) if lower > upper => format!("Invalid CPU range ({lower} > {upper}), ignoring assignment: {shown}"),
            Ok((lower, upper)) => match set.add_range(lower as usize, upper as usize) {
                Ok(()) => continue,
                Err(_) => format!("Failed to set CPU(s), ignoring assignment: {shown}"),
            },
        };
        if critical {
            return Err(());
        }
        warn(problem);
    }
    Ok(set)
}

/// `numa_max_node()`: the highest `nodeN` directory, or 1023 when the
/// directory cannot be read.
// port: src/shared/numa-util.c numa_max_node partial
fn numa_max_node() -> usize {
    let Ok(dir) = std::fs::read_dir("/sys/devices/system/node") else {
        return 1023;
    };
    let mut max = 0;
    for entry in dir.flatten() {
        if !entry.file_type().is_ok_and(|t| t.is_dir()) {
            continue;
        }
        let name = entry.file_name();
        let Some(n) = name.as_bytes().strip_prefix(b"node") else { continue };
        if let Ok(node) = parse::safe_atoi(n, i64::from(i32::MIN), i64::from(i32::MAX)) {
            max = max.max(usize::try_from(node).unwrap_or(0));
        }
    }
    max
}

/// `numa_to_cpu_set()`: the CPUs of the nodes in `nodes`, as
/// `/sys/devices/system/node/nodeN/cpulist` lists them, or the `errno`
/// of the first one that cannot be read.
// port: src/shared/numa-util.c numa_to_cpu_set partial
// port: src/shared/numa-util.c numa_node_get_cpus partial
fn numa_to_cpu_set(nodes: &[bool]) -> Result<CpuSet, i32> {
    let mut all = CpuSet::new();
    for (node, _) in nodes.iter().enumerate().filter(|(_, set)| **set) {
        let list = std::fs::read(format!("/sys/devices/system/node/node{node}/cpulist")).map_err(|e| e.raw_os_error().unwrap_or(EINVAL))?;
        let part = if list.is_empty() { CpuSet::new() } else { parse_cpu_set(&list, true, &mut |_| ()).map_err(|()| EINVAL)? };
        all.add_set(&part);
    }
    Ok(all)
}

// ---------------------------------------------------------------------------
// Loading.
// ---------------------------------------------------------------------------

/// What reading one assignment asks of the loop over the file.
enum Flow {
    Continue,
    /// The parser failed with this `errno`: the rest of the file is not
    /// read, and if it is the unit file, the unit is not loaded.
    Stop(i32),
}

struct Loader<'a> {
    unit: Unit,
    scope: Scope,
    facts: Facts,
    files: &'a UnitFiles,
    file: PathBuf,
    line: u32,
    /// `Service.type` is still `_SERVICE_TYPE_INVALID`, and so on: what
    /// the unit files have not set, where upstream keeps track of that.
    start_timeout_defined: bool,
    job_running_timeout_set: bool,
    /// The I/O priority class and data, `IOPRIO_CLASS_BE` and 4 to begin.
    ioprio: (i32, i32),
    /// The directory settings (`StateDirectory=` and its like) with an
    /// entry marked `:ro`.
    read_only_directories: std::collections::BTreeSet<&'static str>,
    /// `Service.refresh_on_reload_flags` and `refresh_on_reload_set`.
    refresh_on_reload_flags: u8,
    refresh_on_reload_set: bool,
    /// The exit statuses and signals of `SuccessExitStatus=` and its like.
    status_sets: BTreeMap<&'static str, (std::collections::BTreeSet<u8>, std::collections::BTreeSet<i32>)>,
}

fn str_value(s: &str) -> Value {
    Value::Str(s.as_bytes().to_vec())
}

impl Loader<'_> {
    fn log(&mut self, severity: Severity, message: String) {
        self.unit.diagnostics.push(Diagnostic { file: self.file.clone(), line: self.line, severity, message });
    }

    fn warn(&mut self, message: String) -> Flow {
        self.log(Severity::Warning, message);
        Flow::Continue
    }

    /// `log_syntax_parse_error()`
    fn parse_error(&mut self, key: &str, value: &[u8]) -> Flow {
        self.warn(format!("Failed to parse {key}={}, ignoring", String::from_utf8_lossy(value)))
    }

    /// An error that fails the unit with `-ENOEXEC`.
    fn fatal(&mut self, message: String) -> Flow {
        self.log(Severity::Error, message);
        Flow::Stop(ENOEXEC)
    }

    fn set(&mut self, prop: &'static str, v: Value) -> Flow {
        self.unit.values.insert(prop, v);
        Flow::Continue
    }

    fn get_str(&self, prop: &str) -> &[u8] {
        match self.unit.values.get(prop) {
            Some(Value::Str(s)) => s,
            _ => b"",
        }
    }

    fn printf(&self, text: &[u8], max: usize, table: Table) -> Result<Vec<u8>, PrintfError> {
        specifier::printf(text, max, table, self.scope, &self.facts)
    }

    /// `unit_full_printf()`
    fn full(&self, text: &[u8]) -> Result<Vec<u8>, PrintfError> {
        self.printf(text, specifier::LONG_LINE_MAX, Table::UnitFull)
    }

    /// `unit_path_printf()`
    // port: src/core/unit-printf.c unit_path_printf tested=settings_differential
    fn path(&self, text: &[u8]) -> Result<Vec<u8>, PrintfError> {
        self.printf(text, specifier::PATH_PRINTF_MAX, Table::UnitFull)
    }

    fn unresolved(&mut self, text: &[u8], e: PrintfError) -> Flow {
        self.warn(format!("Failed to resolve unit specifiers in '{}', ignoring: {e}", String::from_utf8_lossy(text)))
    }

    /// `path_simplify_and_warn()`: the simplified path, or `None` after
    /// logging why it will not do. `fatal` only changes the log level.
    fn simplify_path(&mut self, p: &[u8], key: &str, fatal: bool, non_api_vfs: bool) -> Option<Vec<u8>> {
        self.simplify_path_as(p, key, fatal, non_api_vfs, false)
    }

    /// The same, with `PATH_CHECK_RELATIVE` in place of
    /// `PATH_CHECK_ABSOLUTE` if `relative`.
    // port: src/shared/parse-helpers.c path_simplify_and_warn partial
    fn simplify_path_as(&mut self, p: &[u8], key: &str, fatal: bool, non_api_vfs: bool, relative: bool) -> Option<Vec<u8>> {
        let severity = if fatal { Severity::Error } else { Severity::Warning };
        let complaint = if !sd_verified::utf8::utf8_valid(p) {
            // log_syntax_invalid_utf8() is always an error.
            self.log(Severity::Error, format!("{key}= path is not valid UTF-8"));
            return None;
        } else if !relative && p.first() != Some(&b'/') {
            "is not absolute"
        } else if relative && p.first() == Some(&b'/') {
            "is not relative"
        } else {
            let s = path::simplify(p);
            if !path::is_valid(&s) {
                "has invalid length"
            } else if !path::is_normalized(&s) {
                "is not normalized"
            } else if non_api_vfs && below_api_vfs(&s) {
                "is below API VFS"
            } else {
                return Some(s);
            }
        };
        self.log(severity, format!("{key}= path {complaint}: {}", String::from_utf8_lossy(p)));
        None
    }

    /// The next word of `p`, or `None` at the end or after logging that
    /// the rest cannot be read.
    fn word(&mut self, p: &mut Option<&[u8]>, flags: ExtractFlags, value: &[u8]) -> Option<Vec<u8>> {
        match extract_first_word(p, None, flags) {
            Ok(w) => w,
            Err(e) => {
                self.invalid_syntax(value, e);
                None
            }
        }
    }

    fn invalid_syntax(&mut self, value: &[u8], _e: ExtractError) {
        self.warn(format!("Invalid syntax, ignoring: {}", String::from_utf8_lossy(value)));
    }

    // -- [Unit] -----------------------------------------------------------

    /// `config_parse_unit_description()`
    // port: src/core/load-fragment.c config_parse_unit_description tested=settings_differential
    fn description(&mut self, value: &[u8]) -> Flow {
        let k = match self.full(value) {
            Ok(k) => k,
            Err(e) => return self.unresolved(value, e),
        };
        if !description_is_valid(&k) {
            return self.warn("Unit description contains control characters or invalid UTF-8, ignoring".to_owned());
        }
        self.set("Description", Value::Str(k))
    }

    /// `config_parse_documentation()`, with `config_parse_unit_strv_printf()`
    /// and `config_parse_strv()`.
    // port: src/core/load-fragment.c config_parse_documentation tested=settings_differential
    fn documentation(&mut self, key: &str, value: &[u8]) -> Flow {
        if value.is_empty() {
            return self.set("Documentation", Value::Strv(Vec::new()));
        }
        let k = match self.full(value) {
            Ok(k) => k,
            Err(e) => return self.unresolved(value, e),
        };
        if k.is_empty() {
            // config_parse_strv() resets the list too.
            return self.set("Documentation", Value::Strv(Vec::new()));
        }
        let mut list = match self.unit.values.get("Documentation") {
            Some(Value::Strv(l)) => l.clone(),
            _ => Vec::new(),
        };
        let mut new = Vec::new();
        let mut p = Some(k.as_slice());
        loop {
            match extract_first_word(&mut p, None, ExtractFlags::UNQUOTE | ExtractFlags::RETAIN_ESCAPE) {
                Ok(Some(w)) => new.push(w),
                Ok(None) => break,
                Err(_) => return self.parse_error(key, &k),
            }
        }
        list.extend(new);
        // The whole list is checked again, each time.
        let mut bad = 0;
        list.retain(|a| {
            let ok = documentation_url_is_valid(a);
            bad += usize::from(!ok);
            ok
        });
        for _ in 0..bad {
            self.warn("Invalid URL, ignoring".to_owned());
        }
        self.set("Documentation", Value::Strv(list))
    }

    /// `unit_add_dependency_by_name()` with `UNIT_DEPENDENCY_FILE`, as far
    /// as the name goes: `resolve_template()`, and what
    /// `manager_load_unit_prepare()` and `unit_add_name()` refuse.
    // port: src/core/unit.c unit_add_dependency_by_name partial
    fn add_dependency(&mut self, kinds: &[&'static str], name: &[u8]) -> Result<(), ()> {
        let own = resolve::parse(&self.unit.name);
        let mut name = name.to_vec();
        if let Some(parts) = resolve::parse(&name) {
            if parts.is_template() {
                // The instance of this unit, or its prefix if it has none.
                let instance = match own.as_ref() {
                    Some(o) => match o.at {
                        Some(at) if o.is_instance() => self.unit.name.get(at + 1..o.dot).unwrap_or_default().to_vec(),
                        _ => self.unit.name.get(..o.prefix_len()).unwrap_or_default().to_vec(),
                    },
                    None => Vec::new(),
                };
                name = resolve::replace_instance(&name, &instance).ok_or(())?;
            }
        }
        let parts = resolve::parse(&name).ok_or(())?;
        if parts.is_template() || (parts.is_instance() && !resolve::may_template(parts.ty)) {
            return Err(());
        }
        if name == self.unit.name {
            // "Dependency ...=... is dropped", logged without a line.
            return Ok(());
        }
        for kind in kinds {
            // UNIT_ATOM_BEFORE on a device: ".device units cannot be delayed".
            if *kind == "Before" && name.ends_with(b".device") {
                continue;
            }
            // "Requested dependency OnFailure=… ignored (… units cannot
            // fail)", logged without a line: the types without can_fail.
            if *kind == "OnFailure" && [&b".slice"[..], b".device"].iter().any(|t| self.unit.name.ends_with(t)) {
                continue;
            }
            for k in [kind, "References"] {
                if !self.unit.dependencies.iter().any(|(a, b)| *a == k && *b == name) {
                    self.unit.dependencies.push((k, name.clone()));
                }
            }
        }
        Ok(())
    }

    /// `config_parse_unit_deps()`
    // port: src/core/load-fragment.c config_parse_unit_deps tested=settings_differential
    fn deps(&mut self, kind: &'static str, value: &[u8]) -> Flow {
        let mut p = Some(value);
        while let Some(word) = self.word(&mut p, ExtractFlags::RETAIN_ESCAPE, value) {
            let k = match self.printf(&word, specifier::UNIT_NAME_MAX, Table::UnitName) {
                Ok(k) => k,
                Err(e) => {
                    self.unresolved(&word, e);
                    continue;
                }
            };
            match self.likely_recursive_template_dependency(&k, &word) {
                // Logged at debug level.
                Ok(true) => continue,
                Ok(false) => {}
                Err(()) => {
                    self.warn(format!(
                        "Failed to determine if '{}' is a recursive dependency, ignoring",
                        String::from_utf8_lossy(&k)
                    ));
                    continue;
                }
            }
            if self.add_dependency(&[kind], &k).is_err() {
                self.warn(format!("Failed to add dependency on {}, ignoring", String::from_utf8_lossy(&k)));
            }
        }
        Flow::Continue
    }

    /// `unit_is_likely_recursive_template_dependency()`. The error is the
    /// one of `unit_file_find_fragment()`: too many aliases in a row.
    // port: src/core/load-fragment.c unit_is_likely_recursive_template_dependency tested=settings_differential
    fn likely_recursive_template_dependency(&self, name: &[u8], format: &[u8]) -> Result<bool, ()> {
        let (Some(other), Some(own)) = (resolve::parse(name), resolve::parse(&self.unit.name)) else {
            return Ok(false);
        };
        if !other.is_instance() || other.is_template() {
            return Ok(false);
        }
        let prefix = |n: &[u8], p: &resolve::Parts| n.get(..p.prefix_len()).map(<[u8]>::to_vec);
        if prefix(name, &other) != prefix(&self.unit.name, &own) || other.ty != own.ty {
            return Ok(false);
        }
        // The other unit must come from the same unit file. `path_equal()`
        // takes two units without a unit file for that too: a unit made of
        // drop-ins only (a slice or a device) and an instance name with its
        // prefix. (`systemd-analyze verify` gives every unit it is asked
        // about a fragment path, so it never gets there.)
        let theirs = match self.files.find(name) {
            Ok(r) => r.fragment,
            Err(crate::lookup::LookupError::Loop) => return Err(()),
            Err(_) => return Ok(false),
        };
        if theirs != self.unit.fragment {
            return Ok(false);
        }
        Ok(contains_instance_specifier_superset(format))
    }

    /// `config_parse_unit_mounts_for()`
    // port: src/core/load-fragment.c config_parse_unit_mounts_for tested=settings_differential
    fn mounts_for(&mut self, key: &'static str, value: &[u8]) -> Flow {
        let mut p = Some(value);
        while let Some(word) = self.word(&mut p, ExtractFlags::UNQUOTE, value) {
            let resolved = match self.path(&word) {
                Ok(k) => k,
                Err(e) => {
                    self.unresolved(&word, e);
                    continue;
                }
            };
            let Some(s) = self.simplify_path(&resolved, key, false, false) else {
                continue;
            };
            if !self.unit.mounts_for.iter().any(|(k, q)| *k == key && *q == s) {
                self.unit.mounts_for.push((key, s));
            }
        }
        Flow::Continue
    }

    /// `config_parse_unit_condition_path()` and
    /// `config_parse_unit_condition_string()`
    // port: src/core/load-fragment.c config_parse_unit_condition_path tested=settings_differential
    // port: src/core/load-fragment.c config_parse_unit_condition_string tested=settings_differential
    fn condition(&mut self, key: &str, kind: &'static str, is_path: bool, value: &[u8]) -> Flow {
        let assert = key.starts_with("Assert");
        if value.is_empty() {
            if assert {
                self.unit.asserts.clear();
            } else {
                self.unit.conditions.clear();
            }
            return Flow::Continue;
        }
        let (trigger, negate, at) = parse::condition_prefix(value, !is_path);
        let rest = value.get(at..).unwrap_or_default();
        let parameter = if is_path {
            let p = match self.path(rest) {
                Ok(p) => p,
                Err(e) => return self.unresolved(rest, e),
            };
            match self.simplify_path(&p, key, false, false) {
                Some(s) => s,
                None => return Flow::Continue,
            }
        } else {
            match self.full(rest) {
                Ok(s) => s,
                Err(e) => return self.unresolved(rest, e),
            }
        };
        let c = Condition { kind, trigger, negate, parameter };
        if assert {
            self.unit.asserts.push(c);
        } else {
            self.unit.conditions.push(c);
        }
        Flow::Continue
    }

    // -- Single values ------------------------------------------------------

    /// `config_parse_bool()`; `fatal` is its `ltype`.
    // port: src/shared/conf-parser.c config_parse_bool tested=settings_differential
    fn boolean(&mut self, prop: &'static str, key: &str, fatal: bool, value: &[u8]) -> Flow {
        match parse::parse_boolean(value) {
            Some(b) => self.set(prop, Value::Bool(b)),
            None if fatal => self.fatal(format!("Failed to parse {key}={}", String::from_utf8_lossy(value))),
            None => self.parse_error(key, value),
        }
    }

    /// The functions that `DEFINE_CONFIG_PARSE_ENUM()` makes.
    // port: src/core/load-fragment.c config_parse_service_type tested=settings_differential
    // port: src/core/load-fragment.c config_parse_service_exit_type tested=settings_differential
    // port: src/core/load-fragment.c config_parse_service_restart tested=settings_differential
    // port: src/core/load-fragment.c config_parse_service_restart_mode tested=settings_differential
    // port: src/core/load-fragment.c config_parse_service_timeout_failure_mode tested=settings_differential
    // port: src/core/load-fragment.c config_parse_notify_access tested=settings_differential
    // port: src/core/load-fragment.c config_parse_collect_mode tested=settings_differential
    // port: src/core/load-fragment.c config_parse_job_mode tested=settings_differential
    // port: src/core/load-fragment.c config_parse_protect_system tested=settings_differential
    // port: src/core/load-fragment.c config_parse_protect_home tested=settings_differential
    // port: src/core/load-fragment.c config_parse_private_tmp tested=settings_differential
    // port: src/core/load-fragment.c config_parse_private_users tested=settings_differential
    // port: src/core/load-fragment.c config_parse_private_pids tested=settings_differential
    // port: src/core/load-fragment.c config_parse_private_bpf tested=settings_differential
    // port: src/core/load-fragment.c config_parse_protect_control_groups tested=settings_differential
    // port: src/core/load-fragment.c config_parse_protect_proc tested=settings_differential
    // port: src/core/load-fragment.c config_parse_proc_subset tested=settings_differential
    // port: src/core/load-fragment.c config_parse_exec_keyring_mode tested=settings_differential
    // port: src/core/load-fragment.c config_parse_exec_preserve_mode tested=settings_differential
    // port: src/core/load-fragment.c config_parse_exec_utmp_mode tested=settings_differential
    // port: src/core/load-fragment.c config_parse_oom_policy tested=settings_differential
    // port: src/core/load-fragment.c config_parse_device_policy tested=settings_differential
    // port: src/core/load-fragment.c config_parse_pressure_watch tested=settings_differential
    // port: src/core/load-fragment.c config_parse_managed_oom_preference tested=settings_differential
    // port: src/core/load-fragment.c config_parse_exec_memory_thp tested=settings_differential
    fn enumeration(
        &mut self,
        prop: &'static str,
        key: &str,
        words: &[&'static str],
        boolean: Option<&'static str>,
        value: &[u8],
    ) -> Flow {
        // string_table_lookup_from_string_with_boolean(): the boolean
        // comes first.
        let found = boolean
            .and_then(|yes| {
                parse::parse_boolean(value).map(|b| if b { yes } else { words.first().copied().unwrap_or("no") })
            })
            .or_else(|| words.iter().copied().find(|w| w.as_bytes() == value));
        match found {
            Some(w) => self.set(prop, str_value(w)),
            None => self.parse_error(key, value),
        }
    }

    /// `config_parse_unit_string_printf()` with `config_parse_string()`
    // port: src/core/load-fragment.c config_parse_unit_string_printf tested=settings_differential
    // port: src/shared/conf-parser.c config_parse_string partial
    fn string(&mut self, prop: &'static str, value: &[u8]) -> Flow {
        match self.full(value) {
            Ok(k) => self.set(prop, Value::Str(k)),
            Err(e) => self.unresolved(value, e),
        }
    }

    /// `config_parse_unit_path_printf()` with `config_parse_path()`;
    /// `fatal` is their `ltype`.
    // port: src/core/load-fragment.c config_parse_unit_path_printf tested=settings_differential
    // port: src/shared/conf-parser.c config_parse_path tested=settings_differential
    fn path_setting(&mut self, prop: &'static str, key: &str, fatal: bool, value: &[u8]) -> Flow {
        let k = match self.path(value) {
            Ok(k) => k,
            Err(_) if fatal => {
                return self.fatal(format!("Failed to resolve unit specifiers in '{}'", String::from_utf8_lossy(value)))
            }
            Err(e) => return self.unresolved(value, e),
        };
        if k.is_empty() {
            return self.set(prop, Value::Str(Vec::new()));
        }
        match self.simplify_path(&k, key, fatal, false) {
            Some(s) => self.set(prop, Value::Str(s)),
            None if fatal => Flow::Stop(ENOEXEC),
            None => Flow::Continue,
        }
    }

    // -- [Service] ----------------------------------------------------------

    /// `config_parse_exec()`
    fn exec(&mut self, key: &'static str, value: &[u8]) -> Flow {
        if value.is_empty() {
            self.unit.commands.remove(key);
            return Flow::Continue;
        }
        let line = command::parse_exec(value, self.scope, &self.facts);
        let list = self.unit.commands.entry(key).or_default();
        list.extend(line.commands.into_iter().map(|c| ExecCommand {
            path: c.path,
            argv: c.argv,
            ignore_failure: c.prefix.ignore_failure,
            no_env_expand: c.prefix.no_env_expand,
            fully_privileged: c.prefix.fully_privileged,
            no_setuid: c.prefix.no_setuid,
            via_shell: c.prefix.via_shell,
        }));
        if line.logged {
            let severity = match line.end {
                ExecEnd::Done => Severity::Notice,
                ExecEnd::Ignored => Severity::Warning,
                ExecEnd::Fatal => Severity::Error,
            };
            self.log(severity, format!("{key}= has a command line that cannot be used as written"));
        }
        if line.end == ExecEnd::Fatal {
            Flow::Stop(ENOEXEC)
        } else {
            Flow::Continue
        }
    }

    /// `config_parse_environ()`
    // port: src/core/load-fragment.c config_parse_environ tested=settings_differential
    fn environment(&mut self, value: &[u8]) -> Flow {
        if value.is_empty() {
            return self.set("Environment", Value::Strv(Vec::new()));
        }
        let mut env = match self.unit.values.remove("Environment") {
            Some(Value::Strv(l)) => l,
            _ => Vec::new(),
        };
        let mut p = Some(value);
        while let Some(word) = self.word(&mut p, ExtractFlags::CUNESCAPE | ExtractFlags::UNQUOTE, value) {
            // unit_env_printf()
            let resolved = match self.printf(&word, ARG_MAX, Table::UnitFull) {
                Ok(r) => r,
                Err(e) => {
                    self.unresolved(&word, e);
                    continue;
                }
            };
            if !env_assignment_is_valid(&resolved) {
                self.warn("Invalid environment assignment, ignoring".to_owned());
                continue;
            }
            // strv_env_replace_consume()
            let name_len = resolved.iter().position(|&c| c == b'=').map_or(resolved.len(), |i| i + 1);
            let name = resolved.get(..name_len).unwrap_or_default().to_vec();
            match env.iter_mut().find(|e| e.starts_with(&name)) {
                Some(e) => *e = resolved,
                None => env.push(resolved),
            }
        }
        self.set("Environment", Value::Strv(env))
    }

    /// `config_parse_pass_environ()` and, with `assignments`,
    /// `config_parse_unset_environ()`: a list of variable names (or
    /// assignments too), added to what is there without duplicates.
    // port: src/core/load-fragment.c config_parse_pass_environ tested=settings_differential
    // port: src/core/load-fragment.c config_parse_unset_environ tested=settings_differential
    fn environment_names(&mut self, key: &'static str, assignments: bool, value: &[u8]) -> Flow {
        if value.is_empty() {
            return self.set(key, Value::Strv(Vec::new()));
        }
        let mut list = match self.unit.values.remove(key) {
            Some(Value::Strv(l)) => l,
            _ => Vec::new(),
        };
        let flags = if assignments { ExtractFlags::CUNESCAPE | ExtractFlags::UNQUOTE } else { ExtractFlags::UNQUOTE };
        let mut p = Some(value);
        // What came before a word that cannot be extracted is kept.
        while let Some(word) = self.word(&mut p, flags, value) {
            // unit_env_printf()
            let resolved = match self.printf(&word, ARG_MAX, Table::UnitFull) {
                Ok(r) => r,
                Err(e) => {
                    self.unresolved(&word, e);
                    continue;
                }
            };
            if !env_name_is_valid(&resolved) && !(assignments && env_assignment_is_valid(&resolved)) {
                self.warn(format!("Invalid environment name for {key}, ignoring: {}", String::from_utf8_lossy(&resolved)));
                continue;
            }
            // strv_extend_strv_consume() with filter_duplicates
            if !list.contains(&resolved) {
                list.push(resolved);
            }
        }
        self.set(key, Value::Strv(list))
    }

    /// `slice_load()` and `device_load()`: a slice or a device without a
    /// description is called by its path. A name that has none keeps its
    /// own. A device gets it masked as well, a slice only when loaded.
    // port: src/core/slice.c slice_load partial
    // port: src/core/device.c device_load partial
    fn describe_by_path(&mut self, suffix: &str) {
        let prefix: &[u8] = match suffix {
            "slice" if self.unit.load_state == LoadState::Loaded => b"Slice ",
            "device" => b"",
            _ => return,
        };
        if !self.get_str("Description").is_empty() {
            return;
        }
        if let Ok(path) = name::to_path_bytes(&self.unit.name) {
            self.unit.values.insert("Description", Value::Str([prefix, &path].concat()));
        }
    }

    /// `can_delegate` of the unit's type: services and scopes.
    fn can_delegate(&self) -> bool {
        self.unit.name.ends_with(b".service") || self.unit.name.ends_with(b".scope")
    }

    /// `config_parse_unit_cpu_set()` and, under it, the unit file half of
    /// `config_parse_cpu_set()`: the set is added to what `key` has, and
    /// an empty value takes everything away. The second value is whether
    /// the line was taken (upstream's return value above 0).
    // port: src/core/load-fragment.c config_parse_unit_cpu_set tested=settings_differential
    fn cpu_set(&mut self, key: &'static str, value: &[u8]) -> (Flow, bool) {
        let k = match self.full(value) {
            Ok(k) => k,
            Err(e) => return (self.unresolved(value, e), false),
        };
        if k.is_empty() {
            return (self.set(key, Value::CpuSet(Vec::new())), true);
        }
        let mut warnings = Vec::new();
        let set = match parse_cpu_set(&k, false, &mut |w| warnings.push(w)) {
            Ok(set) => set,
            Err(_) => return (self.parse_error(key, &k), false),
        };
        for w in warnings {
            self.warn(w);
        }
        let merged = match self.unit.values.remove(key) {
            // "if (!c->set)": nothing allocated is not a set yet.
            Some(Value::CpuSet(bits)) if !bits.is_empty() => {
                let mut c = CpuSet { bits };
                c.add_set(&set);
                c
            }
            _ => set,
        };
        (self.set(key, Value::CpuSet(merged.bits)), true)
    }

    /// `config_parse_exec_cpu_affinity()`: `CPUAffinity=`, a set or the
    /// word `numa`, which takes the CPUs of the nodes of `NUMAMask=`.
    // port: src/core/load-fragment.c config_parse_exec_cpu_affinity tested=settings_differential
    fn cpu_affinity(&mut self, value: &[u8]) -> Flow {
        if value == b"numa" {
            self.set("CPUAffinityFromNUMA", Value::Bool(true));
            return self.set("CPUAffinity", Value::CpuSet(Vec::new()));
        }
        let (flow, taken) = self.cpu_set("CPUAffinity", value);
        if taken {
            self.set("CPUAffinityFromNUMA", Value::Bool(false));
        }
        flow
    }

    /// `config_parse_numa_mask()`: `NUMAMask=`, a set of nodes or `all`,
    /// which replaces what is there with every node up to the highest one
    /// the host has.
    // port: src/core/load-fragment.c config_parse_numa_mask tested=settings_differential
    // port: src/shared/numa-util.c numa_mask_add_all tested=settings_differential
    fn numa_mask(&mut self, value: &[u8]) -> Flow {
        if value == b"all" {
            let mut c = CpuSet::new();
            if c.add_range(0, numa_max_node()).is_err() {
                self.warn("Failed to create NUMA mask representing \"all\" NUMA nodes, ignoring".to_owned());
            }
            return self.set("NUMAMask", Value::CpuSet(c.bits));
        }
        self.cpu_set("NUMAMask", value).0
    }

    /// `config_parse_colon_separated_paths()`: `ExecSearchPath=`. The
    /// first entry that will not do ends the line; the ones before it stay.
    // port: src/core/load-fragment.c config_parse_colon_separated_paths tested=settings_differential
    fn colon_separated_paths(&mut self, key: &'static str, value: &[u8]) -> Flow {
        if value.is_empty() {
            return self.set(key, Value::Strv(Vec::new()));
        }
        let mut list = match self.unit.values.remove(key) {
            Some(Value::Strv(l)) => l,
            _ => Vec::new(),
        };
        let mut p = Some(value);
        loop {
            let word = match extract_first_word(&mut p, Some(b":"), ExtractFlags::DONT_COALESCE_SEPARATORS) {
                Ok(Some(w)) => w,
                Ok(None) => break,
                Err(_) => {
                    self.warn(format!("Failed to extract first word, ignoring: {}", String::from_utf8_lossy(value)));
                    break;
                }
            };
            let k = match self.path(&word) {
                Ok(k) => k,
                Err(e) => {
                    self.unresolved(&word, e);
                    break;
                }
            };
            match self.simplify_path(&k, key, false, false) {
                Some(path) => list.push(path),
                None => break,
            }
        }
        self.set(key, Value::Strv(list))
    }

    /// `config_parse_log_namespace()`
    // port: src/core/load-fragment.c config_parse_log_namespace tested=settings_differential
    fn log_namespace(&mut self, value: &[u8]) -> Flow {
        if value.is_empty() {
            return self.set("LogNamespace", Value::Str(Vec::new()));
        }
        let k = match self.printf(value, NAME_MAX, Table::UnitFull) {
            Ok(k) => k,
            Err(e) => return self.unresolved(value, e),
        };
        if !log_namespace_name_valid(&k) {
            return self.warn(format!("Specified log namespace name is not valid, ignoring: {}", String::from_utf8_lossy(&k)));
        }
        self.set("LogNamespace", Value::Str(k))
    }

    /// `config_parse_service_refresh_on_reload()`. The flags are kept in
    /// the loader until `service_add_extras()` has had its say.
    // port: src/core/load-fragment.c config_parse_service_refresh_on_reload tested=settings_differential
    fn refresh_on_reload(&mut self, key: &str, value: &[u8]) -> Flow {
        if value.is_empty() {
            // The flags stay; only "set" goes.
            self.refresh_on_reload_set = false;
            return Flow::Continue;
        }
        if let Some(b) = parse::parse_boolean(value) {
            self.refresh_on_reload_flags = if b { REFRESH_ALL } else { 0 };
            self.refresh_on_reload_set = true;
            return self.set("RefreshOnReload", Value::Strv(refresh_on_reload_to_strv(self.refresh_on_reload_flags)));
        }
        let (invert, names) = match value.strip_prefix(b"~") {
            Some(rest) => (true, rest),
            None => (false, value),
        };
        let Some(f) = refresh_on_reload_from_string_many(names) else {
            return self.parse_error(key, names);
        };
        if !self.refresh_on_reload_set {
            self.refresh_on_reload_flags = if invert { REFRESH_DEFAULT & !f } else { f };
        } else if invert {
            self.refresh_on_reload_flags &= !f;
        } else {
            self.refresh_on_reload_flags |= f;
        }
        self.refresh_on_reload_set = true;
        // A unit that fails to load shows the flags as they were read.
        self.set("RefreshOnReload", Value::Strv(refresh_on_reload_to_strv(self.refresh_on_reload_flags)))
    }

    /// `config_parse_unit_env_file()`
    // port: src/core/load-fragment.c config_parse_unit_env_file tested=settings_differential
    fn environment_file(&mut self, key: &str, value: &[u8]) -> Flow {
        if value.is_empty() {
            self.unit.environment_files.clear();
            return Flow::Continue;
        }
        let n = match self.path(value) {
            Ok(n) => n,
            Err(e) => return self.unresolved(value, e),
        };
        let optional = n.first() == Some(&b'-');
        let p = if optional { n.get(1..).unwrap_or_default() } else { &n };
        if let Some(s) = self.simplify_path(p, key, false, false) {
            self.unit.environment_files.push((s, optional));
        }
        Flow::Continue
    }

    /// `config_parse_user_group_compat()`
    // port: src/core/load-fragment.c config_parse_user_group_compat tested=settings_differential
    fn user_group(&mut self, prop: &'static str, value: &[u8]) -> Flow {
        if value.is_empty() {
            return self.set(prop, Value::Str(Vec::new()));
        }
        let k = match self.full(value) {
            Ok(k) => k,
            Err(_) => return self.fatal("Failed to resolve unit specifiers".to_owned()),
        };
        if !valid_user_group_name(&k) {
            return self.fatal("Invalid user/group name or numeric ID".to_owned());
        }
        if prop == "User" && k == b"nobody" {
            self.log(Severity::Notice, "Special user nobody configured, this is not safe!".to_owned());
        }
        self.set(prop, Value::Str(k))
    }

    /// `config_parse_user_group_strv_compat()`
    // port: src/core/load-fragment.c config_parse_user_group_strv_compat tested=settings_differential
    fn user_group_list(&mut self, prop: &'static str, value: &[u8]) -> Flow {
        if value.is_empty() {
            return self.set(prop, Value::Strv(Vec::new()));
        }
        let mut list = match self.unit.values.remove(prop) {
            Some(Value::Strv(l)) => l,
            _ => Vec::new(),
        };
        let mut p = Some(value);
        let flow = loop {
            let word = match extract_first_word(&mut p, None, ExtractFlags::NONE) {
                Ok(Some(w)) => w,
                Ok(None) => break Flow::Continue,
                Err(_) => break self.fatal("Invalid syntax".to_owned()),
            };
            let k = match self.full(&word) {
                Ok(k) => k,
                Err(_) => break self.fatal("Failed to resolve unit specifiers".to_owned()),
            };
            if !valid_user_group_name(&k) {
                break self.fatal("Invalid user/group name or numeric ID".to_owned());
            }
            list.push(k);
        };
        self.unit.values.insert(prop, Value::Strv(list));
        flow
    }

    /// `config_parse_working_directory()`
    // port: src/core/load-fragment.c config_parse_working_directory tested=settings_differential
    fn working_directory(&mut self, key: &str, value: &[u8]) -> Flow {
        if value.is_empty() {
            self.unit.values.remove("WorkingDirectory");
            return Flow::Continue;
        }
        let missing_ok = value.first() == Some(&b'-');
        let rest = if missing_ok { value.get(1..).unwrap_or_default() } else { value };
        let dir = if rest == b"~" {
            b"~".to_vec()
        } else {
            let k = match self.path(rest) {
                Ok(k) => k,
                Err(e) if missing_ok => return self.unresolved(rest, e),
                Err(_) => return self.fatal("Failed to resolve unit specifiers in working directory path".to_owned()),
            };
            match self.simplify_path(&k, key, !missing_ok, false) {
                Some(s) => s,
                None if missing_ok => return Flow::Continue,
                None => return Flow::Stop(ENOEXEC),
            }
        };
        // The property has a "!" in front of a directory that may be missing.
        let shown = if missing_ok { [b"!".as_slice(), &dir].concat() } else { dir };
        self.set("WorkingDirectory", Value::Str(shown))
    }

    /// `config_parse_pid_file()`
    // port: src/core/load-fragment.c config_parse_pid_file tested=settings_differential
    fn pid_file(&mut self, key: &str, value: &[u8]) -> Flow {
        if value.is_empty() {
            return self.set("PIDFile", Value::Str(Vec::new()));
        }
        let k = match self.path(value) {
            Ok(k) => k,
            Err(e) => return self.unresolved(value, e),
        };
        // A relative path is below the runtime directory.
        let n = if k.first() == Some(&b'/') {
            k
        } else {
            let runtime: &[u8] = if self.scope == Scope::System { b"/run" } else { &self.facts.runtime_dir };
            [runtime, b"/", &k].concat()
        };
        let Some(mut n) = self.simplify_path(&n, key, false, true) else {
            // Upstream returns path_simplify_and_warn()'s -EINVAL here,
            // which ends the reading of the file.
            return Flow::Stop(EINVAL);
        };
        // patch_var_run()
        if let Some(rest) = path::startswith(&n, b"/var/run/") {
            let z = [b"/run/".as_slice(), rest].concat();
            self.log(Severity::Notice, format!("{key}= references a path below legacy directory /var/run/"));
            n = z;
        }
        self.set("PIDFile", Value::Str(n))
    }

    /// `config_parse_bus_name()`
    // port: src/core/load-fragment.c config_parse_bus_name tested=settings_differential
    fn bus_name(&mut self, value: &[u8]) -> Flow {
        let k = match self.printf(value, BUS_NAME_MAX, Table::UnitFull) {
            Ok(k) => k,
            Err(e) => return self.unresolved(value, e),
        };
        if !bus_service_name_is_valid(&k) {
            return self.warn("Invalid bus name, ignoring".to_owned());
        }
        self.set("BusName", Value::Str(k))
    }

    /// `config_parse_exec_input()` and `config_parse_exec_output()`
    // port: src/core/load-fragment.c config_parse_exec_input tested=settings_differential
    // port: src/core/load-fragment.c config_parse_exec_output tested=settings_differential
    fn stdio(&mut self, key: &'static str, value: &[u8]) -> Flow {
        let input = key == "StandardInput";
        let (file_prop, fd_prop): (&'static str, &'static str) = match key {
            "StandardInput" => ("StandardInputFile", "StandardInputFileDescriptorName"),
            "StandardOutput" => ("StandardOutputFile", "StandardOutputFileDescriptorName"),
            _ => ("StandardErrorFile", "StandardErrorFileDescriptorName"),
        };
        let prefixes: &[&str] = if input { &["file"] } else { &["file", "append", "truncate"] };
        if let Some(n) = value.strip_prefix(b"fd:") {
            let resolved = match self.printf(n, specifier::FDNAME_MAX, Table::UnitFull) {
                Ok(r) => r,
                Err(e) => return self.unresolved(n, e),
            };
            if !fdname_is_valid(&resolved) {
                return self.warn("Invalid file descriptor name, ignoring".to_owned());
            }
            self.unit.values.insert(fd_prop, Value::Str(resolved));
            if !input {
                self.unit.values.remove(file_prop);
            }
            return self.set(key, str_value("fd"));
        }
        if !input && (value == b"syslog" || value == b"syslog+console") {
            self.log(Severity::Notice, format!("Standard output type {} is obsolete", String::from_utf8_lossy(value)));
            self.unit.values.remove(file_prop);
            return self.set(key, str_value(if value == b"syslog" { "journal" } else { "journal+console" }));
        }
        for kind in prefixes {
            let Some(n) = value.strip_prefix(kind.as_bytes()).and_then(|v| v.strip_prefix(b":")) else {
                continue;
            };
            let resolved = match self.path(n) {
                Ok(r) => r,
                Err(e) => return self.unresolved(n, e),
            };
            let Some(s) = self.simplify_path(&resolved, key, true, false) else {
                return Flow::Continue;
            };
            self.unit.values.insert(file_prop, Value::Str(s));
            return self.set(key, str_value(kind));
        }
        let words = if input { EXEC_INPUTS } else { EXEC_OUTPUTS };
        match words.iter().copied().find(|w| w.as_bytes() == value) {
            Some(w) => {
                if !input {
                    self.unit.values.remove(file_prop);
                }
                self.set(key, str_value(w))
            }
            None => self.parse_error(key, value),
        }
    }

    /// `config_parse_service_sockets()`
    // port: src/core/load-fragment.c config_parse_service_sockets tested=settings_differential
    fn sockets(&mut self, value: &[u8]) -> Flow {
        let mut p = Some(value);
        loop {
            let word = match extract_first_word(&mut p, None, ExtractFlags::NONE) {
                Ok(Some(w)) => w,
                Ok(None) => return Flow::Continue,
                Err(_) => return self.warn("Trailing garbage in sockets, ignoring".to_owned()),
            };
            let k = match self.printf(&word, specifier::UNIT_NAME_MAX, Table::UnitName) {
                Ok(k) => k,
                Err(e) => {
                    self.unresolved(&word, e);
                    continue;
                }
            };
            if !k.ends_with(b".socket") {
                self.warn("Unit must be of type socket, ignoring".to_owned());
                continue;
            }
            if self.add_dependency(&["Wants", "After"], &k).is_err() {
                self.warn("Failed to add dependency, ignoring".to_owned());
            }
            if self.add_dependency(&["TriggeredBy"], &k).is_err() {
                self.warn("Failed to add dependency, ignoring".to_owned());
            }
        }
    }

    /// One assignment: what the function the table names for it does.
    // port: src/shared/conf-parser.c config_parse_tristate tested=settings_differential
    // port: src/core/load-fragment.c config_parse_job_mode_isolate tested=settings_differential
    // port: src/shared/conf-parser.c config_parse_warn_compat tested=settings_differential
    // port: src/core/load-fragment.c config_parse_job_timeout_sec tested=settings_differential
    // port: src/core/load-fragment.c config_parse_job_running_timeout_sec tested=settings_differential
    // port: src/core/load-fragment.c config_parse_emergency_action tested=settings_differential
    // port: src/core/load-fragment.c config_parse_reboot_parameter tested=settings_differential
    // port: src/shared/conf-parser.c config_parse_sec tested=settings_differential
    // port: src/shared/conf-parser.c config_parse_sec_fix_0 tested=settings_differential
    // port: src/core/load-fragment.c config_parse_service_timeout tested=settings_differential
    // port: src/core/load-fragment.c config_parse_service_timeout_abort tested=settings_differential
    // port: src/shared/conf-parser.c config_parse_unsigned tested=settings_differential
    // port: src/core/load-fragment.c config_parse_exit_status tested=settings_differential
    // port: src/shared/conf-parser.c config_parse_mode tested=settings_differential
    // port: src/shared/conf-parser.c config_parse_signal tested=settings_differential
    // port: src/core/load-fragment.c config_parse_kill_mode tested=settings_differential
    // port: src/core/load-fragment.c config_parse_exec_nice tested=settings_differential
    // port: src/core/load-fragment.c config_parse_exec_oom_score_adjust tested=settings_differential
    // port: src/core/load-fragment.c config_parse_exec_io_class tested=settings_differential
    // port: src/core/load-fragment.c config_parse_exec_io_priority tested=settings_differential
    // port: src/core/load-fragment.c config_parse_obsolete_unit_deps tested=settings_differential
    // port: src/core/load-fragment.c config_parse_tty_size tested=settings_differential
    // port: src/core/load-fragment.c config_parse_cg_cpu_weight tested=settings_differential
    // port: src/core/load-fragment.c config_parse_cg_weight tested=settings_differential
    // port: src/shared/conf-parser.c config_parse_sec_def_infinity tested=settings_differential
    // port: src/basic/time-util.c parse_sec_def_infinity tested=settings_differential
    // port: src/core/load-fragment.c config_parse_managed_oom_mem_pressure_limit tested=settings_differential
    // port: src/core/load-fragment.c config_parse_managed_oom_mem_pressure_duration_sec tested=settings_differential
    // port: src/core/load-fragment.c config_parse_cpuset_partition tested=settings_differential
    // port: src/core/load-fragment.c config_parse_numa_policy tested=settings_differential
    // port: src/core/load-fragment.c config_parse_exec_cpu_sched_prio tested=settings_differential
    // port: src/core/load-fragment.c config_parse_exec_secure_bits tested=settings_differential
    // port: src/core/load-fragment.c config_parse_exec_mount_propagation_flag tested=settings_differential
    // port: src/basic/mountpoint-util.c mount_propagation_flag_from_string tested=settings_differential
    // port: src/core/load-fragment.c config_parse_exec_coredump_filter tested=settings_differential
    // port: src/core/load-fragment.c config_parse_exec_quota tested=settings_differential
    // port: src/core/load-fragment.c config_parse_delegate_subgroup tested=settings_differential
    // port: src/core/load-fragment.c config_parse_concurrency_max tested=settings_differential
    fn apply(&mut self, item: &'static Item, value: &[u8]) -> Flow {
        let key = item.key;
        match item.parser {
            "config_parse_unit_description" => self.description(value),
            "config_parse_documentation" => self.documentation(key, value),
            "config_parse_unit_deps" => match dependency_name(item.ltype) {
                Some(kind) => self.deps(kind, value),
                None => Flow::Continue,
            },
            "config_parse_obsolete_unit_deps" => {
                self.log(Severity::Warning, format!("Unit dependency type {key}= is obsolete"));
                match dependency_name(item.ltype) {
                    Some(kind) => self.deps(kind, value),
                    None => Flow::Continue,
                }
            }
            "config_parse_unit_mounts_for" => self.mounts_for(key, value),
            "config_parse_unit_condition_path" | "config_parse_unit_condition_string" => {
                match condition_name(item.ltype) {
                    Some(kind) => self.condition(key, kind, item.parser.ends_with("path"), value),
                    None => Flow::Continue,
                }
            }
            "config_parse_bool" => {
                self.boolean(key, key, item.ltype == "true", value)
            }
            "config_parse_tristate" => {
                if value.is_empty() {
                    self.unit.values.remove(key);
                    return Flow::Continue;
                }
                match parse::parse_boolean(value) {
                    Some(b) => self.set(key, Value::Bool(b)),
                    None => self.parse_error(key, value),
                }
            }
            "config_parse_job_mode_isolate" => match parse::parse_boolean(value) {
                // "OnFailureIsolate is deprecated", logged without a line.
                Some(b) => self.set("OnFailureJobMode", str_value(if b { "isolate" } else { "replace" })),
                None => self.parse_error(key, value),
            },
            "config_parse_warn_compat" => {
                if item.ltype != "DISABLED_CONFIGURATION" {
                    self.log(Severity::Notice, format!("Support for option {key}= has been removed and it is ignored"));
                }
                Flow::Continue
            }
            "config_parse_job_timeout_sec" => match parse::parse_sec_fix_0(value) {
                Ok(u) => {
                    if !self.job_running_timeout_set {
                        self.unit.values.insert("JobRunningTimeoutUSec", Value::Usec(u));
                    }
                    self.set("JobTimeoutUSec", Value::Usec(u))
                }
                Err(_) => self.parse_error(key, value),
            },
            "config_parse_job_running_timeout_sec" => match parse::parse_sec_fix_0(value) {
                Ok(u) => {
                    self.job_running_timeout_set = true;
                    self.set("JobRunningTimeoutUSec", Value::Usec(u))
                }
                Err(_) => self.parse_error(key, value),
            },
            "config_parse_emergency_action" => match EMERGENCY_ACTIONS.iter().position(|a| a.as_bytes() == value) {
                Some(i) if self.scope != Scope::System && i > 2 => {
                    self.warn(format!("{key}= specified as user mode action, ignoring"))
                }
                Some(i) => self.set(key, str_value(EMERGENCY_ACTIONS.get(i).copied().unwrap_or("none"))),
                None => self.parse_error(key, value),
            },
            "config_parse_reboot_parameter" => {
                let k = match self.full(value) {
                    Ok(k) => k,
                    Err(e) => return self.unresolved(value, e),
                };
                if !ascii_is_valid(&k) || k.len() > command::NAME_MAX {
                    return self.warn("Invalid reboot parameter, ignoring.".to_owned());
                }
                self.set(key, Value::Str(k))
            }
            "config_parse_sec" => {
                let prop = sec_property(key);
                match parse::parse_sec(value) {
                    Ok(u) => self.set(prop, Value::Usec(u)),
                    Err(_) => self.parse_error(key, value),
                }
            }
            "config_parse_sec_fix_0" => match parse::parse_sec_fix_0(value) {
                Ok(u) => self.set(sec_property(key), Value::Usec(u)),
                Err(_) => self.parse_error(key, value),
            },
            "config_parse_service_timeout" => match parse::parse_sec_fix_0(value) {
                Ok(u) => {
                    self.start_timeout_defined = true;
                    if key == "TimeoutSec" {
                        self.unit.values.insert("TimeoutStopUSec", Value::Usec(u));
                    }
                    self.set("TimeoutStartUSec", Value::Usec(u))
                }
                Err(_) => self.parse_error(key, value),
            },
            "config_parse_service_timeout_abort" => {
                if value.is_empty() {
                    self.unit.values.remove("TimeoutAbortUSec");
                    return Flow::Continue;
                }
                match parse::parse_sec(value) {
                    Ok(u) => self.set("TimeoutAbortUSec", Value::Usec(u)),
                    Err(_) => self.parse_error(key, value),
                }
            }
            // config_parse_concurrency_max(): no limit, or a number.
            "config_parse_concurrency_max" if value.is_empty() || value == b"infinity" => self.set(key, Value::U32(u32::MAX)),
            "config_parse_unsigned" | "config_parse_concurrency_max" => match atou(value, u64::from(u32::MAX)) {
                Ok(u) => self.set(
                    key,
                    Value::U32(u as u32),
                ),
                Err(_) => self.parse_error(key, value),
            },
            "config_parse_exit_status" => {
                if value.is_empty() {
                    self.unit.values.remove(key);
                    return Flow::Continue;
                }
                match atou(value, 255) {
                    Ok(u) => self.set(key, Value::I32(u as i32)),
                    Err(_) => self.parse_error(key, value),
                }
            }
            "config_parse_mode" => match parse::parse_mode(value) {
                Ok(m) => self.set(key, Value::U32(m)),
                Err(_) => self.parse_error(key, value),
            },
            "config_parse_signal" => match signal_from_string(value) {
                Ok(n) => self.set(key, Value::I32(n)),
                Err(_) => self.parse_error(key, value),
            },
            "config_parse_kill_mode" => {
                if value.is_empty() {
                    return self.set(key, str_value("control-group"));
                }
                match ["control-group", "process", "mixed", "none"].into_iter().find(|w| w.as_bytes() == value) {
                    Some(w) => {
                        if w == "none" {
                            self.log(Severity::Warning, "Unit uses KillMode=none.".to_owned());
                        }
                        self.set(key, str_value(w))
                    }
                    None => self.parse_error(key, value),
                }
            }
            "config_parse_unit_string_printf" => self.string(key, value),
            "config_parse_unit_path_printf" => self.path_setting(key, key, item.ltype == "true", value),
            "config_parse_exec" => match exec_key(item.ltype) {
                Some(k) => self.exec(k, value),
                None => Flow::Continue,
            },
            "config_parse_environ" => self.environment(value),
            "config_parse_pass_environ" => self.environment_names(key, false, value),
            "config_parse_unit_cpu_set" => self.cpu_set(key, value).0,
            "config_parse_exec_cpu_affinity" => self.cpu_affinity(value),
            "config_parse_numa_mask" => self.numa_mask(value),
            "config_parse_unset_environ" => self.environment_names(key, true, value),
            "config_parse_colon_separated_paths" => self.colon_separated_paths(key, value),
            "config_parse_log_namespace" => self.log_namespace(value),
            "config_parse_personality" => {
                // personality_from_string(): the architecture this was
                // built for, or its 32-bit one.
                if value.is_empty() {
                    self.set(key, Value::Str(Vec::new()))
                } else if personality_is_known(value) {
                    self.set(key, Value::Str(value.to_vec()))
                } else {
                    self.parse_error(key, value)
                }
            }
            "config_parse_service_refresh_on_reload" => self.refresh_on_reload(key, value),
            "config_parse_unit_env_file" => self.environment_file(key, value),
            "config_parse_user_group_compat" => self.user_group(key, value),
            "config_parse_user_group_strv_compat" => self.user_group_list(key, value),
            "config_parse_working_directory" => self.working_directory(key, value),
            "config_parse_pid_file" => self.pid_file(key, value),
            "config_parse_bus_name" => self.bus_name(value),
            "config_parse_exec_input" | "config_parse_exec_output" => self.stdio(key, value),
            "config_parse_service_sockets" => self.sockets(value),
            "config_parse_exec_nice" => {
                if value.is_empty() {
                    self.unit.values.remove(key);
                    return Flow::Continue;
                }
                match atoi(value) {
                    Ok(n) if (-20..20).contains(&n) => self.set(key, Value::I32(n)),
                    Ok(_) | Err(ERANGE) => self.warn("Nice priority out of range, ignoring".to_owned()),
                    Err(_) => self.parse_error(key, value),
                }
            }
            "config_parse_exec_oom_score_adjust" => {
                if value.is_empty() {
                    self.unit.values.remove(key);
                    return Flow::Continue;
                }
                match atoi(value) {
                    Ok(n) if (-1000..=1000).contains(&n) => self.set(key, Value::I32(n)),
                    Ok(_) | Err(ERANGE) => self.warn("OOM score adjust value out of range, ignoring".to_owned()),
                    Err(_) => self.parse_error(key, value),
                }
            }
            "config_parse_exec_io_class" | "config_parse_exec_io_priority" => {
                if value.is_empty() {
                    self.ioprio = (2, 4);
                    self.unit.values.remove("IOSchedulingClass");
                    self.unit.values.remove("IOSchedulingPriority");
                    return Flow::Continue;
                }
                if key == "IOSchedulingClass" {
                    // ioprio_class_from_string(): a name, or a number up to 7.
                    let class = ["none", "realtime", "best-effort", "idle"]
                        .iter()
                        .position(|w| w.as_bytes() == value)
                        .and_then(|i| i32::try_from(i).ok())
                        .or_else(|| atou(value, 7).ok().and_then(|u| i32::try_from(u).ok()));
                    match class {
                        Some(c) => self.ioprio.0 = c,
                        None => return self.parse_error(key, value),
                    }
                } else {
                    // ioprio_parse_priority()
                    match atoi(value) {
                        Ok(n) if (0..8).contains(&n) => self.ioprio.1 = n,
                        _ => return self.parse_error(key, value),
                    }
                }
                // ioprio_normalize(): class none is best-effort with priority 4.
                if self.ioprio.0 == 0 {
                    self.ioprio = (2, 4);
                }
                self.unit.values.insert("IOSchedulingClass", Value::I32(self.ioprio.0));
                self.set("IOSchedulingPriority", Value::I32(self.ioprio.1))
            }
            "config_parse_delegate" | "config_parse_delegate_subgroup" if !self.can_delegate() => {
                self.warn(format!("{key}= setting not supported for this unit type, ignoring."))
            }
            "config_parse_delegate" => self.delegate(value),
            "config_parse_capability_set" => self.capability_set(key, value),
            "config_parse_namespace_flags" => self.namespace_flags(key, value),
            "config_parse_set_status" => self.set_status(key, value),
            "config_parse_memory_limit" => self.memory_limit(key, value),
            "config_parse_tasks_max" => self.tasks_max(value),
            "config_parse_rlimit" => self.rlimit(key, value),
            "config_parse_protect_hostname" => self.protect_hostname(key, value),
            "config_parse_namespace_path_strv" => self.namespace_paths(key, value),
            "config_parse_exec_directories" => self.exec_directories(key, value),
            "config_parse_load_credential" | "config_parse_import_credential" => self.credential(key, value),
            "config_parse_log_level" | "config_parse_log_facility" => self.log_priority(key, value),
            "config_parse_tty_size" => {
                if value.is_empty() {
                    self.unit.values.remove(key);
                    return Flow::Continue;
                }
                match atou(value, u64::from(u32::MAX)) {
                    Ok(u) => self.set(key, Value::U32(u as u32)),
                    Err(_) => self.parse_error(key, value),
                }
            }
            "config_parse_cg_cpu_weight" | "config_parse_cg_weight" => {
                match cg_weight_parse(value, item.parser == "config_parse_cg_cpu_weight") {
                    Ok(w) => self.set(key, Value::U64(w)),
                    Err(_) => self.parse_error(key, value),
                }
            }
            "config_parse_cpu_quota" => self.cpu_quota(value),
            "config_parse_sec_def_infinity" => {
                // parse_sec_def_infinity(): nothing at all is no limit.
                let parsed = if value.is_empty() { Ok(USEC_INFINITY) } else { parse::parse_sec(value) };
                match parsed {
                    Ok(u) => self.set(sec_property(key), Value::Usec(u)),
                    Err(_) => self.parse_error(key, value),
                }
            }
            "config_parse_managed_oom_mem_pressure_limit" => {
                if value.is_empty() {
                    return self.set(key, Value::U32(0));
                }
                match parse_permyriad(value) {
                    Ok(r) => self.set(key, Value::U32(scale_from_permyriad(r))),
                    Err(_) => self.parse_error(key, value),
                }
            }
            "config_parse_managed_oom_mem_pressure_duration_sec" => {
                if value.is_empty() {
                    return self.set("ManagedOOMMemoryPressureDurationUSec", Value::Usec(USEC_INFINITY));
                }
                match parse::parse_sec(value) {
                    Ok(u) if u < USEC_PER_SEC || u == USEC_INFINITY => self.warn(format!(
                        "{key}= must be at least 1s and less than infinity, ignoring: {}",
                        String::from_utf8_lossy(value)
                    )),
                    Ok(u) => self.set("ManagedOOMMemoryPressureDurationUSec", Value::Usec(u)),
                    Err(_) => self.parse_error(key, value),
                }
            }
            "config_parse_cpuset_partition" | "config_parse_numa_policy" => {
                // DEFINE_CONFIG_PARSE_ENUM_WITH_DEFAULT(): nothing is the default.
                if value.is_empty() {
                    self.unit.values.remove(key);
                    return Flow::Continue;
                }
                let words = if key == "NUMAPolicy" { MPOL } else { &["member", "root", "isolated"] };
                self.enumeration(key, key, words, None, value)
            }
            "config_parse_exec_cpu_sched_policy" => self.cpu_sched_policy(key, value),
            "config_parse_exec_cpu_sched_prio" => match atoi(value) {
                Ok(i) if (0..=99).contains(&i) => self.set(key, Value::I32(i)),
                Ok(_) => self.warn(format!(
                    "CPU scheduling priority is out of range, ignoring: {}",
                    String::from_utf8_lossy(value)
                )),
                Err(_) => self.parse_error(key, value),
            },
            "config_parse_exec_secure_bits" => {
                let bits = secure_bits_from_string(value);
                self.set(key, Value::I32(bits))
            }
            "config_parse_exec_mount_propagation_flag" => {
                // mount_propagation_flag_from_string()
                match ["", "shared", "slave", "private"].into_iter().find(|w| w.as_bytes() == value) {
                    Some(w) => self.set(key, str_value(w)),
                    None => self.parse_error(key, value),
                }
            }
            "config_parse_exec_coredump_filter" => {
                if value.is_empty() {
                    self.unit.values.remove(key);
                    return Flow::Continue;
                }
                match coredump_filter_mask_from_string(value) {
                    Ok(f) => {
                        let current = match self.unit.values.get(key) {
                            Some(Value::U64(c)) => *c,
                            _ => 0,
                        };
                        self.set(key, Value::U64(current | f))
                    }
                    Err(_) => self.parse_error(key, value),
                }
            }
            "config_parse_exec_quota" => {
                if value.is_empty() || value == b"off" {
                    self.unit.values.remove(key);
                    return Flow::Continue;
                }
                // Parts of the file system first, then a size.
                match parse_permyriad(value) {
                    Ok(r) => self.set(key, Value::U32(scale_from_permyriad(r))),
                    Err(_) => match parse::parse_size(value, true) {
                        // The largest size is the mark of "no size": the
                        // quota is then shown as its scale, which was
                        // left at all of the file system.
                        Ok(u64::MAX) => self.set(key, Value::U32(u32::MAX)),
                        Ok(bytes) => self.set(key, Value::U64(bytes)),
                        Err(_) => self.parse_error(key, value),
                    },
                }
            }
            "config_parse_delegate_subgroup" => {
                if value.is_empty() {
                    self.unit.values.remove(key);
                    return Flow::Continue;
                }
                if cg_needs_escape(value) {
                    return self.warn(format!("Invalid control group name, ignoring: {}", String::from_utf8_lossy(value)));
                }
                self.set(key, Value::Str(value.to_vec()))
            }
            "NULL" => self.install(key, value),
            parser => match ENUMS.iter().find(|(p, _, _)| *p == parser) {
                Some((_, words, boolean)) => self.enumeration(key, key, words, *boolean, value),
                None => Flow::Continue,
            },
        }
    }

    /// `config_parse_log_level()` for `SyslogLevel=` and `LogLevelMax=`,
    /// `config_parse_log_facility()` for `SyslogFacility=`. The first two
    /// share one function, which keeps the facility bits of what it
    /// changes; `LogLevelMax=` has none.
    // port: src/shared/conf-parser.c config_parse_log_level tested=settings_differential
    // port: src/shared/conf-parser.c config_parse_log_facility tested=settings_differential
    fn log_priority(&mut self, key: &'static str, value: &[u8]) -> Flow {
        let prop = if key == "LogLevelMax" { key } else { "SyslogPriority" };
        let current = match self.unit.values.get(prop) {
            Some(Value::I32(p)) => *p,
            // LOG_DAEMON|LOG_INFO, and no limit.
            _ if prop == "SyslogPriority" => 30,
            _ => -1,
        };
        let (table, max) = if key == "SyslogFacility" { (LOG_FACILITIES, 127) } else { (LOG_LEVELS, 7) };
        let Some(x) = lookup_with_fallback(table, value, max) else {
            return self.parse_error(key, value);
        };
        let v = if key == "SyslogFacility" {
            (x << 3) | (current & 7)
        } else if current < 0 {
            x
        } else {
            (current & LOG_FACMASK) | x
        };
        self.set(prop, Value::I32(v))
    }

    /// `config_parse_cpu_quota()`
    // port: src/core/load-fragment.c config_parse_cpu_quota tested=settings_differential
    fn cpu_quota(&mut self, value: &[u8]) -> Flow {
        if value.is_empty() {
            return self.set("CPUQuotaPerSecUSec", Value::Usec(USEC_INFINITY));
        }
        match parse_permyriad_unbounded(value) {
            Ok(r) if r > 0 => self.set("CPUQuotaPerSecUSec", Value::Usec(r * USEC_PER_SEC / 10000)),
            _ => self.warn(format!("Invalid CPU quota '{}', ignoring.", String::from_utf8_lossy(value))),
        }
    }

    /// `config_parse_exec_cpu_sched_policy()`: a new policy pulls the
    /// priority into its range.
    // port: src/core/load-fragment.c config_parse_exec_cpu_sched_policy tested=settings_differential
    fn cpu_sched_policy(&mut self, key: &'static str, value: &[u8]) -> Flow {
        if value.is_empty() {
            self.unit.values.remove(key);
            self.unit.values.remove("CPUSchedulingPriority");
            return Flow::Continue;
        }
        let Some(policy) = lookup_with_fallback(SCHED_POLICIES, value, i32::MAX) else {
            return self.parse_error(key, value);
        };
        let range = sched_priority_range(policy);
        if range.is_none() {
            self.log(Severity::Warning, format!("Unsupported CPU scheduling policy: {}", String::from_utf8_lossy(value)));
        }
        let (min, max) = range.unwrap_or((0, 0));
        let priority = match self.unit.values.get("CPUSchedulingPriority") {
            Some(Value::I32(p)) => *p,
            _ => 0,
        };
        self.unit.values.insert("CPUSchedulingPriority", Value::I32(priority.clamp(min, max)));
        self.set(key, Value::I32(policy))
    }

    /// `config_parse_memory_limit()`
    // port: src/core/load-fragment.c config_parse_memory_limit tested=settings_differential
    fn memory_limit(&mut self, key: &'static str, value: &[u8]) -> Flow {
        let may_be_zero = matches!(
            key,
            "MemorySwapMax" | "StartupMemorySwapMax" | "MemoryZSwapMax" | "StartupMemoryZSwapMax" | "MemoryLow" | "StartupMemoryLow" | "MemoryMin"
        );
        let bytes = if value.is_empty() && matches!(key, "MemoryLow" | "StartupMemoryLow" | "MemoryMin") {
            0
        } else if value.is_empty() || value == b"infinity" {
            u64::MAX
        } else {
            let bytes = match parse_permyriad(value) {
                Ok(r) => scale(physical_memory() / PAGE_SIZE, r).map_or(u64::MAX, |m| m.saturating_mul(PAGE_SIZE)),
                Err(_) => match parse::parse_size(value, true) {
                    Ok(b) => b,
                    Err(_) => {
                        return self.warn(format!("Invalid memory limit '{}', ignoring", String::from_utf8_lossy(value)))
                    }
                },
            };
            if bytes == u64::MAX || (bytes == 0 && !may_be_zero) {
                return self.warn(format!("Memory limit '{}' out of range, ignoring.", String::from_utf8_lossy(value)));
            }
            bytes
        };
        self.set(key, Value::U64(bytes))
    }

    /// `config_parse_tasks_max()`, with `cgroup_tasks_max_resolve()`.
    // port: src/core/load-fragment.c config_parse_tasks_max tested=settings_differential
    fn tasks_max(&mut self, value: &[u8]) -> Flow {
        if value.is_empty() {
            // Back to the manager's default.
            self.unit.values.remove("TasksMax");
            return Flow::Continue;
        }
        if value == b"infinity" {
            return self.set("TasksMax", Value::U64(u64::MAX));
        }
        if let Ok(r) = parse_permyriad(value) {
            return self.set("TasksMax", Value::U64(scale(system_tasks_max(), r).unwrap_or(u64::MAX)));
        }
        match atou(value, u64::MAX) {
            Ok(v) if v == 0 || v == u64::MAX => {
                self.warn(format!("Maximum tasks value '{}' out of range, ignoring.", String::from_utf8_lossy(value)))
            }
            Ok(v) => self.set("TasksMax", Value::U64(v)),
            Err(_) => self.warn(format!("Invalid maximum tasks value '{}', ignoring", String::from_utf8_lossy(value))),
        }
    }

    /// `config_parse_rlimit()` with `rlimit_parse()`.
    // port: src/shared/conf-parser.c config_parse_rlimit tested=settings_differential
    // port: src/basic/rlimit-util.c rlimit_parse tested=settings_differential
    fn rlimit(&mut self, key: &'static str, value: &[u8]) -> Flow {
        let Some(&(_, soft_name, kind)) = RLIMITS.iter().find(|(k, _, _)| *k == key) else {
            return Flow::Continue;
        };
        let mut p = Some(value);
        let flags = ExtractFlags::DONT_COALESCE_SEPARATORS;
        let limits = (|| {
            let soft = extract_first_word(&mut p, Some(b":"), flags).map_err(|_| EINVAL)?.ok_or(EINVAL)?;
            let soft = rlimit_parse_one(kind, &soft)?;
            let hard = extract_first_word(&mut p, Some(b":"), flags).map_err(|_| EINVAL)?;
            if p.is_some_and(|rest| !rest.is_empty()) {
                return Err(EINVAL);
            }
            match hard {
                None => Ok((soft, soft)),
                Some(hard) => {
                    let hard = rlimit_parse_one(kind, &hard)?;
                    if soft > hard {
                        return Err(EILSEQ);
                    }
                    Ok((soft, hard))
                }
            }
        })();
        match limits {
            Ok((soft, hard)) => {
                self.unit.values.insert(soft_name, Value::U64(soft));
                self.set(key, Value::U64(hard))
            }
            Err(EILSEQ) => self.warn(format!(
                "Soft resource limit chosen higher than hard limit, ignoring: {}",
                String::from_utf8_lossy(value)
            )),
            Err(_) => self.parse_error(key, value),
        }
    }

    /// `config_parse_capability_set()` with `parse_capability_set()` and
    /// `capability_set_from_string()` of `src/basic/`.
    // port: src/core/load-fragment.c config_parse_capability_set tested=settings_differential
    fn capability_set(&mut self, key: &'static str, value: &[u8]) -> Flow {
        let initial = if key == "CapabilityBoundingSet" { CAP_MASK_ALL } else { 0 };
        if value.is_empty() {
            return self.set(key, Value::U64(0));
        }
        let (invert, list) = match value.strip_prefix(b"~") {
            Some(rest) => (true, rest),
            None => (false, value),
        };
        let mut parsed = 0u64;
        let mut p = Some(list);
        loop {
            let word = match extract_first_word(&mut p, None, ExtractFlags::UNQUOTE | ExtractFlags::RELAX) {
                Ok(Some(w)) => w,
                Ok(None) => break,
                Err(_) => return self.parse_error(key, value),
            };
            // A name that is not known is skipped without a word.
            if let Some(bit) = capability_from_name(&word) {
                parsed |= 1 << bit;
            }
        }
        let current = match self.unit.values.get(key) {
            Some(Value::U64(c)) => *c,
            _ => initial,
        };
        let new = if parsed == 0 || current == initial {
            if invert {
                all_capabilities() & !parsed
            } else {
                parsed
            }
        } else if invert {
            current & !parsed
        } else {
            current | parsed
        };
        // CAP_MASK_UNSET
        self.set(key, Value::U64(if new == u64::MAX { 0 } else { new }))
    }

    /// `config_parse_namespace_flags()`
    // port: src/core/load-fragment.c config_parse_namespace_flags tested=settings_differential
    fn namespace_flags(&mut self, key: &'static str, value: &[u8]) -> Flow {
        let restrict = key == "RestrictNamespaces";
        let all = if restrict { NAMESPACE_FLAGS_ALL } else { NAMESPACE_FLAGS_ALL & !CLONE_NEWUSER };
        if value.is_empty() {
            return self.set(key, Value::U64(u64::MAX));
        }
        match parse::parse_boolean(value) {
            Some(true) => return self.set(key, Value::U64(if restrict { 0 } else { all })),
            Some(false) => return self.set(key, Value::U64(if restrict { all } else { 0 })),
            None => {}
        }
        let (invert, list) = match value.strip_prefix(b"~") {
            Some(rest) => (true, rest),
            None => (false, value),
        };
        // namespace_flags_from_string()
        let mut f = 0u64;
        let mut p = Some(list);
        loop {
            let word = match extract_first_word(&mut p, None, ExtractFlags::NONE) {
                Ok(Some(w)) => w,
                Ok(None) => break,
                Err(_) => return self.parse_error(key, value),
            };
            match NAMESPACES.iter().find(|(n, _)| n.as_bytes() == word) {
                Some((_, flag)) => f |= flag,
                None => return self.parse_error(key, value),
            }
        }
        let current = match self.unit.values.get(key) {
            Some(Value::U64(c)) => *c,
            _ => u64::MAX,
        };
        let f = if current == u64::MAX {
            if invert {
                !f & all
            } else {
                f
            }
        } else if invert {
            current & !f
        } else {
            current | f
        };
        if f & CLONE_NEWUSER != 0 && !restrict {
            return self.warn(format!(
                "The user namespace cannot be delegated with DelegateNamespaces=, ignoring: {}",
                String::from_utf8_lossy(list)
            ));
        }
        self.set(key, Value::U64(f))
    }

    /// `config_parse_set_status()`
    // port: src/core/load-fragment.c config_parse_set_status tested=settings_differential
    fn set_status(&mut self, key: &'static str, value: &[u8]) -> Flow {
        if value.is_empty() {
            self.status_sets.remove(key);
            return self.set(key, Value::Str(Vec::new()));
        }
        let mut p = Some(value);
        let flow = loop {
            let word = match extract_first_word(&mut p, None, ExtractFlags::NONE) {
                Ok(Some(w)) => w,
                Ok(None) => break Flow::Continue,
                Err(_) => break self.parse_error(key, value),
            };
            // exit_status_from_string(): numbers are exit statuses, not signals.
            let status = match EXIT_STATUSES.iter().find(|(n, _)| n.as_bytes() == word) {
                Some((_, v)) => Some(*v),
                None => parse::safe_atou(&word, 0, &NO_FLAGS, 255).ok().and_then(|v| u8::try_from(v).ok()),
            };
            let set = self.status_sets.entry(key).or_default();
            match status {
                Some(v) => {
                    set.0.insert(v);
                }
                None => match signal_from_string(&word) {
                    Ok(sig) => {
                        set.1.insert(sig);
                    }
                    Err(_) => {
                        self.warn(format!("Failed to parse value, ignoring: {}", String::from_utf8_lossy(&word)));
                    }
                },
            }
        };
        // As systemctl prints the two sets.
        let (statuses, signals) = self.status_sets.get(key).cloned().unwrap_or_default();
        let words: Vec<String> =
            statuses.iter().map(|v| v.to_string()).chain(signals.iter().map(|&sig| signal_to_string(sig))).collect();
        self.unit.values.insert(key, Value::Str(words.join(" ").into_bytes()));
        flow
    }

    /// `config_parse_protect_hostname()`
    // port: src/core/load-fragment.c config_parse_protect_hostname tested=settings_differential
    fn protect_hostname(&mut self, key: &'static str, value: &[u8]) -> Flow {
        if value.is_empty() {
            return self.set("ProtectHostname", Value::Bool(false));
        }
        let colon = value.iter().position(|&c| c == b':');
        let mut hostname = false;
        if let Some(at) = colon {
            let rest = value.get(at + 1..).unwrap_or_default();
            let h = match self.printf(rest, HOST_NAME_MAX, Table::UnitFull) {
                Ok(h) => h,
                Err(e) => return self.unresolved(rest, e),
            };
            if !hostname_is_valid(&h) {
                return self.warn(format!("Invalid hostname is specified to {key}=, ignoring"));
            }
            hostname = true;
        }
        let word = value.get(..colon.unwrap_or(value.len())).unwrap_or_default();
        let mode = match parse::parse_boolean(word) {
            Some(b) => Some(b),
            None if word == b"no" => Some(false),
            None if word == b"yes" || word == b"private" => Some(true),
            None => None,
        };
        match mode {
            Some(on) if on || !hostname => self.set("ProtectHostname", Value::Bool(on)),
            _ => self.parse_error(key, value),
        }
    }

    /// `config_parse_namespace_path_strv()`
    // port: src/core/load-fragment.c config_parse_namespace_path_strv tested=settings_differential
    fn namespace_paths(&mut self, key: &'static str, value: &[u8]) -> Flow {
        let prop = match key {
            "ReadWriteDirectories" => "ReadWritePaths",
            "ReadOnlyDirectories" => "ReadOnlyPaths",
            "InaccessibleDirectories" => "InaccessiblePaths",
            k => k,
        };
        if value.is_empty() {
            return self.set(prop, Value::Strv(Vec::new()));
        }
        let mut list = match self.unit.values.remove(prop) {
            Some(Value::Strv(l)) => l,
            _ => Vec::new(),
        };
        let mut p = Some(value);
        loop {
            let word = match extract_first_word(&mut p, None, ExtractFlags::UNQUOTE) {
                Ok(Some(w)) => w,
                Ok(None) => break,
                Err(_) => {
                    self.warn(format!("Failed to extract first word, ignoring: {}", String::from_utf8_lossy(value)));
                    break;
                }
            };
            let mut w = word.as_slice();
            let ignore_enoent = w.first() == Some(&b'-');
            if ignore_enoent {
                w = w.get(1..).unwrap_or_default();
            }
            let shall_prefix = w.first() == Some(&b'+');
            if shall_prefix {
                w = w.get(1..).unwrap_or_default();
            }
            let resolved = match self.path(w) {
                Ok(r) => r,
                Err(e) => {
                    self.unresolved(w, e);
                    continue;
                }
            };
            let Some(simple) = self.simplify_path(&resolved, key, false, false) else {
                continue;
            };
            let mut joined = Vec::new();
            if ignore_enoent {
                joined.push(b'-');
            }
            if shall_prefix {
                joined.push(b'+');
            }
            joined.extend_from_slice(&simple);
            list.push(joined);
        }
        self.set(prop, Value::Strv(list))
    }

    /// `config_parse_exec_directories()`: the directories, without the
    /// symlinks and flags that may come with them.
    // port: src/core/load-fragment.c config_parse_exec_directories partial
    fn exec_directories(&mut self, key: &'static str, value: &[u8]) -> Flow {
        if value.is_empty() {
            // exec_directory_done() also puts the mode back.
            let mode = match key {
                "RuntimeDirectory" => "RuntimeDirectoryMode",
                "StateDirectory" => "StateDirectoryMode",
                "CacheDirectory" => "CacheDirectoryMode",
                "LogsDirectory" => "LogsDirectoryMode",
                _ => "ConfigurationDirectoryMode",
            };
            self.unit.values.insert(mode, Value::U32(0o755));
            self.read_only_directories.remove(key);
            return self.set(key, Value::Strv(Vec::new()));
        }
        let mut list = match self.unit.values.remove(key) {
            Some(Value::Strv(l)) => l,
            _ => Vec::new(),
        };
        let mut p = Some(value);
        loop {
            let tuple = match extract_first_word(&mut p, None, ExtractFlags::UNQUOTE | ExtractFlags::RETAIN_ESCAPE) {
                Ok(Some(t)) => t,
                Ok(None) => break,
                Err(_) => {
                    self.warn(format!("Invalid syntax {key}={}, ignoring", String::from_utf8_lossy(value)));
                    break;
                }
            };
            let mut q = Some(tuple.as_slice());
            let flags = ExtractFlags::CUNESCAPE | ExtractFlags::UNESCAPE_SEPARATORS | ExtractFlags::DONT_COALESCE_SEPARATORS;
            let fields = match crate::words::extract_many_words(&mut q, Some(b":"), flags, 3) {
                Ok(f) if !f.is_empty() => f,
                _ => {
                    self.warn(format!("Invalid syntax in {key}=, ignoring: {}", String::from_utf8_lossy(&tuple)));
                    break;
                }
            };
            let field = |n: usize| fields.get(n).map(Vec::as_slice).unwrap_or_default();
            let (src, dest, dir_flags) = (field(0), field(1), field(2));
            let resolved = match self.path(src) {
                Ok(r) => r,
                Err(e) => {
                    self.unresolved(src, e);
                    continue;
                }
            };
            let Some(source) = self.simplify_path_as(&resolved, key, false, false, true) else {
                continue;
            };
            if path::startswith(&source, b"private").is_some() {
                self.warn(format!("{key}= path can't be 'private', ignoring assignment"));
                continue;
            }
            if !dest.is_empty() && key == "ConfigurationDirectory" {
                self.warn("Additional parameter is not supported for ConfigurationDirectory, ignoring".to_owned());
                continue;
            }
            if !dest.is_empty() {
                let resolved = match self.path(dest) {
                    Ok(r) => r,
                    Err(e) => {
                        self.unresolved(dest, e);
                        continue;
                    }
                };
                let Some(link) = self.simplify_path_as(&resolved, key, false, false, true) else {
                    continue;
                };
                if path::startswith(&link, b"private").is_some() {
                    self.warn(format!("{key}= symlink can't be 'private', ignoring assignment"));
                    continue;
                }
            }
            if !dir_flags.is_empty() && dir_flags != b"ro" {
                self.warn(format!("Invalid flags for {key}=, ignoring"));
                continue;
            }
            // exec_directory_add(): an entry that is there keeps its
            // place and takes the flags on top of its own.
            if !list.contains(&source) {
                list.push(source);
            }
            if dir_flags == b"ro" {
                self.read_only_directories.insert(key);
            }
        }
        self.set(key, Value::Strv(list))
    }

    /// `config_parse_delegate()`, in a unit type that can delegate.
    // port: src/core/load-fragment.c config_parse_delegate partial
    fn delegate(&mut self, value: &[u8]) -> Flow {
        const CONTROLLERS: &[&str] = &[
            "cpu",
            "cpuacct",
            "cpuset",
            "io",
            "blkio",
            "memory",
            "devices",
            "pids",
            "bpf-firewall",
            "bpf-devices",
            "bpf-foreign",
            "bpf-socket-bind",
            "bpf-restrict-network-interfaces",
            "bpf-bind-network-interface",
        ];
        if value.is_empty() {
            return self.set("Delegate", Value::Bool(true));
        }
        if let Some(b) = parse::parse_boolean(value) {
            return self.set("Delegate", Value::Bool(b));
        }
        let mut p = Some(value);
        while let Some(word) = self.word(&mut p, ExtractFlags::UNQUOTE, value) {
            if !CONTROLLERS.iter().any(|c| c.as_bytes() == word) {
                self.warn(format!("Invalid controller name '{}', ignoring", String::from_utf8_lossy(&word)));
            }
        }
        // A list that cannot be read to its end changes nothing.
        if p.is_some() {
            return Flow::Continue;
        }
        self.set("Delegate", Value::Bool(true))
    }

    /// `config_parse_load_credential()` and
    /// `config_parse_import_credential()`: the names of the credentials.
    // port: src/core/load-fragment.c config_parse_load_credential partial
    // port: src/core/load-fragment.c config_parse_import_credential partial
    fn credential(&mut self, key: &'static str, value: &[u8]) -> Flow {
        let prop = if key == "ImportCredential" { "ImportCredential" } else { "LoadCredential" };
        if value.is_empty() {
            self.unit.values.remove(prop);
            return Flow::Continue;
        }
        // credential_name_valid()
        let name_valid = |s: &[u8]| command::filename_is_valid(s) && fdname_is_valid(s);
        let mut p = Some(value);
        let word = match extract_first_word(&mut p, Some(b":"), ExtractFlags::DONT_COALESCE_SEPARATORS) {
            Ok(Some(w)) => w,
            _ => return self.warn(format!("Invalid syntax, ignoring: {}", String::from_utf8_lossy(value))),
        };
        let rest = p.unwrap_or_default();
        // unit_cred_printf()
        let id = match self.printf(&word, specifier::FDNAME_MAX, Table::UnitFull) {
            Ok(id) => id,
            Err(e) => return self.unresolved(&word, e),
        };
        if prop == "ImportCredential" {
            // credential_glob_valid()
            let n = id.iter().position(|c| b"*?[]".contains(c)).unwrap_or(id.len());
            let glob_valid = match id.get(n..).unwrap_or_default() {
                [] => name_valid(&id),
                [b'*'] => n == 0 || name_valid(id.get(..n).unwrap_or_default()),
                _ => false,
            };
            if !glob_valid || (!rest.is_empty() && !name_valid(rest)) {
                return self.warn("Credential name or glob not valid, ignoring.".to_owned());
            }
        } else {
            if !name_valid(&id) {
                return self.warn("Credential name not valid, ignoring.".to_owned());
            }
            if !rest.is_empty() {
                let path = match self.path(rest) {
                    Ok(path) => path,
                    Err(e) => return self.unresolved(rest, e),
                };
                let ok = if path.first() == Some(&b'/') { path::is_normalized(&path) } else { name_valid(&path) };
                if !ok {
                    return self.warn("Credential source not valid, ignoring.".to_owned());
                }
            }
        }
        let mut list = match self.unit.values.remove(prop) {
            Some(Value::Strv(l)) => l,
            _ => Vec::new(),
        };
        if !list.contains(&id) {
            list.push(id);
        }
        self.set(prop, Value::Strv(list))
    }

    /// `[Install]`: the manager does not read it. `unit_file_load()` in
    /// `src/shared/install.c` does, without expanding anything yet.
    // port: src/shared/install.c unit_file_load partial
    fn install(&mut self, key: &str, value: &[u8]) -> Flow {
        if key == "DefaultInstance" {
            self.unit.install.default_instance = Some(value.to_vec());
            return Flow::Continue;
        }
        let list = match key {
            "Alias" => &mut self.unit.install.aliases,
            "WantedBy" => &mut self.unit.install.wanted_by,
            "RequiredBy" => &mut self.unit.install.required_by,
            "UpheldBy" => &mut self.unit.install.upheld_by,
            _ => &mut self.unit.install.also,
        };
        if value.is_empty() {
            list.clear();
            return Flow::Continue;
        }
        let mut p = Some(value);
        while let Ok(Some(w)) = extract_first_word(&mut p, None, ExtractFlags::UNQUOTE | ExtractFlags::RETAIN_ESCAPE) {
            list.push(w);
        }
        Flow::Continue
    }

    /// `config_parse()` for one file. Returns the `errno` it fails with.
    fn read_file(&mut self, file: &Path, sections: &[&str]) -> Result<(), i32> {
        let data = std::fs::read(file).map_err(|e| e.raw_os_error().unwrap_or(EINVAL))?;
        let lexed = lex(&data, Sections::Known(sections));
        self.file = file.to_path_buf();
        // The lexer's diagnostics come in line order; an assignment is
        // applied before a later line is looked at, so a parser that
        // stops the file hides what the lexer says about later lines.
        let mut stopped: Option<(u32, i32)> = None;
        for e in &lexed.entries {
            self.line = e.line;
            let Some(item) = find_item(&e.section, &e.key) else {
                if !e.key.starts_with("X-") {
                    self.log(
                        Severity::Warning,
                        format!("Unknown key '{}' in section [{}], ignoring.", e.key, e.section),
                    );
                }
                continue;
            };
            if covers(&e.section, &e.key) != Some(true) {
                continue;
            }
            if let Flow::Stop(errno) = self.apply(item, e.value.as_bytes()) {
                stopped = Some((e.line, errno));
                break;
            }
        }
        let before = |line: u32| stopped.is_none_or(|(l, _)| line < l);
        for d in lexed.diagnostics.iter().filter(|d| before(d.line)) {
            self.unit.diagnostics.push(Diagnostic {
                file: file.to_path_buf(),
                line: d.line,
                severity: Severity::Warning,
                message: d.to_string(),
            });
        }
        if let Some((_, errno)) = stopped {
            return Err(errno);
        }
        if let Some(d) = &lexed.fatal {
            self.unit.diagnostics.push(Diagnostic {
                file: file.to_path_buf(),
                line: d.line,
                severity: Severity::Error,
                message: d.to_string(),
            });
            // -EBADMSG for all but a line that is too long, -ENOBUFS.
            return Err(74);
        }
        Ok(())
    }

    /// `service_add_extras()` and `service_verify()`
    // port: src/core/service.c service_add_extras partial
    // port: src/core/service.c service_verify partial
    fn service_loaded(&mut self) {
        let has = |u: &Unit, k: &str| u.commands.get(k).is_some_and(|l| !l.is_empty());
        let start = has(&self.unit, "ExecStart");
        if !self.unit.values.contains_key("Type") {
            let credentials = ["LoadCredential", "ImportCredential"]
                .iter()
                .any(|p| matches!(self.unit.values.get(p), Some(Value::Strv(l)) if !l.is_empty()));
            let t = if !self.get_str("BusName").is_empty() {
                "dbus"
            } else if credentials {
                "exec"
            } else if start {
                "simple"
            } else {
                "oneshot"
            };
            self.unit.values.insert("Type", str_value(t));
        }
        let oneshot = self.get_str("Type") == b"oneshot";
        if oneshot && !self.start_timeout_defined {
            self.unit.values.insert("TimeoutStartUSec", Value::Usec(USEC_INFINITY));
        }
        let ty = self.get_str("Type").to_vec();
        self.fix_stdio();
        if let Err(errno) = self.patch_contexts() {
            self.unit.load_state = if errno == ENOEXEC { LoadState::BadSetting } else { LoadState::Error };
            self.unit.load_error = errno;
            return;
        }
        let watchdog = !matches!(self.unit.values.get("WatchdogUSec"), None | Some(Value::Usec(0)));
        let fd_store = !matches!(self.unit.values.get("FileDescriptorStoreMax"), None | Some(Value::U32(0)));
        if !self.unit.values.contains_key("NotifyAccess") || self.get_str("NotifyAccess") == b"none" {
            let needed = ty == b"notify" || ty == b"notify-reload" || watchdog || fd_store;
            self.unit.values.insert("NotifyAccess", str_value(if needed { "main" } else { "none" }));
        }
        // service_add_extras(): unless set, extensions are refreshed where
        // service_can_reload_extensions() says they can be.
        if !self.refresh_on_reload_set {
            let vpicked = matches!(self.unit.values.get("ExtensionDirectories"), Some(Value::Strv(l)) if l.iter().any(|d| path_uses_vpick(d)));
            let can = vpicked && self.unit.commands.get("ExecStart").is_some_and(|l| !l.is_empty()) && self.scope == Scope::System;
            self.refresh_on_reload_flags = if can { REFRESH_DEFAULT } else { 0 };
            self.unit.values.insert("RefreshOnReload", Value::Strv(refresh_on_reload_to_strv(self.refresh_on_reload_flags)));
        }
        if !self.unit.values.contains_key("OOMPolicy") {
            self.unit.values.insert("OOMPolicy", str_value(if self.flag("Delegate") { "continue" } else { "stop" }));
        }

        // service_verify()
        let success_action = !matches!(self.get_str("SuccessAction"), b"" | b"none");
        let remain = matches!(self.unit.values.get("RemainAfterExit"), Some(Value::Bool(true)));
        let many = self.unit.commands.get("ExecStart").is_some_and(|l| l.len() > 1);
        let restart = self.get_str("Restart").to_vec();
        let bad = (!start && !has(&self.unit, "ExecStop") && !success_action)
            || (!oneshot && !start)
            || (!remain && !start && !success_action)
            || (!oneshot && many)
            || (oneshot && (restart == b"always" || restart == b"on-success"))
            || (oneshot && self.get_str("ExitType") == b"cgroup")
            || (ty == b"dbus" && self.get_str("BusName").is_empty())
            || (ty == b"forking" && self.text("PrivatePIDs", "no") != "no");
        if bad {
            self.unit.load_state = LoadState::BadSetting;
            self.unit.load_error = ENOEXEC;
            return;
        }
        // RestartMaxDelaySec= below RestartSec= lowers the latter.
        if let (Some(Value::Usec(max)), restart_usec) =
            (self.unit.values.get("RestartMaxDelayUSec").cloned(), self.usec("RestartUSec", 100 * USEC_PER_MSEC))
        {
            if max < restart_usec {
                self.unit.values.insert("RestartUSec", Value::Usec(max));
            }
        }
        if matches!(self.unit.values.get("RestartRandomizedDelayUSec"), Some(Value::Usec(USEC_INFINITY))) {
            self.unit.values.insert("RestartRandomizedDelayUSec", Value::Usec(0));
        }
    }

    fn flag(&self, prop: &str) -> bool {
        matches!(self.unit.values.get(prop), Some(Value::Bool(true)))
    }

    /// A setting that is a word, or `default` if it has not been set.
    fn text(&self, prop: &str, default: &'static str) -> String {
        match self.unit.values.get(prop) {
            Some(Value::Str(s)) => String::from_utf8_lossy(s).into_owned(),
            _ => default.to_owned(),
        }
    }

    /// `service_fix_stdio()`. The manager's defaults are the built-in
    /// ones: `journal` for output, `inherit` for errors.
    // port: src/core/service.c service_fix_stdio partial
    fn fix_stdio(&mut self) {
        let input = self.text("StandardInput", "null");
        // exec_input_is_inheritable()
        if matches!(input.as_str(), "tty" | "tty-force" | "tty-fail" | "tty-graceful" | "broker" | "broker-log" | "socket" | "fd") {
            return;
        }
        if self.text("StandardOutput", "inherit") == "inherit" {
            self.unit.values.insert("StandardOutput", str_value("journal"));
        }
    }

    /// `unit_patch_contexts()` and `unit_verify_contexts()`, for the
    /// settings that are covered. The manager is taken to know `tmp.mount`
    /// and `var.mount`, as one of a running system does, and the kernel
    /// to have PID and control group namespaces.
    // port: src/core/unit.c unit_patch_contexts partial
    // port: src/core/unit.c unit_verify_contexts partial
    fn patch_contexts(&mut self) -> Result<(), i32> {
        let home = self.get_str("WorkingDirectory").strip_prefix(b"!").unwrap_or(self.get_str("WorkingDirectory")) == b"~";
        if self.scope != Scope::System && self.get_str("WorkingDirectory").is_empty() {
            let dir = self.facts.home.clone()?;
            self.unit.values.insert("WorkingDirectory", Value::Str([b"!".as_slice(), &dir].concat()));
        }
        let dynamic = self.flag("DynamicUser");
        if dynamic {
            if self.get_str("User").is_empty() {
                let user = self.user_from_unit_name();
                self.unit.values.insert("User", Value::Str(user));
            }
            if self.get_str("Group").is_empty() {
                let user = self.get_str("User").to_vec();
                self.unit.values.insert("Group", Value::Str(user));
            }
            if self.text("PrivateTmp", "no") == "no" {
                self.unit.values.insert("PrivateTmp", str_value("disconnected"));
            }
            self.unit.values.insert("RemoveIPC", Value::Bool(true));
            self.unit.values.insert("ProtectSystem", str_value("strict"));
            if self.text("ProtectHome", "no") == "no" {
                self.unit.values.insert("ProtectHome", str_value("read-only"));
            }
            self.unit.values.insert("NoNewPrivileges", Value::Bool(true));
            self.unit.values.insert("RestrictSUIDSGID", Value::Bool(true));
        }

        // unit_get_private_tmp(): "connected" needs /tmp/ mounted first.
        let default_dependencies = !matches!(self.unit.values.get("DefaultDependencies"), Some(Value::Bool(false)));
        let root = self.get_str("RootDirectory");
        let separate_rootfs = !self.get_str("RootImage").is_empty()
            || if root.is_empty() { !self.get_str("RootMStack").is_empty() } else { root != b"/" };
        if self.text("PrivateTmp", "no") == "connected"
            && !default_dependencies
            && !separate_rootfs
            && !self.unit.mounts_for.iter().any(|(_, p)| p == b"/tmp")
            && !self.unit.dependencies.iter().any(|(k, n)| *k == "After" && n == b"tmp.mount")
        {
            self.unit.values.insert("PrivateTmp", str_value("disconnected"));
        }

        // exec_directory_sort()
        for key in DIRECTORIES {
            if let Some(Value::Strv(l)) = self.unit.values.get_mut(key) {
                l.sort_by(|a, b| path_compare(a, b));
            }
        }

        let mut drop = 0u64;
        if self.flag("PrivateDevices") {
            drop |= 1 << CAP_MKNOD | 1 << CAP_SYS_RAWIO;
        }
        if self.flag("ProtectKernelModules") {
            drop |= 1 << CAP_SYS_MODULE;
        }
        if self.flag("ProtectKernelLogs") {
            drop |= 1 << CAP_SYSLOG;
        }
        if self.flag("ProtectClock") {
            drop |= 1 << CAP_SYS_TIME | 1 << CAP_WAKE_ALARM;
        }
        if drop != 0 {
            let bounding = match self.unit.values.get("CapabilityBoundingSet") {
                Some(Value::U64(c)) => *c,
                _ => CAP_MASK_ALL,
            };
            self.unit.values.insert("CapabilityBoundingSet", Value::U64(bounding & !drop));
        }
        if self.flag("PrivateDevices") && self.text("DevicePolicy", "auto") == "auto" {
            self.unit.values.insert("DevicePolicy", str_value("closed"));
        }

        // unit_verify_contexts()
        let has = |l: &Loader, p: &str| !l.get_str(p).is_empty();
        let private_users = self.text("PrivateUsers", "no");
        let private_pids = self.text("PrivatePIDs", "no") != "no";
        let pam = has(self, "PAMName");
        let (stdin, stdout, stderr) =
            (self.text("StandardInput", "null"), self.text("StandardOutput", "inherit"), self.text("StandardError", "inherit"));
        let broker = |s: &str| s == "broker" || s == "broker-log";
        let any_broker = broker(&stdin) || broker(&stdout) || broker(&stderr);
        let tty_input = matches!(stdin.as_str(), "tty" | "tty-force" | "tty-fail" | "tty-graceful");
        let working_directory = self.get_str("WorkingDirectory");
        let working_directory = working_directory.strip_prefix(b"!").unwrap_or(working_directory);
        let refused = (self.scope != Scope::System && dynamic)
            || (dynamic && home)
            || (below_api_vfs(working_directory) && self.needs_mount_namespace())
            || (!self.unit.name.ends_with(b".service") && private_pids)
            || ((has(self, "User") || dynamic || has(self, "Group") || pam) && private_users == "managed")
            || (has(self, "UserNamespacePath") && private_users != "no")
            || (private_pids && pam)
            || (any_broker && (has(self, "TTYPath") || tty_input || stdout == "tty" || stderr == "tty"))
            || (pam && !matches!(self.text("KillMode", "control-group").as_str(), "control-group" | "mixed"));
        if refused {
            return Err(ENOEXEC);
        }
        Ok(())
    }

    /// `exec_needs_mount_namespace()` without parameters, as far as the
    /// covered settings decide it.
    // port: src/core/execute.c exec_needs_mount_namespace partial
    // port: src/core/execute.c exec_context_get_effective_mount_apivfs tested=settings_differential
    // port: src/core/execute.c exec_context_get_effective_bind_log_sockets tested=settings_differential
    fn needs_mount_namespace(&self) -> bool {
        let has = |p: &str| !self.get_str(p).is_empty();
        let private_network = self.flag("PrivateNetwork") || has("NetworkNamespacePath");
        let listed = |p: &str| matches!(self.unit.values.get(p), Some(Value::Strv(l)) if !l.is_empty());
        let tristate = |p: &str| match self.unit.values.get(p) {
            Some(Value::Bool(b)) => Some(*b),
            _ => None,
        };
        // exec_context_with_rootfs()
        let rootfs = has("RootDirectory") || has("RootImage") || has("RootMStack");
        // exec_context_get_effective_mount_apivfs(): with a root of its
        // own the API file systems are mounted unless MountAPIVFS= says no.
        let mount_apivfs = tristate("MountAPIVFS").unwrap_or(rootfs);
        // exec_context_get_effective_bind_log_sockets(): a log namespace
        // is bound in place of the journal's directory.
        let bind_log_sockets =
            has("LogNamespace") || tristate("BindLogSockets").unwrap_or(mount_apivfs || (rootfs && self.flag("PrivateDevices")));
        has("RootImage")
            || ["ReadWritePaths", "ReadOnlyPaths", "InaccessiblePaths", "ExecPaths", "NoExecPaths", "ExtensionDirectories"]
                .iter()
                .any(|p| listed(p))
            || (has("RootDirectory") && (mount_apivfs || DIRECTORIES.iter().any(|p| listed(p))))
            || bind_log_sockets
            || !self.read_only_directories.is_empty()
            || (self.flag("DynamicUser") && ["StateDirectory", "CacheDirectory", "LogsDirectory"].iter().any(|p| listed(p)))
            || has("RootMStack")
            || matches!(self.get_str("MountFlags"), b"slave" | b"private")
            || self.flag("PrivateDevices")
            || self.text("PrivateTmp", "no") != "no"
            || self.flag("PrivateMounts")
            || (!self.unit.values.contains_key("PrivateMounts") && private_network)
            || self.text("ProtectSystem", "no") != "no"
            || self.text("ProtectHome", "no") != "no"
            || self.flag("ProtectKernelTunables")
            || self.flag("ProtectKernelModules")
            || self.flag("ProtectKernelLogs")
            || self.text("ProtectControlGroups", "no") != "no"
            || self.text("ProtectProc", "default") != "default"
            || self.text("ProcSubset", "all") != "all"
            || self.text("PrivateBPF", "no") != "no"
            || self.flag("PrivateIPC")
            || has("IPCNamespacePath")
            || self.text("PrivatePIDs", "no") != "no"
    }

    /// `user_from_unit_name()`
    // port: src/core/unit.c user_from_unit_name tested=settings_differential
    fn user_from_unit_name(&self) -> Vec<u8> {
        const HASH_KEY: [u8; 16] =
            [0x58, 0x1a, 0xaf, 0xe6, 0x28, 0x58, 0x4e, 0x96, 0xb4, 0x4e, 0xf5, 0x3b, 0x8c, 0x92, 0x07, 0xec];
        let n = resolve::parse(&self.unit.name).map_or(0, |p| p.prefix_len());
        let prefix = self.unit.name.get(..n).unwrap_or_default();
        // valid_user_group_name() without flags.
        let strict = prefix.first().is_some_and(|c| c.is_ascii_alphabetic() || *c == b'_')
            && prefix.iter().all(|c| c.is_ascii_alphanumeric() || *c == b'_' || *c == b'-')
            && prefix.len() <= 31;
        if strict {
            prefix.to_vec()
        } else {
            format!("_du{:016x}", crate::siphash::siphash24(prefix, &HASH_KEY)).into_bytes()
        }
    }

    fn usec(&self, prop: &str, default: u64) -> u64 {
        match self.unit.values.get(prop) {
            Some(Value::Usec(u)) => *u,
            _ => default,
        }
    }
}

/// The property a `…Sec=` setting is shown as.
/// `log_level_table`
const LOG_LEVELS: &[(&str, i32)] = &[
    ("emerg", 0),
    ("alert", 1),
    ("crit", 2),
    ("err", 3),
    ("warning", 4),
    ("notice", 5),
    ("info", 6),
    ("debug", 7),
];
/// `log_facility_unshifted_table`
const LOG_FACILITIES: &[(&str, i32)] = &[
    ("kern", 0),
    ("user", 1),
    ("mail", 2),
    ("daemon", 3),
    ("auth", 4),
    ("syslog", 5),
    ("lpr", 6),
    ("news", 7),
    ("uucp", 8),
    ("cron", 9),
    ("authpriv", 10),
    ("ftp", 11),
    ("local0", 16),
    ("local1", 17),
    ("local2", 18),
    ("local3", 19),
    ("local4", 20),
    ("local5", 21),
    ("local6", 22),
    ("local7", 23),
];
const LOG_FACMASK: i32 = 0x3f8;
/// `sched_policy_table`, with the numbers of `<sched.h>`.
const SCHED_POLICIES: &[(&str, i32)] = &[("other", 0), ("fifo", 1), ("rr", 2), ("batch", 3), ("idle", 5), ("ext", 7)];
/// `mpol_table`
const MPOL: &[&str] = &["default", "preferred", "bind", "interleave", "local", "preferred-many", "weighted-interleave"];

/// A name of `table`, or else a number up to `max`.
// port: src/basic/string-table.c string_table_lookup_from_string_fallback tested=settings_differential
fn lookup_with_fallback(table: &[(&str, i32)], s: &[u8], max: i32) -> Option<i32> {
    if let Some((_, n)) = table.iter().find(|(name, _)| name.as_bytes() == s) {
        return Some(*n);
    }
    let u = atou(s, u64::from(u32::MAX)).ok()?;
    i32::try_from(u).ok().filter(|u| *u <= max)
}

/// The priorities the kernel allows with a scheduling policy
/// (`sched_get_priority_min()` and `sched_get_priority_max()`), or `None`
/// for a policy it does not have. `SCHED_EXT` came with Linux 6.12.
fn sched_priority_range(policy: i32) -> Option<(i32, i32)> {
    match policy {
        1 | 2 => Some((1, 99)),
        0 | 3 | 5 | 6 => Some((0, 0)),
        7 => {
            let release = std::fs::read_to_string("/proc/sys/kernel/osrelease").unwrap_or_default();
            let mut numbers = release.split(|c: char| !c.is_ascii_digit()).map(|n| n.parse::<u32>().unwrap_or(0));
            let version = (numbers.next().unwrap_or(0), numbers.next().unwrap_or(0));
            (version >= (6, 12)).then_some((0, 0))
        }
        _ => None,
    }
}

/// `cg_weight_parse()`, and `cg_cpu_weight_parse()` if `cpu`: 1 to 10000,
/// nothing for no weight (`CGROUP_WEIGHT_INVALID`), and for the CPU
/// `idle` (`CGROUP_WEIGHT_IDLE`, 0).
// port: src/shared/cgroup-setup.c cg_weight_parse tested=settings_differential
// port: src/shared/cgroup-setup.c cg_cpu_weight_parse tested=settings_differential
fn cg_weight_parse(s: &[u8], cpu: bool) -> Result<u64, i32> {
    if cpu && s == b"idle" {
        return Ok(0);
    }
    if s.is_empty() {
        return Ok(u64::MAX);
    }
    let u = atou(s, u64::MAX)?;
    if (1..=10000).contains(&u) {
        Ok(u)
    } else {
        Err(ERANGE)
    }
}

/// `UINT32_SCALE_FROM_PERMYRIAD()`
fn scale_from_permyriad(r: u64) -> u32 {
    u32::try_from((r.min(10000) * u64::from(u32::MAX) + 5000) / 10000).unwrap_or(u32::MAX)
}

/// `UINT32_SCALE_TO_PERCENT()`
fn scale_to_percent(scale: u32) -> u64 {
    (u64::from(scale) * 100 + u64::from(u32::MAX / 2)) / u64::from(u32::MAX)
}

/// `secure_bits_from_string()`: the bits of the words it knows. Other
/// words are skipped, and a word that cannot be split off ends the list;
/// neither is an error.
// port: src/shared/securebits-util.c secure_bits_from_string tested=settings_differential
fn secure_bits_from_string(s: &[u8]) -> i32 {
    const BITS: &[&str] = &[
        "noroot",
        "noroot-locked",
        "no-setuid-fixup",
        "no-setuid-fixup-locked",
        "keep-caps",
        "keep-caps-locked",
        "no-cap-ambient-raise",
        "no-cap-ambient-raise-locked",
        "exec-restrict-file",
        "exec-restrict-file-locked",
        "exec-deny-interactive",
        "exec-deny-interactive-locked",
    ];
    let mut bits = 0;
    let mut p = Some(s);
    while let Ok(Some(word)) = extract_first_word(&mut p, None, ExtractFlags::UNQUOTE) {
        if let Some(i) = BITS.iter().position(|b| b.as_bytes() == word) {
            bits |= 1 << i;
        }
    }
    bits
}

/// `coredump_filter_mask_from_string()`
// port: src/shared/coredump-util.c coredump_filter_mask_from_string tested=settings_differential
fn coredump_filter_mask_from_string(s: &[u8]) -> Result<u64, i32> {
    const FILTERS: &[&str] = &[
        "private-anonymous",
        "shared-anonymous",
        "private-file-backed",
        "shared-file-backed",
        "elf-headers",
        "private-huge",
        "shared-huge",
        "private-dax",
        "shared-dax",
    ];
    let mut m = 0u64;
    let mut p = Some(s);
    loop {
        let word = match extract_first_word(&mut p, None, ExtractFlags::NONE) {
            Ok(Some(w)) => w,
            Ok(None) => return Ok(m),
            Err(_) => return Err(EINVAL),
        };
        if word == b"default" {
            // COREDUMP_FILTER_MASK_DEFAULT
            m |= 0x33;
        } else if word == b"all" {
            // COREDUMP_FILTER_MASK_ALL: what is there so far goes.
            m = u64::from(u32::MAX);
        } else if let Some(i) = FILTERS.iter().position(|f| f.as_bytes() == word) {
            m |= 1 << i;
        } else {
            m |= parse::safe_atou(&word, 16, &NO_FLAGS, u64::MAX)?;
        }
    }
}

/// `cg_needs_escape()`: whether a name is not one a control group of
/// ours may have as it stands.
// port: src/basic/cgroup-util.c cg_needs_escape tested=settings_differential
fn cg_needs_escape(p: &[u8]) -> bool {
    const CONTROLLERS: &[&str] = &[
        "cpu",
        "cpuacct",
        "cpuset",
        "io",
        "blkio",
        "memory",
        "devices",
        "pids",
        "bpf-firewall",
        "bpf-devices",
        "bpf-foreign",
        "bpf-socket-bind",
        "bpf-restrict-network-interfaces",
        "bpf-bind-network-interface",
    ];
    !command::filename_is_valid(p)
        || matches!(p.first(), Some(b'_' | b'.'))
        || [&b"notify_on_release"[..], b"release_agent", b"tasks"].contains(&p)
        || p.starts_with(b"cgroup.")
        || CONTROLLERS.iter().any(|c| p.strip_prefix(c.as_bytes()).is_some_and(|q| q.first() == Some(&b'.')))
}

fn sec_property(key: &'static str) -> &'static str {
    match key {
        "StartLimitIntervalSec" | "StartLimitInterval" => "StartLimitIntervalUSec",
        "RestartSec" => "RestartUSec",
        "WatchdogSec" => "WatchdogUSec",
        "RuntimeMaxSec" => "RuntimeMaxUSec",
        "RuntimeRandomizedExtraSec" => "RuntimeRandomizedExtraUSec",
        "RestartMaxDelaySec" => "RestartMaxDelayUSec",
        "RestartRandomizedDelaySec" => "RestartRandomizedDelayUSec",
        "TimeoutCleanSec" => "TimeoutCleanUSec",
        "TimeoutStopSec" => "TimeoutStopUSec",
        "LogRateLimitIntervalSec" => "LogRateLimitIntervalUSec",
        "MemoryPressureThresholdSec" => "MemoryPressureThresholdUSec",
        "CPUPressureThresholdSec" => "CPUPressureThresholdUSec",
        "IOPressureThresholdSec" => "IOPressureThresholdUSec",
        "CPUQuotaPeriodSec" => "CPUQuotaPeriodUSec",
        k => k,
    }
}

/// `LINUX_HOST_NAME_MAX`
const HOST_NAME_MAX: usize = 64;
const EILSEQ: i32 = 84;
const PAGE_SIZE: u64 = 4096;

/// `hostname_is_valid()` without flags.
// port: src/basic/hostname-util.c hostname_is_valid partial
fn hostname_is_valid(s: &[u8]) -> bool {
    if s.is_empty() || s.len() > HOST_NAME_MAX {
        return false;
    }
    let (mut dot, mut hyphen) = (true, true);
    for &c in s {
        if c == b'.' {
            if dot || hyphen {
                return false;
            }
            (dot, hyphen) = (true, false);
        } else if c == b'-' {
            if dot {
                return false;
            }
            (dot, hyphen) = (false, true);
        } else {
            // valid_ldh_char() without the hyphen.
            if !c.is_ascii_alphanumeric() {
                return false;
            }
            (dot, hyphen) = (false, false);
        }
    }
    !dot && !hyphen
}

/// `parse_permyriad()`: `50%`, `5.5%`, `12.34%`, `5‰`, `5.5‰`, `5‱`, as
/// parts of ten thousand, and no more than the whole.
// port: src/basic/percent-util.c parse_permyriad tested=settings_differential
fn parse_permyriad(p: &[u8]) -> Result<u64, i32> {
    let v = parse_permyriad_unbounded(p)?;
    if v > 10000 {
        return Err(ERANGE);
    }
    Ok(v)
}

/// `parse_permyriad_unbounded()`: the same, and more than the whole too.
// port: src/basic/percent-util.c parse_permyriad_unbounded tested=settings_differential
fn parse_permyriad_unbounded(p: &[u8]) -> Result<u64, i32> {
    // parse_parts_integer()
    let integer = |n: &[u8]| -> Result<u64, i32> {
        let flags = AtoFlags { refuse_plus_minus: true, refuse_leading_zero: true, refuse_leading_whitespace: false };
        parse::safe_atou(n, 10, &flags, u64::from(u32::MAX)).and_then(|v| if v > 0x7FFF_FFFF { Err(ERANGE) } else { Ok(v) })
    };
    let digit = |c: Option<&u8>| -> Result<u64, i32> {
        match c {
            Some(c) if c.is_ascii_digit() => Ok(u64::from(c - b'0')),
            _ => Err(EINVAL),
        }
    };
    // The number before `symbol`, with up to `places` digits after a dot.
    let with_places = |body: &[u8], places: usize| -> Result<u64, i32> {
        let factor: u64 = if places == 2 { 100 } else { 10 };
        let (whole, q) = match body.iter().position(|&c| c == b'.') {
            Some(dot) => {
                let frac = body.get(dot + 1..).unwrap_or_default();
                let q = match (frac.len(), places) {
                    (2, 2) => digit(frac.first())? * 10 + digit(frac.get(1))?,
                    (1, 2) => digit(frac.first())? * 10,
                    (1, 1) => digit(frac.first())?,
                    _ => return Err(EINVAL),
                };
                (body.get(..dot).unwrap_or_default(), q)
            }
            None => (body, 0),
        };
        let v = integer(whole)?;
        if v > (0x7FFF_FFFF - q) / factor {
            return Err(ERANGE);
        }
        Ok(v * factor + q)
    };
    let v = if let Some(body) = p.strip_suffix("\u{2031}".as_bytes()) {
        integer(body)?
    } else if let Some(body) = p.strip_suffix("\u{2030}".as_bytes()) {
        with_places(body, 1)?
    } else if let Some(body) = p.strip_suffix(b"%") {
        with_places(body, 2)?
    } else {
        return Err(EINVAL);
    };
    Ok(v)
}

/// `physical_memory_scale()` and `system_tasks_max_scale()` for parts of
/// ten thousand: `None` on overflow.
// port: src/basic/limits-util.c physical_memory_scale partial
// port: src/basic/limits-util.c system_tasks_max_scale partial
fn scale(total: u64, v: u64) -> Option<u64> {
    if v == 0 {
        return Some(0);
    }
    if v == 10000 {
        return Some(total);
    }
    total.checked_mul(v).map(|m| m / 10000)
}

fn read_number(path: &str) -> Option<u64> {
    std::fs::read_to_string(path).ok()?.trim().parse().ok()
}

/// `physical_memory()`: the memory of the machine, or the limit of the
/// root control group if that is less. Read from `/proc` and
/// `/sys/fs/cgroup`, with the manager's root group taken to be the top
/// of that tree.
// port: src/basic/limits-util.c physical_memory partial
fn physical_memory() -> u64 {
    let total = std::fs::read_to_string("/proc/meminfo")
        .ok()
        .and_then(|m| {
            let line = m.lines().find(|l| l.starts_with("MemTotal:"))?;
            line.split_whitespace().nth(1)?.parse::<u64>().ok()
        })
        .map_or(u64::MAX, |kb| kb.saturating_mul(1024));
    match read_number("/sys/fs/cgroup/memory.max") {
        Some(limit) => total.min(limit),
        None => total,
    }
}

/// `system_tasks_max()`, read the same way.
// port: src/basic/limits-util.c system_tasks_max partial
fn system_tasks_max() -> u64 {
    let threads = read_number("/proc/sys/kernel/threads-max").unwrap_or(u64::MAX);
    let pids = read_number("/proc/sys/kernel/pid_max").map_or(u64::MAX, |p| p.saturating_sub(1));
    let group = read_number("/sys/fs/cgroup/pids.max").unwrap_or(u64::MAX);
    threads.min(pids).min(group)
}

/// How the value of a resource limit is written.
#[derive(Clone, Copy, PartialEq, Eq)]
enum LimitKind {
    Number,
    Size,
    Seconds,
    Microseconds,
    Nice,
}

/// `rlimit_parse_table`: the setting, its property for the soft limit,
/// and how the values are written.
const RLIMITS: &[(&str, &str, LimitKind)] = &[
    ("LimitCPU", "LimitCPUSoft", LimitKind::Seconds),
    ("LimitFSIZE", "LimitFSIZESoft", LimitKind::Size),
    ("LimitDATA", "LimitDATASoft", LimitKind::Size),
    ("LimitSTACK", "LimitSTACKSoft", LimitKind::Size),
    ("LimitCORE", "LimitCORESoft", LimitKind::Size),
    ("LimitRSS", "LimitRSSSoft", LimitKind::Size),
    ("LimitNOFILE", "LimitNOFILESoft", LimitKind::Number),
    ("LimitAS", "LimitASSoft", LimitKind::Size),
    ("LimitNPROC", "LimitNPROCSoft", LimitKind::Number),
    ("LimitMEMLOCK", "LimitMEMLOCKSoft", LimitKind::Size),
    ("LimitLOCKS", "LimitLOCKSSoft", LimitKind::Number),
    ("LimitSIGPENDING", "LimitSIGPENDINGSoft", LimitKind::Number),
    ("LimitMSGQUEUE", "LimitMSGQUEUESoft", LimitKind::Size),
    ("LimitNICE", "LimitNICESoft", LimitKind::Nice),
    ("LimitRTPRIO", "LimitRTPRIOSoft", LimitKind::Number),
    ("LimitRTTIME", "LimitRTTIMESoft", LimitKind::Microseconds),
];

/// `rlimit_parse_one()`: `u64::MAX` is `RLIM_INFINITY`.
// port: src/basic/rlimit-util.c rlimit_parse_one tested=settings_differential
fn rlimit_parse_one(kind: LimitKind, val: &[u8]) -> Result<u64, i32> {
    let finite = |u: u64| if u == u64::MAX { Err(ERANGE) } else { Ok(u) };
    match kind {
        LimitKind::Number if val == b"infinity" => Ok(u64::MAX),
        LimitKind::Number => finite(atou(val, u64::MAX)?),
        LimitKind::Size if val == b"infinity" => Ok(u64::MAX),
        LimitKind::Size => finite(parse::parse_size(val, true)?),
        LimitKind::Seconds => match parse::parse_sec(val)? {
            USEC_INFINITY => Ok(u64::MAX),
            t => Ok(t.div_ceil(USEC_PER_SEC)),
        },
        LimitKind::Microseconds => parse::parse_time(val, 1),
        LimitKind::Nice => match val.first() {
            Some(b'+') => match atou(val.get(1..).unwrap_or_default(), u64::MAX)? {
                rl if rl >= 20 => Err(ERANGE),
                rl => Ok(20 - rl),
            },
            Some(b'-') => match atou(val.get(1..).unwrap_or_default(), u64::MAX)? {
                rl if rl > 20 => Err(ERANGE),
                rl => Ok(20 + rl),
            },
            _ => match atou(val, u64::MAX)? {
                rl if rl > 40 => Err(ERANGE),
                rl => Ok(rl),
            },
        },
    }
}

const DIRECTORIES: [&str; 5] =
    ["RuntimeDirectory", "StateDirectory", "CacheDirectory", "LogsDirectory", "ConfigurationDirectory"];

/// `path_compare()` for simplified paths.
// port: src/basic/path-util.c path_compare partial
fn path_compare(a: &[u8], b: &[u8]) -> std::cmp::Ordering {
    a.split(|&c| c == b'/').cmp(b.split(|&c| c == b'/'))
}

/// `contains_instance_specifier_superset()`
// port: src/core/load-fragment.c contains_instance_specifier_superset tested=settings_differential
fn contains_instance_specifier_superset(s: &[u8]) -> bool {
    let Some(at) = s.iter().position(|&c| c == b'@') else {
        return false;
    };
    let rest = s.get(at + 1..).unwrap_or_default();
    let end = rest.iter().rposition(|&c| c == b'.').unwrap_or(rest.len());
    let instance = rest.get(..end).unwrap_or_default();
    if instance == b"%i" {
        return false;
    }
    let mut percent = false;
    for &c in instance {
        if c == b'%' {
            percent = !percent;
        } else if percent {
            if matches!(c, b'n' | b'N' | b'i') {
                return true;
            }
            percent = false;
        }
    }
    false
}

/// `path_below_api_vfs()`
// port: src/basic/mountpoint-util.c path_below_api_vfs tested=settings_differential
fn below_api_vfs(p: &[u8]) -> bool {
    [&b"/dev"[..], b"/proc", b"/sys"].iter().any(|d| path::startswith(p, d).is_some())
}

/// `manager_load_unit()` for a unit that is not loaded yet: the unit
/// `name` as the manager of `scope` reads it from `files`.
// port: src/core/manager.c manager_load_unit partial
pub fn load(files: &UnitFiles, scope: Scope, name: &[u8], getenv: Getenv) -> Result<Unit, LoadError> {
    let parts = resolve::parse(name).ok_or(LoadError::InvalidName)?;
    if parts.is_template() || (parts.is_instance() && !resolve::may_template(parts.ty)) {
        return Err(LoadError::InvalidName);
    }
    let name_str = std::str::from_utf8(name).map_err(|_| LoadError::InvalidName)?;
    let suffix = name::to_type(name_str).ok_or(LoadError::InvalidName)?.as_str();
    let sections = sections_for_unit_type(suffix).ok_or(LoadError::InvalidName)?;

    let found = files.find(name).unwrap_or(ResolvedUnit {
        fragment: None,
        masked: false,
        names: Vec::new(),
        dropins: Vec::new(),
    });
    let fragment_bytes = found.fragment.as_ref().map(|f| f.as_os_str().as_bytes().to_vec());
    let input = UnitInput { fragment_path: fragment_bytes.as_deref(), ..UnitInput::named(name) };
    let facts = facts::unit(scope, &input, getenv).map_err(LoadError::Facts)?;

    let mut l = Loader {
        unit: Unit {
            name: name.to_vec(),
            load_state: LoadState::Loaded,
            load_error: 0,
            fragment: found.fragment.clone(),
            dropins: Vec::new(),
            values: BTreeMap::new(),
            dependencies: Vec::new(),
            mounts_for: Vec::new(),
            conditions: Vec::new(),
            asserts: Vec::new(),
            commands: BTreeMap::new(),
            environment_files: Vec::new(),
            install: Install::default(),
            diagnostics: Vec::new(),
        },
        scope,
        facts,
        files,
        file: PathBuf::new(),
        line: 0,
        start_timeout_defined: false,
        job_running_timeout_set: false,
        ioprio: (2, 4),
        read_only_directories: std::collections::BTreeSet::new(),
        refresh_on_reload_flags: 0,
        refresh_on_reload_set: false,
        status_sets: BTreeMap::new(),
    };

    if suffix == "scope" {
        // scope_load(): a scope is made at run time, never read from a file.
        l.unit.load_state = LoadState::NotFound;
        l.unit.load_error = 2;
        l.unit.fragment = None;
        return Ok(l.unit);
    }
    if suffix == "service" && scope != Scope::System {
        // exec_context_init()
        l.unit.values.insert("KeyringMode", str_value("inherit"));
    }
    match &found.fragment {
        Some(_) if found.masked => {
            l.unit.load_state = LoadState::Masked;
            l.describe_by_path(suffix);
            return Ok(l.unit);
        }
        Some(fragment) => {
            if let Err(errno) = l.read_file(fragment, sections) {
                l.unit.load_state = if errno == ENOEXEC { LoadState::BadSetting } else { LoadState::Error };
                l.unit.load_error = errno;
                return Ok(l.unit);
            }
        }
        // Most types need a unit file; the others make do with drop-ins,
        // or with nothing at all.
        None if !matches!(suffix, "device" | "slice" | "scope") => {
            l.unit.load_state = LoadState::NotFound;
            l.unit.load_error = 2;
            return Ok(l.unit);
        }
        None => {}
    }
    for dropin in &found.dropins {
        // What goes wrong in a drop-in stays in the drop-in.
        let _ = l.read_file(dropin, sections);
    }
    l.unit.dropins = found.dropins;
    if suffix == "service" {
        l.service_loaded();
    }
    if suffix == "slice" && l.unit.load_state == LoadState::Loaded && !name::slice_name_is_valid_bytes(&l.unit.name) {
        // slice_load(): slice_add_parent_slice() cannot name the parent
        // of such a slice (slice_build_parent_slice(), -EINVAL), and
        // that ends the loading before slice_verify() gets to say so.
        l.unit.load_state = LoadState::Error;
        l.unit.load_error = EINVAL;
        return Ok(l.unit);
    }
    l.describe_by_path(suffix);
    if l.unit.load_state == LoadState::Loaded && !validate_on_termination_job_modes(&l.unit) {
        // unit_load() fails with what unit_validate() returns.
        l.unit.load_state = LoadState::BadSetting;
        l.unit.load_error = ENOEXEC;
    }
    Ok(l.unit)
}

/// `unit_validate_on_termination_job_modes()`: with
/// `OnSuccessJobMode=isolate` or `OnFailureJobMode=isolate` there may be
/// one unit to isolate, not several. Units are told apart by name here,
/// where upstream has merged the names of one unit.
// port: src/core/unit.c unit_validate_on_termination_job_modes partial
fn validate_on_termination_job_modes(unit: &Unit) -> bool {
    [("OnSuccess", "OnSuccessJobMode"), ("OnFailure", "OnFailureJobMode")].iter().all(|(dependency, job_mode)| {
        if !matches!(unit.values.get(job_mode), Some(Value::Str(m)) if m == b"isolate") {
            return true;
        }
        let mut names = unit.dependencies.iter().filter(|(kind, _)| kind == dependency).map(|(_, name)| name);
        match names.next() {
            Some(first) => names.all(|n| n == first),
            None => true,
        }
    })
}

/// The properties [`Unit::show`] prints for every unit, with the values
/// they have when no unit file sets them.
fn unit_defaults() -> Vec<(&'static str, Value)> {
    let b = |n: &'static str, v: bool| (n, Value::Bool(v));
    let s = |n: &'static str, v: &str| (n, str_value(v));
    vec![
        ("Documentation", Value::Strv(Vec::new())),
        s("SourcePath", ""),
        b("StopWhenUnneeded", false),
        b("RefuseManualStart", false),
        b("RefuseManualStop", false),
        b("AllowIsolate", false),
        b("DefaultDependencies", true),
        b("SurviveFinalKillSignal", false),
        s("OnSuccessJobMode", "fail"),
        s("OnFailureJobMode", "replace"),
        ("JobTimeoutUSec", Value::Usec(USEC_INFINITY)),
        ("JobRunningTimeoutUSec", Value::Usec(USEC_INFINITY)),
        s("JobTimeoutAction", "none"),
        s("JobTimeoutRebootArgument", ""),
        ("StartLimitIntervalUSec", Value::Usec(10 * USEC_PER_SEC)),
        ("StartLimitBurst", Value::U32(5)),
        s("StartLimitAction", "none"),
        s("FailureAction", "none"),
        s("SuccessAction", "none"),
        s("RebootArgument", ""),
        s("CollectMode", "inactive"),
    ]
}

/// The properties of the control group context (`bus_cgroup_vtable` in
/// `dbus-cgroup.c`) among those of [`service_defaults`]: what a slice has
/// of them.
const CGROUP_PROPERTIES: &[&str] = &[
    "CPUWeight", "StartupCPUWeight", "IOWeight", "StartupIOWeight", "CPUQuotaPerSecUSec", "CPUQuotaPeriodUSec",
    "ManagedOOMMemoryPressureLimit", "ManagedOOMMemoryPressureDurationUSec", "ManagedOOMPreference", "MemoryPressureWatch",
    "CPUPressureWatch", "IOPressureWatch", "CPUSetPartition", "AllowedCPUs", "StartupAllowedCPUs", "AllowedMemoryNodes",
    "StartupAllowedMemoryNodes", "DelegateSubgroup", "DevicePolicy", "CoredumpReceive", "IOAccounting", "IPAccounting",
    "MemoryAccounting", "MemoryZSwapWriteback", "TasksAccounting", "Delegate", "MemoryMin", "MemoryLow", "StartupMemoryLow",
    "MemoryHigh", "StartupMemoryHigh", "MemoryMax", "StartupMemoryMax", "MemorySwapMax", "StartupMemorySwapMax", "MemoryZSwapMax",
    "StartupMemoryZSwapMax",
];

/// The defaults of the settings of `[Slice]`: the control group ones,
/// and the slice's own (`slice_init()`).
fn slice_defaults() -> Vec<(&'static str, Value)> {
    let mut d: Vec<(&'static str, Value)> =
        service_defaults().into_iter().filter(|(n, _)| CGROUP_PROPERTIES.contains(n)).collect();
    for name in ["ConcurrencySoftMax", "ConcurrencyHardMax", "ActivatingConcurrencyMax"] {
        d.push((name, Value::U32(u32::MAX)));
    }
    d
}

/// The same for the settings of `[Service]`.
fn service_defaults() -> Vec<(&'static str, Value)> {
    let b = |n: &'static str, v: bool| (n, Value::Bool(v));
    let s = |n: &'static str, v: &str| (n, str_value(v));
    let t = |n: &'static str, v: u64| (n, Value::Usec(v));
    vec![
        s("ExitType", "main"),
        ("CPUWeight", Value::U64(u64::MAX)),
        ("StartupCPUWeight", Value::U64(u64::MAX)),
        ("IOWeight", Value::U64(u64::MAX)),
        ("StartupIOWeight", Value::U64(u64::MAX)),
        t("CPUQuotaPerSecUSec", USEC_INFINITY),
        t("CPUQuotaPeriodUSec", USEC_INFINITY),
        ("ManagedOOMMemoryPressureLimit", Value::U32(0)),
        t("ManagedOOMMemoryPressureDurationUSec", USEC_INFINITY),
        s("ManagedOOMPreference", "none"),
        s("MemoryPressureWatch", "auto"),
        s("CPUPressureWatch", "auto"),
        s("IOPressureWatch", "auto"),
        s("MemoryTHP", "inherit"),
        s("CPUSetPartition", ""),
        s("NUMAPolicy", "n/a"),
        ("NUMAMask", Value::CpuSet(Vec::new())),
        ("CPUAffinity", Value::CpuSet(Vec::new())),
        ("CPUAffinityFromNUMA", Value::Bool(false)),
        ("AllowedCPUs", Value::CpuSet(Vec::new())),
        ("StartupAllowedCPUs", Value::CpuSet(Vec::new())),
        ("AllowedMemoryNodes", Value::CpuSet(Vec::new())),
        ("StartupAllowedMemoryNodes", Value::CpuSet(Vec::new())),
        ("CPUSchedulingPolicy", Value::I32(0)),
        ("CPUSchedulingPriority", Value::I32(0)),
        ("SecureBits", Value::I32(0)),
        s("MountFlags", ""),
        s("DelegateSubgroup", ""),
        s("StateDirectoryQuota", "[not set]"),
        s("CacheDirectoryQuota", "[not set]"),
        s("LogsDirectoryQuota", "[not set]"),
        ("LogLevelMax", Value::I32(-1)),
        ("SyslogPriority", Value::I32(30)),
        s("Restart", "no"),
        s("RestartMode", "normal"),
        s("NotifyAccess", "none"),
        t("RestartUSec", 100 * USEC_PER_MSEC),
        ("RestartSteps", Value::U32(0)),
        t("RestartMaxDelayUSec", USEC_INFINITY),
        t("RestartRandomizedDelayUSec", 0),
        t("TimeoutStartUSec", 90 * USEC_PER_SEC),
        t("TimeoutStopUSec", 90 * USEC_PER_SEC),
        s("TimeoutStartFailureMode", "terminate"),
        s("TimeoutStopFailureMode", "terminate"),
        t("RuntimeMaxUSec", USEC_INFINITY),
        t("RuntimeRandomizedExtraUSec", 0),
        b("RootDirectoryStartOnly", false),
        b("RemainAfterExit", false),
        b("GuessMainPID", true),
        s("PIDFile", ""),
        s("BusName", ""),
        ("FileDescriptorStoreMax", Value::U32(0)),
        s("FileDescriptorStorePreserve", "restart"),
        s("KillMode", "control-group"),
        ("KillSignal", Value::I32(15)),
        ("FinalKillSignal", Value::I32(9)),
        ("WatchdogSignal", Value::I32(6)),
        ("ReloadSignal", Value::I32(1)),
        b("SendSIGKILL", true),
        b("SendSIGHUP", false),
        ("Environment", Value::Strv(Vec::new())),
        s("User", ""),
        s("Group", ""),
        ("SupplementaryGroups", Value::Strv(Vec::new())),
        s("WorkingDirectory", ""),
        s("RootDirectory", ""),
        b("NonBlocking", false),
        b("TTYReset", false),
        b("TTYVHangup", false),
        b("TTYVTDisallocate", false),
        s("TTYPath", ""),
        b("IgnoreSIGPIPE", true),
        b("NoNewPrivileges", false),
        b("LockPersonality", false),
        b("MemoryDenyWriteExecute", false),
        b("RestrictRealtime", false),
        b("RestrictSUIDSGID", false),
        b("RemoveIPC", false),
        b("PrivateDevices", false),
        b("PrivateNetwork", false),
        b("PrivateIPC", false),
        b("ProtectClock", false),
        b("ProtectKernelTunables", false),
        b("ProtectKernelModules", false),
        b("ProtectKernelLogs", false),
        b("DynamicUser", false),
        b("CPUSchedulingResetOnFork", false),
        b("SyslogLevelPrefix", true),
        s("SyslogIdentifier", ""),
        s("UtmpIdentifier", ""),
        s("PAMName", ""),
        s("ProtectSystem", "no"),
        s("ProtectHome", "no"),
        s("ProtectProc", "default"),
        s("ProcSubset", "all"),
        s("RuntimeDirectoryPreserve", "no"),
        s("UtmpMode", "init"),
        s("DevicePolicy", "auto"),
        s("KeyringMode", "private"),
        s("PrivatePIDs", "no"),
        s("PrivateBPF", "no"),
        s("StandardInput", "null"),
        s("StandardOutput", "inherit"),
        s("StandardError", "inherit"),
        b("CacheDirectoryAccounting", false),
        b("CoredumpReceive", false),
        b("IOAccounting", false),
        b("IPAccounting", false),
        b("LogsDirectoryAccounting", false),
        b("StateDirectoryAccounting", false),
        b("MemoryAccounting", true),
        b("MemoryZSwapWriteback", true),
        b("TasksAccounting", true),
        b("RootEphemeral", false),
        b("MemoryKSM", false),
        b("Delegate", false),
        b("ProtectHostname", false),
        ("MemoryMin", Value::U64(0)),
        ("MemoryLow", Value::U64(0)),
        ("StartupMemoryLow", Value::U64(0)),
        ("MemoryHigh", Value::U64(u64::MAX)),
        ("StartupMemoryHigh", Value::U64(u64::MAX)),
        ("MemoryMax", Value::U64(u64::MAX)),
        ("StartupMemoryMax", Value::U64(u64::MAX)),
        ("MemorySwapMax", Value::U64(u64::MAX)),
        ("StartupMemorySwapMax", Value::U64(u64::MAX)),
        ("MemoryZSwapMax", Value::U64(u64::MAX)),
        ("StartupMemoryZSwapMax", Value::U64(u64::MAX)),
        ("CapabilityBoundingSet", Value::U64(CAP_MASK_ALL)),
        ("AmbientCapabilities", Value::U64(0)),
        ("RestrictNamespaces", Value::U64(u64::MAX)),
        ("DelegateNamespaces", Value::U64(u64::MAX)),
        ("SuccessExitStatus", Value::Str(Vec::new())),
        ("RestartPreventExitStatus", Value::Str(Vec::new())),
        ("RestartForceExitStatus", Value::Str(Vec::new())),
        ("ReadWritePaths", Value::Strv(Vec::new())),
        ("ReadOnlyPaths", Value::Strv(Vec::new())),
        ("InaccessiblePaths", Value::Strv(Vec::new())),
        ("ExecPaths", Value::Strv(Vec::new())),
        ("NoExecPaths", Value::Strv(Vec::new())),
        ("ExtensionDirectories", Value::Strv(Vec::new())),
        ("PassEnvironment", Value::Strv(Vec::new())),
        ("UnsetEnvironment", Value::Strv(Vec::new())),
        ("ExecSearchPath", Value::Strv(Vec::new())),
        ("RefreshOnReload", Value::Strv(Vec::new())),
        s("LogNamespace", ""),
        s("Personality", ""),
        ("RuntimeDirectory", Value::Strv(Vec::new())),
        ("StateDirectory", Value::Strv(Vec::new())),
        ("CacheDirectory", Value::Strv(Vec::new())),
        ("LogsDirectory", Value::Strv(Vec::new())),
        ("ConfigurationDirectory", Value::Strv(Vec::new())),
        b("PrivateMounts", false),
        s("RootImage", ""),
        s("RootMStack", ""),
        s("RootVerity", ""),
        s("IPCNamespacePath", ""),
        s("NetworkNamespacePath", ""),
        s("UserNamespacePath", ""),
        s("USBFunctionDescriptors", ""),
        s("USBFunctionStrings", ""),
        ("UMask", Value::U32(0o022)),
        ("RuntimeDirectoryMode", Value::U32(0o755)),
        ("StateDirectoryMode", Value::U32(0o755)),
        ("CacheDirectoryMode", Value::U32(0o755)),
        ("LogsDirectoryMode", Value::U32(0o755)),
        ("ConfigurationDirectoryMode", Value::U32(0o755)),
        t("TimeoutCleanUSec", USEC_INFINITY),
        t("LogRateLimitIntervalUSec", 0),
        ("LogRateLimitBurst", Value::U32(0)),
    ]
}

impl Unit {
    /// The unit's properties as `systemctl show` prints them: name and
    /// value of each line, for the properties this port covers. A property
    /// that `systemctl show` prints nothing for, because it is empty, is
    /// left out here too.
    pub fn show(&self) -> Vec<(String, Vec<u8>)> {
        let mut out: Vec<(String, Vec<u8>)> = Vec::new();
        let mut line = |name: &str, v: Vec<u8>| out.push((name.to_owned(), v));
        line("LoadState", self.load_state.as_str().as_bytes().to_vec());
        // Set when the unit is made, by the types that are not started by hand.
        let ignore_on_isolate = match self.values.get("IgnoreOnIsolate") {
            Some(Value::Bool(b)) => *b,
            _ => [&b".automount"[..], b".device", b".mount", b".scope", b".slice", b".swap"].iter().any(|t| self.name.ends_with(t)),
        };
        line("IgnoreOnIsolate", if ignore_on_isolate { b"yes".to_vec() } else { b"no".to_vec() });
        // unit_description()
        line(
            "Description",
            match self.values.get("Description") {
                Some(Value::Str(d)) if !d.is_empty() => d.clone(),
                _ => self.name.clone(),
            },
        );

        let service = self.name.ends_with(b".service");
        let mut defaults = unit_defaults();
        let slice = self.name.ends_with(b".slice");
        if service {
            defaults.extend(service_defaults());
        } else if slice {
            defaults.extend(slice_defaults());
        }
        // device_init(): a device has the manager's device timeout.
        let device_timeout = Value::Usec(90 * USEC_PER_SEC);
        for (name, default) in &defaults {
            let default = if *name == "JobRunningTimeoutUSec" && self.name.ends_with(b".device") { &device_timeout } else { default };
            let v = self.values.get(name).unwrap_or(default);
            if *name == "CPUAffinity" && matches!(self.values.get("CPUAffinityFromNUMA"), Some(Value::Bool(true))) {
                // property_get_cpu_affinity()
                let nodes = match self.values.get("NUMAMask") {
                    Some(Value::CpuSet(bits)) => bits.as_slice(),
                    _ => &[],
                };
                if let Some(text) = numa_to_cpu_set(nodes).ok().and_then(|c| format_value(name, &Value::CpuSet(c.bits))) {
                    line(name, text);
                }
                continue;
            }
            // numa_policy_get_type(): nodes without a policy are preferred.
            if *name == "NUMAPolicy"
                && !self.values.contains_key(name)
                && matches!(self.values.get("NUMAMask"), Some(Value::CpuSet(bits)) if !bits.is_empty())
            {
                line(name, b"preferred".to_vec());
                continue;
            }
            if let Some(text) = format_value(name, v) {
                line(name, text);
            }
        }
        if slice {
            // What the manager's own default decides unless it is set.
            if let Some(text) = self.values.get("TasksMax").and_then(|v| format_value("TasksMax", v)) {
                line("TasksMax", text);
            }
        }
        if !service {
            return out;
        }
        // Set by service_add_extras(), which a unit file that cannot be
        // read does not get to.
        if let Some(Value::Str(t)) = self.values.get("Type") {
            line("Type", t.clone());
        }
        if let Some(Value::Str(t)) = self.values.get("OOMPolicy") {
            line("OOMPolicy", t.clone());
        }
        // The two halves of the syslog priority.
        let priority = match self.values.get("SyslogPriority") {
            Some(Value::I32(p)) => *p,
            _ => 30,
        };
        line("SyslogLevel", (priority & 7).to_string().into_bytes());
        line("SyslogFacility", (priority >> 3).to_string().into_bytes());
        // Without the setting it is the manager's own.
        if let Some(v) = self.values.get("CoredumpFilter") {
            if let Some(text) = format_value("CoredumpFilter", v) {
                line("CoredumpFilter", text);
            }
        }
        // The signal for a restart is the one for a stop unless it is set.
        let signal = |n: &str| match self.values.get(n) {
            Some(Value::I32(s)) => Some(*s),
            _ => None,
        };
        let restart_signal = signal("RestartKillSignal").or(signal("KillSignal")).unwrap_or(15);
        line("RestartKillSignal", restart_signal.to_string().into_bytes());
        // exec_context_fdname()
        for (stream, fallback) in [("StandardInput", "stdin"), ("StandardOutput", "stdout"), ("StandardError", "stderr")] {
            let name = format!("{stream}FileDescriptorName");
            if matches!(self.values.get(stream), Some(Value::Str(t)) if t == b"fd") {
                match self.values.get(name.as_str()) {
                    Some(Value::Str(n)) if !n.is_empty() => line(&name, n.clone()),
                    _ => line(&name, fallback.as_bytes().to_vec()),
                }
            }
        }
        // Settings with a yes or no for older clients and the word for newer ones.
        for (name, default) in [("PrivateTmp", "no"), ("PrivateUsers", "no"), ("ProtectControlGroups", "no")] {
            let v = match self.values.get(name) {
                Some(Value::Str(s)) => s.clone(),
                _ => default.as_bytes().to_vec(),
            };
            line(name, if v == b"no" { b"no".to_vec() } else { b"yes".to_vec() });
            line(&format!("{name}Ex"), v);
        }
        // What the manager's own limits and defaults decide unless set.
        for name in ["Nice", "OOMScoreAdjust", "IOSchedulingClass", "IOSchedulingPriority", "FailureActionExitStatus", "SuccessActionExitStatus", "TasksMax"]
            .into_iter()
            .chain(RLIMITS.iter().flat_map(|(hard, soft, _)| [*hard, *soft]))
        {
            if let Some(text) = self.values.get(name).and_then(|v| format_value(name, v)) {
                line(name, text);
            }
        }
        for (key, commands) in &self.commands {
            for c in commands {
                let argv = c.argv.iter().map(|a| String::from_utf8_lossy(a).into_owned()).collect::<Vec<_>>().join(" ");
                let path = String::from_utf8_lossy(&c.path);
                const TAIL: &str = "start_time=[n/a] ; stop_time=[n/a] ; pid=0 ; code=(null) ; status=0/0 }";
                line(
                    key,
                    format!(
                        "{{ path={path} ; argv[]={argv} ; ignore_errors={} ; {TAIL}",
                        if c.ignore_failure { "yes" } else { "no" }
                    )
                    .into_bytes(),
                );
                let flags = [
                    (c.ignore_failure, "ignore-failure"),
                    (c.fully_privileged, "privileged"),
                    (c.no_setuid, "no-setuid"),
                    (c.no_env_expand, "no-env-expand"),
                    (c.via_shell, "via-shell"),
                ]
                .iter()
                .filter(|(on, _)| *on)
                .map(|(_, n)| *n)
                .collect::<Vec<_>>()
                .join(" ");
                line(
                    &format!("{key}Ex"),
                    format!("{{ path={path} ; argv[]={argv} ; flags={flags} ; {TAIL}").into_bytes(),
                );
            }
        }
        for (path, optional) in &self.environment_files {
            let mut v = path.clone();
            v.extend_from_slice(format!(" (ignore_errors={})", if *optional { "yes" } else { "no" }).as_bytes());
            line("EnvironmentFiles", v);
        }
        out
    }

    /// The `errno` `systemctl show` fails with for this unit, when a
    /// property cannot be read: upstream then prints no property at all.
    /// The one case covered is `CPUAffinity=numa` with a node in
    /// `NUMAMask=` whose `cpulist` the host does not have
    /// (`property_get_cpu_affinity()`; docs/upstream-issues.md, entry 34).
    pub fn show_error(&self) -> Option<i32> {
        if !matches!(self.values.get("CPUAffinityFromNUMA"), Some(Value::Bool(true))) {
            return None;
        }
        let nodes = match self.values.get("NUMAMask") {
            Some(Value::CpuSet(bits)) => bits.as_slice(),
            _ => &[],
        };
        numa_to_cpu_set(nodes).err()
    }

    /// The names [`Unit::show`] may print for a unit called `name`. A
    /// comparison with `systemctl show` is about these lines.
    pub fn shown_properties(name: &[u8]) -> Vec<String> {
        let mut names: Vec<String> = vec!["LoadState".to_owned(), "Description".to_owned(), "IgnoreOnIsolate".to_owned()];
        names.extend(unit_defaults().iter().map(|(n, _)| (*n).to_owned()));
        if name.ends_with(b".slice") {
            names.extend(slice_defaults().iter().map(|(n, _)| (*n).to_owned()));
            names.push("TasksMax".to_owned());
        }
        if name.ends_with(b".service") {
            names.extend(service_defaults().iter().map(|(n, _)| (*n).to_owned()));
            for k in [
                "ExecCondition",
                "ExecStartPre",
                "ExecStart",
                "ExecStartPost",
                "ExecReload",
                "ExecReloadPost",
                "ExecStop",
                "ExecStopPost",
            ] {
                names.push(k.to_owned());
                names.push(format!("{k}Ex"));
            }
            names.push("EnvironmentFiles".to_owned());
            for n in [
                "StandardInputFileDescriptorName", "StandardOutputFileDescriptorName", "StandardErrorFileDescriptorName",
                "Type", "OOMPolicy", "RestartKillSignal", "PrivateTmp", "PrivateTmpEx", "PrivateUsers", "PrivateUsersEx",
                "ProtectControlGroups", "ProtectControlGroupsEx", "Nice", "OOMScoreAdjust", "IOSchedulingClass",
                "IOSchedulingPriority", "FailureActionExitStatus", "SuccessActionExitStatus", "TasksMax",
                "SyslogLevel", "SyslogFacility", "CoredumpFilter",
            ] {
                names.push(n.to_owned());
            }
            for (hard, soft, _) in RLIMITS {
                names.push((*hard).to_owned());
                names.push((*soft).to_owned());
            }
        }
        names
    }
}
