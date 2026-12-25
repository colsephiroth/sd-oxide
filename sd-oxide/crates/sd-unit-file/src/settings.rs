// SPDX-License-Identifier: LGPL-2.1-or-later
//! Typed unit settings: what the manager makes of the assignments in a
//! unit file and its drop-ins. A port of the `config_parse_*()` functions
//! of systemd v263's `src/core/load-fragment.c` and
//! `src/shared/conf-parser.c` for `[Unit]`, `[Install]`, `[Service]`,
//! `[Path]`, `[Timer]` and, in part, `[Socket]`,
//! of the loading around them (`unit_load_fragment()`,
//! `unit_load_dropin()` in `src/core/load-dropin.c`, `unit_load()` in
//! `src/core/unit.c`, with the `.wants`, `.requires` and `.upholds`
//! directories and the unit files the system manager carries for when
//! none is on disk, `builtin_units.rs`) and of what a service adds to itself once it is
//! loaded (`service_add_extras()`, `service_verify()` in
//! `src/core/service.c`).
//!
//! Which function reads which key is upstream's table, converted to
//! `settings_table.rs`. [`covers`] says which of those functions are
//! ported; an assignment of any other key is kept out of the result and
//! out of the diagnostics. Ported are all of `[Unit]`, all of
//! `[Install]`, all 10 keys of `[Path]`, all 17 keys of `[Timer]`, 281 of
//! the 304 keys of `[Service]` and 76 of the 80 of `[Slice]`. Of `[Socket]`
//! the socket's own options are read: the eight `Listen*=` keys,
//! `Symlinks=`, `FileDescriptorName=`, `Service=` and every scalar, string,
//! timeout, `XAttr*=` and rate-limit option of the section (with `Accept=`,
//! which `FileDescriptorName=` and the rate-limit defaults need). The four
//! `Exec*=` commands (`config_parse_exec`) and the `ExecContext`,
//! `CGroupContext` and `KillContext` keys the section shares with services
//! are not read, nor are the sections of the other unit types. The cgroup
//! network settings `IPAddressAllow=`/`IPAddressDeny=`,
//! `SocketBindAllow=`/`SocketBindDeny=`, `RestrictNetworkInterfaces=` and
//! `BindNetworkInterface=` are read for `[Service]` and `[Slice]`; `NFTSet=`
//! is parsed by upstream but not read here, since `systemctl show` renders
//! its `a(iiss)` property as "[unprintable]" and omits it without `--all`, so
//! its value cannot be compared. Not ported of
//! the covered sections, in the
//! order of how often distributions use them: `SystemCallFilter=`,
//! `SystemCallArchitectures=`,
//! `SystemCallErrorNumber=`,
//! `LogFilterPatterns=`, the images
//! and their policies, `NFTSet=` and the rest of the
//! cgroup BPF
//! settings.
//!
//! The values of single settings are parsed by `parse.rs`, `percent.rs`,
//! `context.rs` and `cpu_set.rs`, command lines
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
//!   (`SCHED_EXT` from that version on; see `context::sched_priority_range()`);
//! - `NUMAMask=all` is the nodes `/sys/devices/system/node` has as this
//!   process reads it, and with `CPUAffinity=numa` every node of the mask
//!   that has a `cpulist` there is read. Where one has none, `systemctl
//!   show` fails for the whole unit upstream; [`Unit::show_error`] says
//!   so, and [`Unit::show`] leaves `CPUAffinity` out;
//! - a unit that systemd-oomd may kill does not load where the control group
//!   controllers cannot be read, as this process finds them
//!   (`unit_add_oomd_dependencies()`).
//!
//! `WatchdogSec=` is parsed but not shown, since `WatchdogUSec` reads as
//! infinity before a service has started (docs/upstream-issues.md, 20).

use crate::calendar;
use crate::command::{self, ExecEnd};
use crate::context::{self, ExecQuota, OomRules, Refused};
use crate::localtime;
use crate::cpu_set::{self, CpuSet, ParsedCpuSet, Problem};
use crate::dropin::{cescape_char, xescape};
use crate::socket_address::{self, SocketError};
use crate::env::{self, ARG_MAX};
use crate::escape;
use crate::facts::{self, FactsError, Getenv, UnitInput};
use crate::lexer::{lex, Sections};
use crate::image_policy;
use crate::lookup::{self, DependencyEntry, ResolvedUnit, UnitFiles};
use crate::name;
use crate::parse::{self, AtoFlags, EINVAL, ERANGE, USEC_INFINITY, USEC_PER_MSEC, USEC_PER_SEC};
use crate::path::{self, PathProblem};
use crate::percent;
use crate::resolve::{self, Scope};
use crate::settings_table::{Item, ITEMS};
use crate::specifier::{self, Facts, PrintfError, Table};
use crate::unit::sections_for_unit_type;
use crate::words::{extract_first_word, extract_many_words, ExtractError, ExtractFlags};
use sd_verified::hex::{hexmem, unhexchar};
use sd_verified::utf8::{push_utf8, unichar_is_valid, utf8_valid};
use std::collections::BTreeMap;
use std::ffi::OsStr;
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::path::{Path, PathBuf};

/// `SD_BUS_MAXIMUM_NAME_LENGTH`
const BUS_NAME_MAX: usize = 255;
const ENOEXEC: i32 = 8;
/// `EXEC_STDIN_DATA_MAX`: the cap on a service's accumulated standard input.
const EXEC_STDIN_DATA_MAX: usize = 64 * 1024 * 1024;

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
    /// A signed 64-bit value (`long`), for `MessageQueueMaxMessages=` and
    /// `MessageQueueMessageSize=`, which `systemctl show` prints as `x`.
    I64(i64),
    U32(u32),
    U64(u64),
    /// Microseconds.
    Usec(u64),
    Str(Vec<u8>),
    Strv(Vec<Vec<u8>>),
    /// A set of CPUs or NUMA nodes: a bit for each number below what is
    /// allocated (`crate::cpu_set::CpuSet`).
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

/// One `OpenFile=` entry (`OpenFile` in `src/shared/open-file.h`): the
/// absolute path, the file-descriptor name (empty when it is the path's
/// own file name, as `open_file_to_string()` leaves it out then), and the
/// `OPENFILE_*` flags as a bit set.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OpenFileEntry {
    pub path: Vec<u8>,
    pub fdname: Vec<u8>,
    pub flags: u8,
}

/// One `BindPaths=`/`BindReadOnlyPaths=` entry (`BindMount` in
/// `src/core/namespace.h`). The two keys share one list, told apart by
/// `read_only`, so `systemctl show` renders `BindPaths` from the entries
/// with `read_only` false and `BindReadOnlyPaths` from those with it true.
/// An empty assignment of either key clears the whole list.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BindMount {
    /// The source, already specifier-expanded and simplified, without the
    /// leading `-` that turns on `ignore_enoent`.
    pub source: Vec<u8>,
    /// The destination, defaulting to `source` when none is given.
    pub destination: Vec<u8>,
    pub read_only: bool,
    /// `rbind` (the default) rather than `norbind`; `MS_REC` in the bus
    /// property, which `systemctl show` renders as `:rbind`.
    pub recursive: bool,
    /// The `-` prefix on the source, rendered as a leading `-`.
    pub ignore_enoent: bool,
}

/// One `MountImages=`/`ExtensionImages=` entry (`MountImage` in
/// `src/core/namespace.h`). Both keys append to their own list
/// (`mount_image_add()`), and an empty assignment of either clears its
/// list. `ExtensionImages=` has no destination, so `destination` is empty
/// for it; `systemctl show` renders the two as the struct arrays
/// `MountImages=` ("a(ssba(ss))") and `ExtensionImages=` ("a(sba(ss))").
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ImageMount {
    /// The source, specifier-expanded and simplified, without the leading
    /// `-` that turns on `ignore_enoent`.
    pub source: Vec<u8>,
    /// The destination, specifier-expanded and simplified. Empty for an
    /// `ExtensionImages=` entry, which has none.
    pub destination: Vec<u8>,
    /// The `-` prefix on the source, rendered as a leading `-`.
    pub ignore_enoent: bool,
    /// The per-partition mount options, as (designator index, options), in
    /// designator order (`bus_append_mount_options()` walks the designators
    /// in order). Only non-empty options are kept.
    pub options: Vec<(usize, Vec<u8>)>,
}

/// One `SetCredential=`/`SetCredentialEncrypted=` entry (`ExecSetCredential`
/// in `src/core/exec-credential.h`). `systemctl show` renders these as the
/// struct arrays `SetCredential=`/`SetCredentialEncrypted=` ("a(say)"), which
/// it does not print in its text output, so the only property they move is
/// `Type=`: a successfully stored credential makes
/// `exec_context_has_credentials()` true, which defaults an unset `Type=` to
/// `exec`. The data itself is kept only for that presence check, so it is not
/// stored. An empty assignment of either key clears the whole list, and a
/// later entry with an id already present replaces it (last wins,
/// `exec_context_put_set_credential()`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SetCredential {
    /// The credential name, already specifier-expanded and validated by
    /// `credential_name_valid()`.
    pub id: Vec<u8>,
    /// `SetCredentialEncrypted=` rather than `SetCredential=`.
    pub encrypted: bool,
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

/// One `Listen*=` port of a `.socket` unit, rendered the way `systemctl
/// show` prints it as a `Listen=` entry (`<address> (<Type>)`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SocketPort {
    /// The `socket_port_type_to_string()` name: `Stream`, `Datagram`,
    /// `SequentialPacket`, `Netlink`, `Special`, `MessageQueue`, `FIFO` or
    /// `USBFunction`.
    pub type_name: &'static str,
    /// The rendered address (`socket_port_to_address()`).
    pub address: Vec<u8>,
    /// `socket_find_symlink_target()`: the file-system node this port is, for
    /// a `FIFO` or an `AF_UNIX` file-system socket; `None` otherwise.
    pub fs_path: Option<Vec<u8>>,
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
    /// A `.path` unit's path specs, in the order the file gives them, as
    /// (`PathExists` and its like, path). `systemctl show` prints them
    /// newest first (`config_parse_path_spec()` prepends).
    pub path_specs: Vec<(&'static str, Vec<u8>)>,
    /// A `.socket` unit's `Listen*=` ports, in the order the file gives them
    /// (`LIST_APPEND`), which is also how `systemctl show` prints `Listen=`
    /// (`property_get_listen()`). An empty assignment of any `Listen*=` key
    /// clears the whole list (`socket_free_ports()`).
    pub socket_ports: Vec<SocketPort>,
    /// A `.socket` unit's `FileDescriptorName=`: `None` until set, an empty
    /// assignment clears it. `systemctl show` prints it, defaulting to the
    /// unit's own name when unset (`socket_fdname()`, with `Accept=no`).
    pub socket_fdname: Option<Vec<u8>>,
    /// A `.socket` unit's extended attributes from `XAttrEntryPoint=`,
    /// `XAttrListen=` and `XAttrAccept=`, as (property name, name, value) in
    /// the order the files give them (`strv_push_pair` appends). The property
    /// name is `XAttrEntryPoint`, `XAttrListen` or `XAttrAccept`; both the
    /// name (which begins with `user.`) and the value are specifier-expanded.
    /// `systemctl show` prints one `KEY=name=value` line per pair. An empty
    /// assignment of a key clears that key's pairs (`strv_free`).
    pub socket_xattr: Vec<(&'static str, Vec<u8>, Vec<u8>)>,
    /// Whether `socket_add_extras()` ran, which it does only once the fragment
    /// and drop-ins have loaded without a fatal error (`socket_load()` calls
    /// it when `load_state == UNIT_LOADED`), before `socket_verify()`. It is
    /// what resets the trigger and poll rate limits from `RATELIMIT_OFF` to
    /// their real defaults, so `systemctl show` prints the `RATELIMIT_OFF`
    /// sentinels (`infinity`, `4294967295`) for a `.socket` whose fragment
    /// failed to parse, and the resolved defaults for one that merely failed
    /// `socket_verify()`.
    pub socket_extras: bool,
    /// Whether `swap_add_extras()` ran, which it does only once the fragment
    /// and drop-ins have loaded without a fatal error (`swap_load()` calls it
    /// when `load_state == UNIT_LOADED`), before `swap_verify()`. It is what
    /// resolves `What=` (from the fragment or, when unset, from the unit
    /// name), so `systemctl show` prints `What=`, and a non-`-1` `Priority=`
    /// and `Options=`, only for a `.swap` whose fragment loaded; a `.swap`
    /// whose fragment failed to parse shows `Priority=-1` and no `What=` or
    /// `Options=` (`swap_get_priority()`/`property_get_options()` read
    /// `from_fragment`, which `swap_add_extras()` sets).
    pub swap_extras: bool,
    /// Whether `mount_add_extras()` ran, which `mount_load()` does only once
    /// the fragment and drop-ins have loaded without a fatal error
    /// (`load_state == UNIT_LOADED`). It sets `m->from_fragment` and resolves
    /// `Where=` (from the fragment or, when unset, from the unit name), so
    /// `systemctl show` prints `Where=`, `What=`, `Options=` and `Type=` only
    /// for a `.mount` whose fragment loaded; one whose fragment failed to parse
    /// shows none of those (their getters read `from_fragment`, or `m->where`,
    /// which `mount_add_extras()` sets). The `mode`, `bool` and `USec`
    /// properties always print, from their defaults.
    pub mount_extras: bool,
    /// Whether `automount_add_extras()` ran, which `automount_load()` does only
    /// once the fragment and drop-ins have loaded without a fatal error
    /// (`load_state == UNIT_LOADED`). It resolves `Where=` from the unit name
    /// when the fragment leaves it unset (`automount_set_where()`), so
    /// `systemctl show` prints `Where=` and `ExtraOptions=` only for a
    /// `.automount` whose fragment loaded; `DirectoryMode=`,
    /// `TimeoutIdleUSec=` and `Result=` always print from their defaults.
    pub automount_extras: bool,
    /// A `.timer` unit's monotonic timer values, in the order the file gives
    /// them, as (the `…USec` base name `systemctl show` prints,
    /// e.g. `OnActiveUSec`, the value in µs). `systemctl show` prints them
    /// newest first (`config_parse_timer()` prepends).
    pub timer_monotonic: Vec<(&'static str, u64)>,
    /// A `.timer` unit's calendar timer values, in the order the file gives
    /// them, each already rendered by `calendar_spec_to_string()`. Printed
    /// newest first, like the monotonic ones.
    pub timer_calendar: Vec<Vec<u8>>,
    /// `LogExtraFields=` of a service's `ExecContext`, each a validated
    /// `FIELD=value` string in the order the files give them
    /// (`GREEDY_REALLOC` appends). `systemctl show` joins them with a space.
    pub log_extra_fields: Vec<Vec<u8>>,
    /// `OpenFile=` of a service, in the order the files give them
    /// (`LIST_APPEND`). `systemctl show` renders each with
    /// `open_file_to_string()`.
    pub open_files: Vec<OpenFileEntry>,
    /// `SmackProcessLabel=` of a service's `ExecContext`: the `-` ignore
    /// flag and the label. `None` until set; an empty assignment clears it.
    /// `systemctl show` prints the label (with a leading `-` when ignored)
    /// only when it is not empty.
    pub smack_process_label: Option<(bool, Vec<u8>)>,
    /// `BindPaths=` and `BindReadOnlyPaths=` of a service's `ExecContext`,
    /// one shared list in the order the files give them (`bind_mount_add()`
    /// appends). An empty assignment of either key clears it.
    pub bind_mounts: Vec<BindMount>,
    /// `TemporaryFileSystem=` of a service's `ExecContext`, as
    /// (path, options) in the order the files give them
    /// (`temporary_filesystem_add()` appends; options empty when none is
    /// given). An empty assignment clears it.
    pub temporary_filesystems: Vec<(Vec<u8>, Vec<u8>)>,
    /// `RootHash=` given as inline hex (`config_parse_exec_root_hash()`):
    /// the decoded bytes (at least 16, `sizeof(sd_id128_t)`). `systemctl
    /// show` renders `RootHash=` as the hex of these bytes, and omits the
    /// line when there are none. An absolute-path `RootHash=` goes to
    /// `RootHashPath` in `values` instead and clears this.
    pub root_hash: Vec<u8>,
    /// `RootHashSignature=` given as `base64:…`
    /// (`config_parse_exec_root_hash_sig()`): the decoded bytes. `systemctl
    /// show` renders `RootHashSignature=` Base64-encoded, and omits the line
    /// when there are none. An absolute-path value goes to
    /// `RootHashSignaturePath` in `values` instead and clears this.
    pub root_hash_sig: Vec<u8>,
    /// `RootImageOptions=` of a service's `ExecContext`
    /// (`config_parse_root_image_options()`): the per-partition mount
    /// options, as (designator index, options), in designator order. Each
    /// non-empty assignment replaces the whole set; an empty assignment
    /// clears it. `systemctl show` prints one `RootImageOptions=part:opts`
    /// line per designator, in designator order.
    pub root_image_options: Vec<(usize, Vec<u8>)>,
    /// `MountImages=` of a service's `ExecContext`, in the order the files
    /// give them (`mount_image_add()` appends). An empty assignment clears
    /// the list.
    pub mount_images: Vec<ImageMount>,
    /// `ExtensionImages=` of a service's `ExecContext`, in the order the
    /// files give them. An empty assignment clears the list.
    pub extension_images: Vec<ImageMount>,
    /// `DeviceAllow=` of a cgroup context, as (path or pattern, the `rwm`
    /// permission bits), in the order the files give them. The permissions
    /// are `CGROUP_DEVICE_MKNOD` (1), `_READ` (2) and `_WRITE` (4); an entry
    /// with no permission bits is stored with all of them set
    /// (`cgroup_context_add_device_allow()`). `systemctl show` renders each
    /// as `DeviceAllow=path rwm` and prints them newest first
    /// (`LIST_PREPEND`). An empty assignment clears the whole list.
    pub device_allow: Vec<(Vec<u8>, u8)>,
    /// `IODeviceWeight=` of a cgroup context, as (path, weight 1..=10000) in
    /// the order the files give them (`LIST_APPEND`). `systemctl show`
    /// renders each as `IODeviceWeight=path weight`. An empty assignment
    /// clears the whole list.
    pub io_device_weights: Vec<(Vec<u8>, u64)>,
    /// `IODeviceLatencyTargetSec=` of a cgroup context, as (path, µs) in the
    /// order the files give them (`LIST_APPEND`). `systemctl show` renders
    /// each as `IODeviceLatencyTargetUSec=path <timespan>`. An empty
    /// assignment clears the whole list.
    pub io_device_latencies: Vec<(Vec<u8>, u64)>,
    /// `IOReadBandwidthMax=`, `IOWriteBandwidthMax=`, `IOReadIOPSMax=` and
    /// `IOWriteIOPSMax=` of a cgroup context: one entry per device path, in
    /// the order each path first appears across all four keys
    /// (`LIST_APPEND` keyed by `path_equal`), holding the four limit values
    /// (`CGROUP_IO_RBPS_MAX`, `_WBPS_MAX`, `_RIOPS_MAX`, `_WIOPS_MAX` in that
    /// order), each defaulting to `u64::MAX` (`cgroup_io_limit_defaults`).
    /// `systemctl show` renders one `KEY=path value` line per entry whose
    /// value for that key differs from the default. An empty assignment of a
    /// key resets that one limit in every existing entry (it removes no
    /// entry).
    pub io_device_limits: Vec<(Vec<u8>, [u64; 4])>,
    /// `BPFProgram=` of a cgroup context, as (attach-type name, path) in the
    /// order `systemctl show` prints them, which is newest first
    /// (`cgroup_context_add_bpf_foreign_program()` prepends with
    /// `LIST_PREPEND`). The attach-type name is the canonical
    /// `bpf_cgroup_attach_type_to_string()` string (e.g. `egress`); the path
    /// is specifier-expanded and simplified, and absolute. `systemctl show`
    /// renders one `BPFProgram=attach:path` line per entry
    /// (`property_get_bpf_foreign_program()`, `a(ss)`). An empty assignment
    /// clears the whole list.
    pub bpf_foreign_programs: Vec<(Vec<u8>, Vec<u8>)>,
    /// `SetCredential=` and `SetCredentialEncrypted=` of a service's
    /// `ExecContext`, the stored (valid) credentials deduplicated by id with
    /// the last assignment of an id winning (`exec_context_put_set_credential`
    /// over a hashmap). `systemctl show` does not print them, but their
    /// presence defaults an unset `Type=` to `exec`
    /// (`exec_context_has_credentials()`). An empty assignment of either key
    /// clears the list.
    pub set_credentials: Vec<SetCredential>,
    /// The accumulated standard input of a service, from `StandardInputText=`
    /// (C-unescaped, specifier-expanded, with a trailing newline) and
    /// `StandardInputData=` (Base64-decoded), appended in the order the files
    /// give them (`c->stdin_data`). `systemctl show` renders it Base64-encoded
    /// as `StandardInputData=`, and omits the line when it is empty. A
    /// non-empty value with `StandardInput=` left at its `null` default makes
    /// `service_fix_stdio()` set `StandardInput=data`. An empty assignment of
    /// either key resets it.
    pub stdin_data: Vec<u8>,
    pub conditions: Vec<Condition>,
    pub asserts: Vec<Condition>,
    /// `ExecStart=` and its relatives, under their key.
    pub commands: BTreeMap<&'static str, Vec<ExecCommand>>,
    /// `EnvironmentFile=`: the path, and whether it may be missing (`-`).
    pub environment_files: Vec<(Vec<u8>, bool)>,
    pub install: Install,
    pub diagnostics: Vec<Diagnostic>,
    /// What upstream warns about in the unit's `.wants`, `.requires` and
    /// `.upholds` directories: nothing where the unit file's
    /// `LogLevelMax=` keeps warnings out of the log.
    pub dependency_warnings: Vec<DependencyWarning>,
}

/// A warning about an entry of a `.wants`, `.requires` or `.upholds`
/// directory. All but `DifferentName` mean the entry adds no dependency.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DependencyWarning {
    /// `Wants`, `Requires` or `Upholds`.
    pub kind: &'static str,
    pub path: PathBuf,
    pub problem: DependencyProblem,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum DependencyProblem {
    /// "dropin ... unreadable, ignoring"
    Unreadable,
    /// "is not a symlink, ignoring"
    NotSymlink,
    /// "is not a valid unit name, ignoring"
    InvalidName,
    /// "readlink(...) failed, ignoring"
    Readlink,
    /// "Failed to extract file name for dropin target ..., ignoring", with
    /// the target.
    TargetName(Vec<u8>),
    /// "target ... has different name", with the target: the dependency is
    /// added all the same.
    DifferentName(Vec<u8>),
    /// "Cannot add ... dependency on ..., ignoring", with the name.
    CannotAdd(Vec<u8>),
}

impl DependencyWarning {
    /// The warning as `process_deps()` words it, after the unit's name and
    /// without the error text that follows "ignoring" in some of them.
    pub fn message(&self) -> String {
        let kind = self.kind;
        let path = self.path.display();
        let text = |b: &[u8]| String::from_utf8_lossy(b).into_owned();
        match &self.problem {
            DependencyProblem::Unreadable => format!("{kind} dropin {path} unreadable, ignoring"),
            DependencyProblem::NotSymlink => format!("{kind} dependency dropin {path} is not a symlink, ignoring."),
            DependencyProblem::InvalidName => format!("{kind} dependency dropin {path} is not a valid unit name, ignoring."),
            DependencyProblem::Readlink => format!("readlink(\"{path}\") failed, ignoring"),
            DependencyProblem::TargetName(t) => format!("Failed to extract file name for dropin target {}, ignoring", text(t)),
            DependencyProblem::DifferentName(t) => {
                format!("{kind} dependency dropin {path} target {} has different name", text(t))
            }
            DependencyProblem::CannotAdd(n) => format!("Cannot add {kind} dependency on {}, ignoring", text(n)),
        }
    }
}

/// Why nothing could be loaded.
#[derive(Debug)]
pub enum LoadError {
    /// `manager_load_unit()` refuses the name: `-EINVAL`.
    InvalidName,
    /// The facts for specifier expansion could not be gathered.
    Facts(FactsError),
    /// `parse_conditions()`: this line is not a condition or an assert.
    NotACondition(String),
}

impl std::fmt::Display for LoadError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            LoadError::InvalidName => f.write_str("not a unit name a manager can load"),
            LoadError::Facts(e) => write!(f, "{e}"),
            LoadError::NotACondition(line) => write!(f, "Cannot parse \"{line}\"."),
        }
    }
}

impl std::error::Error for LoadError {}

fn find_item(section: &str, key: &str) -> Option<&'static Item> {
    ITEMS.binary_search_by(|i| (i.section, i.key).cmp(&(section, key))).ok().and_then(|i| ITEMS.get(i))
}

/// The `config_parse_*()` functions that are ported. `NULL` is `[Install]`.
const PORTED: &[&str] = &[
    "config_parse_address_families",
    "config_parse_bpf_foreign_program",
    "config_parse_ip_filter_bpf_progs",
    "config_parse_io_uring_filter",
    "config_parse_unit_cpu_set",
    "config_parse_exec_cpu_affinity",
    "config_parse_numa_mask",
    "config_parse_concurrency_max",
    "NULL",
    "config_parse_bind_network_interface",
    "config_parse_bind_paths",
    "config_parse_bool",
    "config_parse_bus_name",
    "config_parse_capability_set",
    "config_parse_cg_cpu_weight",
    "config_parse_cg_weight",
    "config_parse_cgroup_socket_bind",
    "config_parse_collect_mode",
    "config_parse_colon_separated_paths",
    "config_parse_cpu_quota",
    "config_parse_cpuset_partition",
    "config_parse_delegate",
    "config_parse_delegate_subgroup",
    "config_parse_device_allow",
    "config_parse_device_policy",
    "config_parse_disable_controllers",
    "config_parse_documentation",
    "config_parse_emergency_action",
    "config_parse_environ",
    "config_parse_exec",
    "config_parse_exec_coredump_filter",
    "config_parse_exec_smack_process_label",
    "config_parse_exec_cpu_sched_policy",
    "config_parse_exec_cpu_sched_prio",
    "config_parse_exec_directories",
    "config_parse_exec_input",
    "config_parse_exec_input_data",
    "config_parse_exec_input_text",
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
    "config_parse_exec_root_hash",
    "config_parse_exec_root_hash_sig",
    "config_parse_extension_images",
    "config_parse_image_policy",
    "config_parse_import_credential",
    "config_parse_in_addr_prefixes",
    "config_parse_io_device_latency",
    "config_parse_io_device_weight",
    "config_parse_io_limit",
    "config_parse_job_mode",
    "config_parse_job_mode_isolate",
    "config_parse_job_running_timeout_sec",
    "config_parse_job_timeout_sec",
    "config_parse_kill_mode",
    "config_parse_load_credential",
    "config_parse_log_extra_fields",
    "config_parse_log_facility",
    "config_parse_log_level",
    "config_parse_log_namespace",
    "config_parse_luo_sessions",
    "config_parse_managed_oom_mem_pressure_duration_sec",
    "config_parse_managed_oom_mem_pressure_limit",
    "config_parse_managed_oom_mode",
    "config_parse_managed_oom_preference",
    "config_parse_managed_oom_rules",
    "config_parse_memory_limit",
    "config_parse_mode",
    "config_parse_namespace_flags",
    "config_parse_namespace_path_strv",
    "config_parse_notify_access",
    "config_parse_nsec",
    "config_parse_numa_policy",
    "config_parse_obsolete_unit_deps",
    "config_parse_oom_policy",
    "config_parse_open_file",
    "config_parse_pass_environ",
    "config_parse_path_spec",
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
    "config_parse_mount_images",
    "config_parse_reboot_parameter",
    "config_parse_restrict_network_interfaces",
    "config_parse_rlimit",
    "config_parse_root_image_options",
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
    "config_parse_set_credential",
    "config_parse_set_status",
    "config_parse_signal",
    "config_parse_tags",
    "config_parse_tasks_max",
    "config_parse_temporary_filesystems",
    "config_parse_timer",
    "config_parse_trigger_unit",
    "config_parse_tristate",
    "config_parse_tty_size",
    "config_parse_unit_condition_path",
    "config_parse_unit_condition_string",
    "config_parse_unit_deps",
    "config_parse_unit_description",
    "config_parse_unit_env_file",
    "config_parse_unit_mounts_for",
    "config_parse_unit_path_printf",
    "config_parse_unit_slice",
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
    let ported = matches!(section, "Unit" | "Install" | "Service" | "Slice" | "Path" | "Timer") && PORTED.contains(&item.parser);
    // The `[Socket]` section covers the socket's own options (the `Socket`
    // struct), not the `ExecContext`, `CGroupContext` or `KillContext` it
    // shares with services, which are tracked by other tasks. The
    // socket-only `config_parse_*()` functions in [`SOCKET_PORTED`] are used
    // by no other covered section, so a key is theirs by parser. The options
    // that reuse a shared parser (`config_parse_bool`, `_unsigned`, `_mode`,
    // `_sec`, `_sec_fix_0`, `_user_group_compat`, `_unit_string_printf`) are
    // named one by one in [`SOCKET_OPTION_KEYS`] so the shared keys of the
    // other contexts stay out. `ExecStartPre=` and its three relatives
    // (`config_parse_exec`) are not covered yet.
    let socket = section == "Socket" && (SOCKET_PORTED.contains(&item.parser) || SOCKET_OPTION_KEYS.contains(&key));
    // The `[Swap]` section covers the swap's own options (`What=`,
    // `Priority=`, `Options=`, `TimeoutSec=`), not the `ExecContext`,
    // `CGroupContext` or `KillContext` it shares with services. The
    // swap-only parsers (`config_parse_mount_node`, `config_parse_swap_priority`)
    // are used by no other covered section, so a key is theirs by parser;
    // `Options=` and `TimeoutSec=` reuse shared parsers
    // (`config_parse_unit_string_printf`, `config_parse_sec_fix_0`) and so are
    // named one by one in [`SWAP_OPTION_KEYS`]. (`config_parse_mount_node`
    // is also `Mount.What=`, covered via [`MOUNT_PORTED`].)
    let swap = section == "Swap" && (SWAP_PORTED.contains(&item.parser) || SWAP_OPTION_KEYS.contains(&key));
    // The `[Mount]` section covers the mount's own options, not the
    // `ExecContext`, `CGroupContext` or `KillContext` it shares with services.
    // `What=` uses the mount/swap-only `config_parse_mount_node`
    // ([`MOUNT_PORTED`]); the other keys reuse shared parsers
    // (`config_parse_unit_path_printf`, `config_parse_unit_string_printf`,
    // `config_parse_bool`, `config_parse_mode`, `config_parse_sec_fix_0`) and
    // so are named one by one in [`MOUNT_OPTION_KEYS`].
    let mount = section == "Mount" && (MOUNT_PORTED.contains(&item.parser) || MOUNT_OPTION_KEYS.contains(&key));
    // The `[Automount]` section's four keys all use shared parsers, so they
    // are named one by one in [`AUTOMOUNT_OPTION_KEYS`].
    let automount = section == "Automount" && AUTOMOUNT_OPTION_KEYS.contains(&key);
    Some(ported || socket || swap || mount || automount)
}

/// The `config_parse_*()` functions of the `[Mount]` section that are ported
/// and used by no other covered section except `[Swap]`, so a `[Mount]` key is
/// covered whenever it uses one of them. (`config_parse_mount_node` is also
/// `Swap.What=`.)
const MOUNT_PORTED: &[&str] = &["config_parse_mount_node"];

/// The `[Mount]` option keys whose parser is shared with other sections. The
/// parsers are `config_parse_unit_path_printf` (`Where=`),
/// `config_parse_unit_string_printf` (`Type=`, `Options=`),
/// `config_parse_bool` (`SloppyOptions=`, `LazyUnmount=`, `ReadWriteOnly=`,
/// `ForceUnmount=`), `config_parse_mode` (`DirectoryMode=`) and
/// `config_parse_sec_fix_0` (`TimeoutSec=`).
const MOUNT_OPTION_KEYS: &[&str] =
    &["Where", "Type", "Options", "SloppyOptions", "LazyUnmount", "ReadWriteOnly", "ForceUnmount", "DirectoryMode", "TimeoutSec"];

/// The `[Automount]` option keys. The parsers are
/// `config_parse_unit_path_printf` (`Where=`),
/// `config_parse_unit_string_printf` (`ExtraOptions=`), `config_parse_mode`
/// (`DirectoryMode=`) and `config_parse_sec_fix_0` (`TimeoutIdleSec=`), all
/// shared with other sections.
const AUTOMOUNT_OPTION_KEYS: &[&str] = &["Where", "ExtraOptions", "DirectoryMode", "TimeoutIdleSec"];

/// The `config_parse_*()` functions of the `[Swap]` section that are ported
/// and are used by no other covered section, so a `[Swap]` key is covered
/// whenever it uses one of them.
const SWAP_PORTED: &[&str] = &["config_parse_mount_node", "config_parse_swap_priority"];

/// The `[Swap]` option keys whose parser is shared with other sections
/// (`config_parse_unit_string_printf` for `Options=`, `config_parse_sec_fix_0`
/// for `TimeoutSec=`). Only these keys of those parsers are read for a swap.
const SWAP_OPTION_KEYS: &[&str] = &["Options", "TimeoutSec"];

/// `fstab_node_to_udev_node()`: a `LABEL=`/`UUID=`/`PARTUUID=`/`PARTLABEL=`
/// specification becomes the matching `/dev/disk/by-…` node, any other value
/// is returned unchanged.
// port: src/shared/fstab-util.c fstab_node_to_udev_node tested=settings_differential
fn fstab_node_to_udev_node(p: &[u8]) -> Vec<u8> {
    for (prefix, by) in [
        (b"LABEL=".as_slice(), b"label".as_slice()),
        (b"UUID=".as_slice(), b"uuid".as_slice()),
        (b"PARTUUID=".as_slice(), b"partuuid".as_slice()),
        (b"PARTLABEL=".as_slice(), b"partlabel".as_slice()),
    ] {
        if let Some(rest) = p.strip_prefix(prefix) {
            return tag_to_udev_node(rest, by);
        }
    }
    p.to_vec()
}

/// `tag_to_udev_node()`: strip one layer of matching quotes, encode the rest
/// with `encode_devnode_name()`, and join it under `/dev/disk/by-<by>/`.
// port: src/shared/fstab-util.c tag_to_udev_node tested=settings_differential
fn tag_to_udev_node(tagvalue: &[u8], by: &[u8]) -> Vec<u8> {
    let unquoted = unquote(tagvalue);
    let mut out = b"/dev/disk/by-".to_vec();
    out.extend_from_slice(by);
    out.push(b'/');
    out.extend_from_slice(&encode_devnode_name(&unquoted));
    out
}

/// `unquote()` from `fstab-util.c` with `QUOTES` (`"` and `'`): drop a single
/// leading and trailing quote when they match, otherwise leave the value as
/// it is. Does not care about escaping.
fn unquote(s: &[u8]) -> Vec<u8> {
    if let (Some(&first), Some(&last)) = (s.first(), s.last()) {
        if s.len() >= 2 && matches!(first, b'"' | b'\'') && last == first {
            return s.get(1..s.len() - 1).unwrap_or_default().to_vec();
        }
    }
    s.to_vec()
}

/// `allow_listed_char_for_devnode()` with no additional characters.
fn allow_listed_char_for_devnode(c: u8) -> bool {
    c.is_ascii_alphanumeric() || b"#+-.:=@_".contains(&c)
}

/// `encode_devnode_name()`: copy valid multi-byte UTF-8 runs as they are,
/// and replace a backslash or any byte that is not allow-listed with a
/// `\xHH` escape. (The udev buffer-truncation path does not apply: the
/// callers size the buffer so it never truncates.)
// port: src/basic/device-nodes.c encode_devnode_name tested=settings_differential
fn encode_devnode_name(s: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    let mut i = 0;
    while let Some(&c) = s.get(i) {
        match utf8_char_len(s.get(i..).unwrap_or_default()) {
            Some(n) if n > 1 => {
                out.extend_from_slice(s.get(i..i + n).unwrap_or_default());
                i += n;
            }
            _ => {
                if c == b'\\' || !allow_listed_char_for_devnode(c) {
                    out.extend_from_slice(format!("\\x{c:02x}").as_bytes());
                } else {
                    out.push(c);
                }
                i += 1;
            }
        }
    }
    out
}

/// The `config_parse_*()` functions of the `[Socket]` section that are
/// ported and are used by no other covered section, so a `[Socket]` key is
/// covered whenever it uses one of them. Kept apart from [`PORTED`] to keep
/// the section's shared `ExecContext`/`CGroupContext`/`KillContext` keys out.
const SOCKET_PORTED: &[&str] = &[
    "config_parse_socket_listen",
    "config_parse_unit_path_strv_printf",
    "config_parse_fdname",
    "config_parse_socket_service",
    "config_parse_socket_protocol",
    "config_parse_socket_bind",
    "config_parse_socket_bindtodevice",
    "config_parse_ip_tos",
    "config_parse_socket_timestamping",
    "config_parse_socket_defer_trigger",
    "config_parse_xattr",
    "config_parse_int",
    "config_parse_long",
    "config_parse_iec_size",
    "config_parse_iec_size_long",
    "config_parse_string",
];

/// The `[Socket]` option keys whose parser is shared with other sections
/// (`config_parse_bool` and the like). Only these keys of those parsers are
/// read for a socket; the `ExecContext`/`CGroupContext`/`KillContext` keys
/// that use the same parsers are not. `Accept=` is here because
/// `FileDescriptorName=` defaults to `connection` under it (`socket_fdname()`)
/// and because `systemctl show` prints `Accept=`.
const SOCKET_OPTION_KEYS: &[&str] = &[
    // config_parse_bool
    "Accept",
    "FlushPending",
    "Writable",
    "KeepAlive",
    "NoDelay",
    "FreeBind",
    "Transparent",
    "Broadcast",
    "PassCredentials",
    "PassPIDFD",
    "PassSecurity",
    "PassPacketInfo",
    "AcceptFileDescriptors",
    "ReusePort",
    "RemoveOnStop",
    "PassFileDescriptorsToExec",
    // config_parse_unsigned
    "Backlog",
    "MaxConnections",
    "MaxConnectionsPerSource",
    "KeepAliveProbes",
    "TriggerLimitBurst",
    "PollLimitBurst",
    // config_parse_mode
    "SocketMode",
    "DirectoryMode",
    // config_parse_sec / config_parse_sec_fix_0
    "TimeoutSec",
    "KeepAliveTimeSec",
    "KeepAliveIntervalSec",
    "DeferAcceptSec",
    "TriggerLimitIntervalSec",
    "PollLimitIntervalSec",
    "DeferTriggerMaxSec",
    // config_parse_user_group_compat
    "SocketUser",
    "SocketGroup",
    // config_parse_unit_string_printf
    "SmackLabel",
    "SmackLabelIPIn",
    "SmackLabelIPOut",
];

// ---------------------------------------------------------------------------
// The names of things.
// ---------------------------------------------------------------------------

/// The cgroup device, I/O device and network properties `systemctl show`
/// prints for both a service and a slice ([`Unit::show`]). `NFTSet` is not
/// here: `systemctl show` renders its `a(iiss)` property as "[unprintable]"
/// and omits it without `--all`, so its value is not observable.
const DEVICE_IO_PROPERTIES: &[&str] = &[
    "DeviceAllow",
    "IODeviceWeight",
    "IOReadBandwidthMax",
    "IOWriteBandwidthMax",
    "IOReadIOPSMax",
    "IOWriteIOPSMax",
    "IODeviceLatencyTargetUSec",
    "IPAddressAllow",
    "IPAddressDeny",
    "IPIngressFilterPath",
    "IPEgressFilterPath",
    "BPFProgram",
    "SocketBindAllow",
    "SocketBindDeny",
    "RestrictNetworkInterfaces",
    "BindNetworkInterface",
];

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

/// `safe_atoli()` on a 64-bit host: a `long` (`i64`) over its whole range.
fn atol(s: &[u8]) -> Result<i64, i32> {
    parse::safe_atoi(s, i64::MIN, i64::MAX)
}

/// `ifname_valid_char()`: a non-control, non-space ASCII character that is
/// not one of `:`, `/` or `%`.
// port: src/basic/socket-util.c ifname_valid_char tested=settings_differential
fn ifname_valid_char(a: u8) -> bool {
    a > 32 && a < 127 && !matches!(a, b':' | b'/' | b'%')
}

/// `ifname_valid_full()`: a valid network interface name. A positive decimal
/// (an ifindex) is refused because the `IFNAME_VALID_NUMERIC` flag is never
/// set here, as are `.`/`..`, `all`/`default`, names with a bad character and
/// fully numeric names. `alternative` is `IFNAME_VALID_ALTERNATIVE`: with it
/// the length limit is `ALTIFNAMSIZ` (128), without it `IFNAMSIZ` (16).
// port: src/basic/socket-util.c ifname_valid_full tested=settings_differential
fn ifname_valid_full(p: &[u8], alternative: bool) -> bool {
    if p.is_empty() {
        return false;
    }
    // parse_ifindex() succeeds for a positive decimal; with no flags such a
    // name is refused.
    if atoi(p).is_ok_and(|i| i > 0) {
        return false;
    }
    if p.len() >= if alternative { 128 } else { 16 } {
        return false;
    }
    if p == b"." || p == b".." || p == b"all" || p == b"default" {
        return false;
    }
    let mut numeric = true;
    for &c in p {
        if !ifname_valid_char(c) {
            return false;
        }
        numeric = numeric && c.is_ascii_digit();
    }
    !numeric
}

/// `ifname_valid()`: `ifname_valid_full()` with no flags.
fn ifname_valid(p: &[u8]) -> bool {
    ifname_valid_full(p, false)
}

/// `bpf_cgroup_attach_type_table`: the attach-type names `BPFProgram=`
/// accepts. The lookup is an exact, case-sensitive string-table match, and
/// `bpf_cgroup_attach_type_to_string()` renders the same name back, so a
/// valid word is stored and shown verbatim.
// port: src/shared/bpf-program.c bpf_cgroup_attach_type_from_string tested=settings_differential
// port: src/shared/bpf-program.c bpf_cgroup_attach_type_to_string tested=settings_differential
const BPF_CGROUP_ATTACH_TYPES: &[&[u8]] = &[
    b"ingress", b"egress", b"sock_create", b"sock_ops", b"device", b"bind4", b"bind6", b"connect4", b"connect6",
    b"post_bind4", b"post_bind6", b"sendmsg4", b"sendmsg6", b"sysctl", b"recvmsg4", b"recvmsg6", b"getsockopt",
    b"setsockopt",
];

fn bpf_cgroup_attach_type_valid(name: &[u8]) -> bool {
    BPF_CGROUP_ATTACH_TYPES.contains(&name)
}

/// `io_uring_op_table`: the io_uring operation names `IOUringFilter=`
/// accepts. The lookup is an exact, case-sensitive string-table match
/// (`DEFINE_STRING_TABLE_LOOKUP`), and `io_uring_op_to_string()` renders the
/// same name back, so a valid word is stored and shown verbatim.
// port: src/shared/io-uring-filter.c io_uring_op_from_string tested=settings_differential
// port: src/shared/io-uring-filter.c io_uring_op_to_string tested=settings_differential
const IO_URING_OPS: &[&[u8]] = &[
    b"nop", b"readv", b"writev", b"fsync", b"read_fixed", b"write_fixed", b"poll_add", b"poll_remove",
    b"sync_file_range", b"sendmsg", b"recvmsg", b"timeout", b"timeout_remove", b"accept", b"async_cancel",
    b"link_timeout", b"connect", b"fallocate", b"openat", b"close", b"files_update", b"statx", b"read", b"write",
    b"fadvise", b"madvise", b"send", b"recv", b"openat2", b"epoll_ctl", b"splice", b"provide_buffers",
    b"remove_buffers", b"tee", b"shutdown", b"renameat", b"unlinkat", b"mkdirat", b"symlinkat", b"linkat",
    b"msg_ring", b"fsetxattr", b"setxattr", b"fgetxattr", b"getxattr", b"socket", b"uring_cmd", b"send_zc",
    b"sendmsg_zc", b"read_multishot", b"waitid", b"futex_wait", b"futex_wake", b"futex_waitv", b"fixed_fd_install",
    b"ftruncate", b"bind", b"listen", b"recv_zc", b"epoll_wait", b"readv_fixed", b"writev_fixed", b"pipe", b"nop128",
    b"uring_cmd128",
];

fn io_uring_op_valid(name: &[u8]) -> bool {
    IO_URING_OPS.contains(&name)
}

// ---------------------------------------------------------------------------
// The cgroup network settings: IPAddressAllow=/IPAddressDeny=,
// SocketBindAllow=/SocketBindDeny=, RestrictNetworkInterfaces= and
// BindNetworkInterface=. Ports of `src/shared/in-addr-prefix-util.c`,
// `src/shared/parse-helpers.c` and the `src/basic/in-addr-util.c` helpers
// they reach, for `systemctl show`. NFTSet= is not here: `systemctl show`
// renders its `a(iiss)` property as "[unprintable]" and omits it without
// `--all` (v263 has no formatter for the type), so its value is not
// observable in the differential test.

/// `AF_INET` on Linux.
const AF_INET: i32 = 2;
/// `AF_INET6` on Linux.
const AF_INET6: i32 = 10;
/// `AF_UNSPEC`.
const AF_UNSPEC: i32 = 0;
/// `IPPROTO_TCP`.
const IPPROTO_TCP: i32 = 6;
/// `IPPROTO_UDP`.
const IPPROTO_UDP: i32 = 17;

/// A parsed, masked IP address prefix (`struct in_addr_prefix`).
enum InAddrPrefix {
    V4([u8; 4], u8),
    V6([u8; 16], u8),
}

/// `in4_addr_mask()`: zero the host bits of an IPv4 address. `prefixlen <= 32`.
fn in4_addr_mask(addr: [u8; 4], prefixlen: u8) -> [u8; 4] {
    let mask: u32 = if prefixlen == 0 { 0 } else { 0xffff_ffffu32 << (32 - u32::from(prefixlen)) };
    (u32::from_be_bytes(addr) & mask).to_be_bytes()
}

/// `in6_addr_mask()`: zero the host bits of an IPv6 address. `prefixlen <= 128`.
fn in6_addr_mask(mut addr: [u8; 16], prefixlen: u8) -> [u8; 16] {
    let mut rem = prefixlen;
    for b in addr.iter_mut() {
        let mask: u8 = if rem >= 8 {
            rem -= 8;
            0xff
        } else if rem > 0 {
            let m = 0xffu8 << (8 - rem);
            rem = 0;
            m
        } else {
            0
        };
        *b &= mask;
    }
    addr
}

/// `in_addr_parse_prefixlen()`: `safe_atou8()` then a range check against the
/// family's bit width. `None` on a parse failure or an out-of-range value.
fn parse_prefixlen(s: &[u8], bits: u8) -> Option<u8> {
    let flags = AtoFlags { refuse_plus_minus: false, refuse_leading_zero: false, refuse_leading_whitespace: false };
    match parse::safe_atou(s, 0, &flags, 255) {
        Ok(u) if u <= u64::from(bits) => Some(u as u8),
        _ => None,
    }
}

/// `in_addr_prefix_from_string_auto()` (with `PREFIXLEN_FULL`): `addr` or
/// `addr/prefixlen`, the family detected by trying IPv4 then IPv6. The
/// address is masked to the prefix length. `None` on any parse failure.
fn parse_in_addr_prefix_auto(word: &[u8]) -> Option<InAddrPrefix> {
    let (addr_part, len_part) = match word.iter().position(|&c| c == b'/') {
        Some(i) => (word.get(..i)?, Some(word.get(i + 1..)?)),
        None => (word, None),
    };
    if let Some(a) = socket_address::inet_pton4(addr_part) {
        let plen = match len_part {
            Some(l) => parse_prefixlen(l, 32)?,
            None => 32,
        };
        Some(InAddrPrefix::V4(in4_addr_mask(a, plen), plen))
    } else if let Some(a) = socket_address::inet_pton6(addr_part) {
        let plen = match len_part {
            Some(l) => parse_prefixlen(l, 128)?,
            None => 128,
        };
        Some(InAddrPrefix::V6(in6_addr_mask(a, plen), plen))
    } else {
        None
    }
}

/// `IN_ADDR_PREFIX_TO_STRING()`: `addr/prefixlen`, the address rendered by
/// `in_addr_to_string()` (`inet_ntop`).
fn render_in_addr_prefix(p: &InAddrPrefix) -> Vec<u8> {
    let mut out = match p {
        InAddrPrefix::V4([a, b, c, d], _) => format!("{a}.{b}.{c}.{d}").into_bytes(),
        InAddrPrefix::V6(a, _) => socket_address::inet_ntop6(a),
    };
    out.push(b'/');
    let plen = match p {
        InAddrPrefix::V4(_, l) | InAddrPrefix::V6(_, l) => *l,
    };
    out.extend_from_slice(plen.to_string().as_bytes());
    out
}

/// `is_localhost()`: the local host and domain names of RFC 6761 plus the
/// `localdomain` redhatism, case-insensitively.
fn is_localhost(s: &[u8]) -> bool {
    let ends = |suf: &[u8]| s.len() >= suf.len() && s.get(s.len() - suf.len()..).is_some_and(|t| t.eq_ignore_ascii_case(suf));
    s.eq_ignore_ascii_case(b"localhost")
        || s.eq_ignore_ascii_case(b"localhost.")
        || s.eq_ignore_ascii_case(b"localhost.localdomain")
        || s.eq_ignore_ascii_case(b"localhost.localdomain.")
        || ends(b".localhost")
        || ends(b".localhost.")
        || ends(b".localhost.localdomain")
        || ends(b".localhost.localdomain.")
}

/// `af_from_ipv4_ipv6()`: `ipv4` and `ipv6` (lower case), else `AF_UNSPEC`.
fn af_from_ipv4_ipv6(s: &[u8]) -> Option<i32> {
    match s {
        b"ipv4" => Some(AF_INET),
        b"ipv6" => Some(AF_INET6),
        _ => None,
    }
}

/// `ip_protocol_from_tcp_udp()`: `tcp` and `udp` (lower case), else an error.
fn ip_protocol_tcp_udp(s: &[u8]) -> Option<i32> {
    match s {
        b"tcp" => Some(IPPROTO_TCP),
        b"udp" => Some(IPPROTO_UDP),
        _ => None,
    }
}

/// `parse_ip_port_range()` with `allow_zero`: a single port or a `low-high`
/// range, each `0..=65535`, with `high >= low`. `None` on a parse failure.
fn parse_ip_port_range(s: &[u8]) -> Option<(u16, u16)> {
    let flags = AtoFlags { refuse_plus_minus: false, refuse_leading_zero: false, refuse_leading_whitespace: false };
    let mut t = Some(s);
    // parse_range(): extract_first_word(separators="-", DONT_COALESCE).
    let low_word = match extract_first_word(&mut t, Some(b"-"), ExtractFlags::DONT_COALESCE_SEPARATORS) {
        Ok(Some(w)) => w,
        _ => return None,
    };
    let l = parse::safe_atou(&low_word, 0, &flags, u64::from(u32::MAX)).ok()?;
    let h = match t {
        // A single number with no dash.
        None => l,
        Some(rest) => {
            // A trailing dash is an error.
            if rest.is_empty() {
                return None;
            }
            parse::safe_atou(rest, 0, &flags, u64::from(u32::MAX)).ok()?
        }
    };
    if l > 65535 || h > 65535 || h < l {
        return None;
    }
    Some((l as u16, h as u16))
}

/// `parse_socket_bind_item()` and the `SocketBindAllow=`/`SocketBindDeny=`
/// branch of `systemctl show` (`a(iiqq)`): a single `[family:][protocol:]port`
/// item rendered as `systemctl show` prints it (`[ipv4:|ipv6:][tcp|udp]SPEC`
/// where SPEC is `any`, the port, or `min-max`). `None` on a parse failure.
fn socket_bind_render(s: &[u8]) -> Option<Vec<u8>> {
    if s.is_empty() {
        return None;
    }
    let (mut af, mut proto, mut nr_ports, mut port_min) = (AF_UNSPEC, 0i32, 0u16, 0u16);
    // The three token parsers, applied in order; once one succeeds the next
    // token moves on to the next parser (parse_socket_bind_item()).
    let mut stage = 0usize;
    let mut last_failed = false;
    let mut p = Some(s);
    loop {
        let token = match extract_first_word(&mut p, Some(b":"), ExtractFlags::DONT_COALESCE_SEPARATORS) {
            Ok(Some(t)) => t,
            // r == 0: no more tokens.
            Ok(None) => {
                last_failed = false;
                break;
            }
            // r < 0.
            Err(_) => return None,
        };
        if token.is_empty() {
            return None;
        }
        loop {
            if stage >= 3 {
                break;
            }
            let ok = match stage {
                0 => af_from_ipv4_ipv6(&token).map(|a| af = a).is_some(),
                1 => ip_protocol_tcp_udp(&token).map(|pr| proto = pr).is_some(),
                _ => {
                    if token.as_slice() == b"any" {
                        nr_ports = 0;
                        port_min = 0;
                        true
                    } else if let Some((lo, hi)) = parse_ip_port_range(&token) {
                        nr_ports = hi - lo + 1;
                        port_min = lo;
                        true
                    } else {
                        false
                    }
                }
            };
            stage += 1;
            last_failed = !ok;
            if ok {
                break;
            }
        }
        if stage >= 3 {
            break;
        }
    }
    // if (r < 0) return r: the last parser attempt failed.
    if last_failed {
        return None;
    }
    // if (p) return -EINVAL: the string was not fully consumed.
    if p.is_some() {
        return None;
    }
    let mut out = Vec::new();
    match af {
        AF_INET => out.extend_from_slice(b"ipv4:"),
        AF_INET6 => out.extend_from_slice(b"ipv6:"),
        _ => {}
    }
    match proto {
        IPPROTO_TCP => out.extend_from_slice(b"tcp"),
        IPPROTO_UDP => out.extend_from_slice(b"udp"),
        _ => {}
    }
    if nr_ports == 0 {
        out.extend_from_slice(b"any");
    } else if nr_ports == 1 {
        out.extend_from_slice(port_min.to_string().as_bytes());
    } else {
        let max = u32::from(port_min) + u32::from(nr_ports) - 1;
        out.extend_from_slice(format!("{port_min}-{max}").as_bytes());
    }
    Some(out)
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

/// `af_names[]`/`af-from-name.inc`, built from `<sys/socket.h>` for the
/// v263 oracle (glibc 2.39): every name `af_from_name()` accepts, paired
/// with the canonical name `af_to_name()` returns for that family's id.
/// `AF_LOCAL` and `AF_FILE` share `AF_UNIX`'s id, and `AF_ROUTE` shares
/// `AF_NETLINK`'s, so they fold onto the canonical name. The lookup is
/// case-insensitive (gperf) and also tries the name with an `AF_` prefix.
const ADDRESS_FAMILIES: &[(&str, &str)] = &[
    ("AF_ALG", "AF_ALG"), ("AF_APPLETALK", "AF_APPLETALK"), ("AF_ASH", "AF_ASH"),
    ("AF_ATMPVC", "AF_ATMPVC"), ("AF_ATMSVC", "AF_ATMSVC"), ("AF_AX25", "AF_AX25"),
    ("AF_BLUETOOTH", "AF_BLUETOOTH"), ("AF_BRIDGE", "AF_BRIDGE"), ("AF_CAIF", "AF_CAIF"),
    ("AF_CAN", "AF_CAN"), ("AF_DECnet", "AF_DECnet"), ("AF_ECONET", "AF_ECONET"),
    ("AF_FILE", "AF_UNIX"), ("AF_IB", "AF_IB"), ("AF_IEEE802154", "AF_IEEE802154"),
    ("AF_INET", "AF_INET"), ("AF_INET6", "AF_INET6"), ("AF_IPX", "AF_IPX"),
    ("AF_IRDA", "AF_IRDA"), ("AF_ISDN", "AF_ISDN"), ("AF_IUCV", "AF_IUCV"),
    ("AF_KCM", "AF_KCM"), ("AF_KEY", "AF_KEY"), ("AF_LLC", "AF_LLC"),
    ("AF_LOCAL", "AF_UNIX"), ("AF_MCTP", "AF_MCTP"), ("AF_MPLS", "AF_MPLS"),
    ("AF_NETBEUI", "AF_NETBEUI"), ("AF_NETLINK", "AF_NETLINK"), ("AF_NETROM", "AF_NETROM"),
    ("AF_NFC", "AF_NFC"), ("AF_PACKET", "AF_PACKET"), ("AF_PHONET", "AF_PHONET"),
    ("AF_PPPOX", "AF_PPPOX"), ("AF_QIPCRTR", "AF_QIPCRTR"), ("AF_RDS", "AF_RDS"),
    ("AF_ROSE", "AF_ROSE"), ("AF_ROUTE", "AF_NETLINK"), ("AF_RXRPC", "AF_RXRPC"),
    ("AF_SECURITY", "AF_SECURITY"), ("AF_SMC", "AF_SMC"), ("AF_SNA", "AF_SNA"),
    ("AF_TIPC", "AF_TIPC"), ("AF_UNIX", "AF_UNIX"), ("AF_VSOCK", "AF_VSOCK"),
    ("AF_WANPIPE", "AF_WANPIPE"), ("AF_X25", "AF_X25"), ("AF_XDP", "AF_XDP"),
];

/// `af_from_name()`: the canonical `AF_*` name for `name`, or `None` for an
/// unknown family. The comparison ignores case, and when the bare name is
/// not found it is retried with an `AF_` prefix (so `inet` and `AF_INET`
/// both resolve to `AF_INET`).
fn af_from_name(name: &[u8]) -> Option<&'static str> {
    let find = |s: &[u8]| ADDRESS_FAMILIES.iter().find(|(n, _)| n.as_bytes().eq_ignore_ascii_case(s)).map(|(_, c)| *c);
    find(name).or_else(|| {
        let mut prefixed = b"AF_".to_vec();
        prefixed.extend_from_slice(name);
        find(&prefixed)
    })
}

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


/// `valid_user_group_name()` with `VALID_USER_ALLOW_NUMERIC|VALID_USER_RELAX`.
fn valid_user_group_name(u: &[u8]) -> bool {
    parse::valid_user_group_name(u, true, true)
}

/// `fdname_is_valid()`
// port: src/basic/fd-util.c fdname_is_valid tested=settings_differential
fn fdname_is_valid(s: &[u8]) -> bool {
    s.len() <= specifier::FDNAME_MAX && s.iter().all(|&c| (32..127).contains(&c) && c != b':')
}

/// `socket_ipv6_is_supported()`: whether `/proc/net/if_inet6` exists. An
/// IPv6 `Listen*=` address is dropped where it does not.
// port: src/basic/socket-util.c socket_ipv6_is_supported tested=settings_differential
fn socket_ipv6_supported() -> bool {
    std::path::Path::new("/proc/net/if_inet6").exists()
}

/// What one escape of [`cunescape`] decoded.
struct OneEscape {
    /// The code point, or the byte when `eight_bit` is set.
    value: u32,
    /// Copy `value` as one byte instead of encoding it as UTF-8.
    eight_bit: bool,
    /// Bytes consumed after the backslash.
    consumed: usize,
}

/// `unoctchar()`: the value of one octal digit.
fn unoctchar(c: u8) -> Option<u32> {
    (b'0'..=b'7').contains(&c).then(|| u32::from(c - b'0'))
}

/// `cunescape_one()`: decode the escape whose characters are `p` (the bytes
/// after the backslash). `accept_nul` carries `UNESCAPE_ACCEPT_NUL`, which
/// allows escapes that decode to a NUL. `None` is a bad escape.
// port: src/basic/escape.c cunescape_one partial
fn cunescape_one(p: &[u8], accept_nul: bool) -> Option<OneEscape> {
    let c0 = *p.first()?;
    let simple = match c0 {
        b'a' => Some(0x07),
        b'b' => Some(0x08),
        b'f' => Some(0x0c),
        b'n' => Some(u32::from(b'\n')),
        b'r' => Some(u32::from(b'\r')),
        b't' => Some(u32::from(b'\t')),
        b'v' => Some(0x0b),
        b'\\' => Some(u32::from(b'\\')),
        b'"' => Some(u32::from(b'"')),
        b'\'' => Some(u32::from(b'\'')),
        // An extension of the XDG syntax files.
        b's' => Some(u32::from(b' ')),
        _ => None,
    };
    if let Some(v) = simple {
        return Some(OneEscape { value: v, eight_bit: false, consumed: 1 });
    }
    match c0 {
        b'x' => {
            // Two hex digits, a byte; not NUL unless accepted.
            let a = unhexchar(*p.get(1)?)?;
            let b = unhexchar(*p.get(2)?)?;
            if a == 0 && b == 0 && !accept_nul {
                return None;
            }
            Some(OneEscape { value: (u32::from(a) << 4) | u32::from(b), eight_bit: true, consumed: 3 })
        }
        b'u' => {
            // Four hex digits, a 16-bit code point; not NUL (unless accepted)
            // and not a surrogate.
            let mut cc: u32 = 0;
            for k in 1..=4 {
                cc = (cc << 4) | u32::from(unhexchar(*p.get(k)?)?);
            }
            if cc == 0 && !accept_nul {
                return None;
            }
            if (0xd800..=0xdfff).contains(&cc) {
                return None;
            }
            Some(OneEscape { value: cc, eight_bit: false, consumed: 5 })
        }
        b'U' => {
            // Eight hex digits, a valid code point; not NUL unless accepted.
            let mut cc: u32 = 0;
            for k in 1..=8 {
                cc = (cc << 4) | u32::from(unhexchar(*p.get(k)?)?);
            }
            if cc == 0 && !accept_nul {
                return None;
            }
            if !unichar_is_valid(cc) {
                return None;
            }
            Some(OneEscape { value: cc, eight_bit: false, consumed: 9 })
        }
        b'0'..=b'7' => {
            // Three octal digits, a byte 0..=255; not NUL unless accepted.
            let a = unoctchar(*p.first()?)?;
            let b = unoctchar(*p.get(1)?)?;
            let c = unoctchar(*p.get(2)?)?;
            if a == 0 && b == 0 && c == 0 && !accept_nul {
                return None;
            }
            let m = (a << 6) | (b << 3) | c;
            if m > 255 {
                return None;
            }
            Some(OneEscape { value: m, eight_bit: true, consumed: 3 })
        }
        _ => None,
    }
}

/// `cunescape_length_with_prefix()` with no prefix and `UNESCAPE_RELAX` off:
/// undo C-style escaping, or `None` on a bad escape (the whole string is
/// then rejected, as both callers here do). `accept_nul` carries
/// `UNESCAPE_ACCEPT_NUL`.
// port: src/basic/escape.c cunescape_length_with_prefix partial
fn cunescape(s: &[u8], accept_nul: bool) -> Option<Vec<u8>> {
    let mut out = Vec::new();
    let mut i = 0usize;
    while let Some(&c) = s.get(i) {
        if c != b'\\' {
            out.push(c);
            i += 1;
            continue;
        }
        // A trailing backslash fails without UNESCAPE_RELAX.
        let one = cunescape_one(s.get(i + 1..)?, accept_nul)?;
        if one.eight_bit {
            out.push((one.value & 0xff) as u8);
        } else {
            push_utf8(&mut out, one.value);
        }
        i += 1 + one.consumed;
    }
    Some(out)
}

/// `unbase64char()`: the 6-bit value of one Base64 character, over both the
/// regular (`+`, `/`) and URL-safe (`-`, `_`) alphabets.
fn unbase64char(c: u8) -> Option<u8> {
    match c {
        b'A'..=b'Z' => Some(c - b'A'),
        b'a'..=b'z' => Some(c - b'a' + 26),
        b'0'..=b'9' => Some(c - b'0' + 52),
        b'+' | b'-' => Some(62),
        b'/' | b'_' => Some(63),
        _ => None,
    }
}

/// What [`unbase64_next`] read.
enum B64 {
    /// A decoded 6-bit value.
    Val(u8),
    /// A `=` padding character.
    Pad,
    /// The end of the input (`-EPIPE`).
    End,
    /// A character that is not Base64 (`-EINVAL`).
    Invalid,
}

/// `unbase64_next()`: the next non-whitespace character decoded, skipping any
/// whitespace before it and after it. `pos` is advanced past both.
fn unbase64_next(s: &[u8], pos: &mut usize) -> B64 {
    let blank = |c: &u8| crate::words::WHITESPACE.contains(c);
    while s.get(*pos).is_some_and(blank) {
        *pos += 1;
    }
    let ret = match s.get(*pos) {
        None => return B64::End,
        Some(b'=') => B64::Pad,
        Some(&c) => match unbase64char(c) {
            Some(v) => B64::Val(v),
            None => return B64::Invalid,
        },
    };
    *pos += 1;
    while s.get(*pos).is_some_and(blank) {
        *pos += 1;
    }
    ret
}

/// `unbase64mem_full()`: decode Base64 (ignoring whitespace), or `None` when
/// it is not valid. The result is non-empty for a non-empty input.
// port: src/basic/hexdecoct.c unbase64mem_full partial
fn unbase64mem(s: &[u8]) -> Option<Vec<u8>> {
    let mut out = Vec::new();
    let mut pos = 0usize;
    loop {
        let a = match unbase64_next(s, &mut pos) {
            B64::End => break,
            // Padding is not allowed at the first character of a 4ch block.
            B64::Pad | B64::Invalid => return None,
            B64::Val(v) => v,
        };
        let b = match unbase64_next(s, &mut pos) {
            // Padding is not allowed at the second character either.
            B64::Val(v) => v,
            _ => return None,
        };
        let c = match unbase64_next(s, &mut pos) {
            B64::Val(v) => Some(v),
            B64::Pad => None,
            B64::End | B64::Invalid => return None,
        };
        let d = match unbase64_next(s, &mut pos) {
            B64::Val(v) => Some(v),
            B64::Pad => None,
            B64::End | B64::Invalid => return None,
        };
        match (c, d) {
            // Padding at the third character: the fourth must be too, the
            // low bits of b must be clear, and nothing but whitespace may
            // follow.
            (None, d) => {
                if d.is_some() || b & 15 != 0 || pos < s.len() {
                    return None;
                }
                out.push((a << 2) | (b >> 4));
                break;
            }
            // Padding at the fourth character only.
            (Some(c), None) => {
                if c & 3 != 0 || pos < s.len() {
                    return None;
                }
                out.push((a << 2) | (b >> 4));
                out.push((b << 4) | (c >> 2));
                break;
            }
            (Some(c), Some(d)) => {
                out.push((a << 2) | (b >> 4));
                out.push((b << 4) | (c >> 2));
                out.push((c << 6) | d);
            }
        }
    }
    Some(out)
}

/// `base64mem()`: encode bytes as Base64 with the regular alphabet and `=`
/// padding, as `systemctl show` renders a byte-array ("ay") property.
// port: src/basic/hexdecoct.c base64mem_full partial
fn base64mem(data: &[u8]) -> Vec<u8> {
    const ALPHABET: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = Vec::new();
    let enc = |out: &mut Vec<u8>, v: usize| out.push(*ALPHABET.get(v & 63).unwrap_or(&b'A'));
    let mut chunks = data.chunks_exact(3);
    for chunk in chunks.by_ref() {
        if let &[a, b, c] = chunk {
            let (x, y, z) = (usize::from(a), usize::from(b), usize::from(c));
            enc(&mut out, x >> 2);
            enc(&mut out, (x << 4) | (y >> 4));
            enc(&mut out, (y << 2) | (z >> 6));
            enc(&mut out, z);
        }
    }
    match chunks.remainder() {
        [x] => {
            let x = usize::from(*x);
            enc(&mut out, x >> 2);
            enc(&mut out, x << 4);
            out.extend_from_slice(b"==");
        }
        [x, y] => {
            let (x, y) = (usize::from(*x), usize::from(*y));
            enc(&mut out, x >> 2);
            enc(&mut out, (x << 4) | (y >> 4));
            enc(&mut out, y << 2);
            out.push(b'=');
        }
        _ => {}
    }
    out
}

/// `unhexmem()`: decode a hex string to bytes, skipping whitespace between
/// and around the nibbles. `None` when a non-hex, non-whitespace character
/// appears, or when the number of hex nibbles is odd.
// port: src/basic/hexdecoct.c unhexmem_full partial
fn unhexmem(s: &[u8]) -> Option<Vec<u8>> {
    const WS: &[u8] = b" \t\n\r";
    let mut out = Vec::new();
    let mut i = 0usize;
    loop {
        // unhex_next(): skip leading whitespace; end of string stops.
        while i < s.len() && WS.contains(s.get(i)?) {
            i += 1;
        }
        if i >= s.len() {
            break;
        }
        let a = unhexchar(*s.get(i)?)?;
        i += 1;
        while i < s.len() && s.get(i).is_some_and(|c| WS.contains(c)) {
            i += 1;
        }
        // A trailing nibble with no partner is an error.
        if i >= s.len() {
            return None;
        }
        let b = unhexchar(*s.get(i)?)?;
        i += 1;
        while i < s.len() && s.get(i).is_some_and(|c| WS.contains(c)) {
            i += 1;
        }
        out.push(((a << 4) | b) as u8);
    }
    Some(out)
}

/// The per-partition mount options array, collected into (designator,
/// options) pairs in designator order, keeping only the non-empty ones
/// (`bus_append_mount_options()` skips empty entries).
fn collect_mount_options(options: &[Option<Vec<u8>>]) -> Vec<(usize, Vec<u8>)> {
    options
        .iter()
        .enumerate()
        .filter_map(|(d, o)| match o {
            Some(v) if !v.is_empty() => Some((d, v.clone())),
            _ => None,
        })
        .collect()
}

/// `OBJECT_TAGS_MAX` in `src/shared/object-tags.h`.
const OBJECT_TAGS_MAX: usize = 1024;

/// `LOG_EXTRA_FIELDS_MAX` in `src/core/unit.h`
/// (`ENTRY_FIELD_COUNT_MAX - 10`).
const LOG_EXTRA_FIELDS_MAX: usize = 1014;

/// `object_tag_is_valid()`: a name of 1..256 bytes over `[A-Za-z0-9.=-]`
/// that does not begin with `-`, `.` or `=`, and whose last character before
/// a first `=` (or the last character, with no `=`) is not `-` or `.`.
// port: src/shared/object-tags.c object_tag_is_valid tested=settings_differential
fn object_tag_is_valid(s: &[u8]) -> bool {
    let dash_or_dot = |c: Option<&u8>| matches!(c, Some(b'-' | b'.'));
    if s.is_empty() || s.len() >= 256 {
        return false;
    }
    if dash_or_dot(s.first()) || s.first() == Some(&b'=') {
        return false;
    }
    let before = match s.iter().position(|&c| c == b'=') {
        Some(eq) => s.get(eq.wrapping_sub(1)),
        None => s.last(),
    };
    if dash_or_dot(before) {
        return false;
    }
    s.iter().all(|c| c.is_ascii_alphanumeric() || matches!(c, b'-' | b'.' | b'='))
}

/// `object_tag_key()`: everything up to and including a first `=`, or the
/// whole tag when it has none, so a bare tag and an assignment of the same
/// name are kept apart.
// port: src/shared/object-tags.c object_tag_key tested=settings_differential
fn object_tag_key(tag: &[u8]) -> Vec<u8> {
    tag.split_inclusive(|&c| c == b'=').next().unwrap_or_default().to_vec()
}

/// `journal_field_valid()` with `allow_protected=false`: a field name of
/// 1..=64 bytes over `[A-Z0-9_]` that starts with neither `_` nor a digit.
// port: src/libsystemd/sd-journal/journal-file.c journal_field_valid tested=settings_differential
fn journal_field_valid(p: &[u8]) -> bool {
    if p.is_empty() || p.len() > 64 {
        return false;
    }
    match p.first() {
        Some(&c) if c == b'_' || c.is_ascii_digit() => return false,
        _ => {}
    }
    p.iter().all(|&c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == b'_')
}

/// `luo_session_name_is_valid()`: a valid fd name that is also "safe" with
/// no whitespace — so no backslash, quote (`"` `'`), glob character
/// (`*` `?` `[`) or whitespace on top of `fdname_is_valid()`.
// port: src/shared/luo-util.c luo_session_name_is_valid tested=settings_differential
fn luo_session_name_is_valid(name: &[u8]) -> bool {
    // string_is_safe(STRING_DISALLOW_WHITESPACE): non-empty, and none of the
    // baseline-disallowed characters. fdname_is_valid() already keeps it to
    // printable ASCII without ':', so only these extra bytes matter.
    !name.is_empty()
        && fdname_is_valid(name)
        && !name.iter().any(|&c| matches!(c, b' ' | b'\t' | b'\n' | b'\r' | b'\\' | b'"' | b'\'' | b'*' | b'?' | b'['))
}

/// `open_file_parse()`: an `OpenFile=` value, `None` when it will not do.
/// The value is up to three colon-separated words — path, fd name, and
/// comma-separated flags — the path absolute and valid, the fd name valid or
/// defaulted to the path's file name (left empty when it equals it), and the
/// flags at most one of read-only/append/truncate.
// port: src/shared/open-file.c open_file_parse tested=settings_differential
// port: src/shared/open-file.c open_file_validate tested=settings_differential
fn open_file_parse(v: &[u8]) -> Option<OpenFileEntry> {
    let mut cursor = Some(v);
    let words = extract_many_words(&mut cursor, Some(b":"), ExtractFlags::DONT_COALESCE_SEPARATORS | ExtractFlags::CUNESCAPE, 3).ok()?;
    // r == 0: no word at all.
    let path = words.first()?.clone();
    // More than three colon-separated words.
    if cursor.is_some_and(|rest| !rest.is_empty()) {
        return None;
    }
    let mut fdname = words.get(1).cloned().unwrap_or_default();
    let options = words.get(2).cloned().unwrap_or_default();
    let mut flags: u8 = 0;
    let mut p = Some(options.as_slice());
    loop {
        match extract_first_word(&mut p, Some(b","), ExtractFlags::NONE) {
            Ok(Some(word)) => {
                let flag = open_file_flag_from_string(&word)?;
                // A flag given twice.
                if flags & flag != 0 {
                    return None;
                }
                flags |= flag;
            }
            Ok(None) => break,
            Err(_) => return None,
        }
    }
    if fdname.is_empty() {
        let (start, len) = path::extract_filename(&path).ok()?;
        fdname = path.get(start..start + len)?.to_vec();
    }
    // open_file_validate().
    if !path::is_valid(&path) || path.first() != Some(&b'/') {
        return None;
    }
    if !fdname_is_valid(&fdname) {
        return None;
    }
    // At most one of read-only/append/truncate.
    if (flags & OPENFILE_READ_ONLY != 0) as u8 + (flags & OPENFILE_APPEND != 0) as u8 + (flags & OPENFILE_TRUNCATE != 0) as u8 > 1 {
        return None;
    }
    Some(OpenFileEntry { path, fdname, flags })
}

const OPENFILE_READ_ONLY: u8 = 1 << 0;
const OPENFILE_APPEND: u8 = 1 << 1;
const OPENFILE_TRUNCATE: u8 = 1 << 2;
const OPENFILE_GRACEFUL: u8 = 1 << 3;

/// `open_file_flags_from_string()`.
fn open_file_flag_from_string(s: &[u8]) -> Option<u8> {
    Some(match s {
        b"read-only" => OPENFILE_READ_ONLY,
        b"append" => OPENFILE_APPEND,
        b"truncate" => OPENFILE_TRUNCATE,
        b"graceful" => OPENFILE_GRACEFUL,
        _ => return None,
    })
}

/// `open_file_to_string()`: how `systemctl show` renders an `OpenFile=`
/// entry — the path (with `:` escaped), then `:fdname` when the fd name is
/// not the path's own file name, then the flags newest-bit-first, joined with
/// `,` after a `:` (or `::` when there is no explicit fd name).
// port: src/shared/open-file.c open_file_to_string tested=settings_differential
fn open_file_to_string(of: &OpenFileEntry) -> Vec<u8> {
    let mut s = xescape(&of.path, b":");
    // path_extract_filename() cannot fail here: the path validated.
    let has_fdname = match path::extract_filename(&of.path) {
        Ok((start, len)) => of.path.get(start..start + len) != Some(of.fdname.as_slice()),
        Err(_) => true,
    };
    if has_fdname {
        s.push(b':');
        s.extend_from_slice(&of.fdname);
    }
    let mut options: Vec<u8> = Vec::new();
    for (flag, name) in [
        (OPENFILE_READ_ONLY, &b"read-only"[..]),
        (OPENFILE_APPEND, b"append"),
        (OPENFILE_TRUNCATE, b"truncate"),
        (OPENFILE_GRACEFUL, b"graceful"),
    ] {
        if of.flags & flag != 0 {
            if !options.is_empty() {
                options.push(b',');
            }
            options.extend_from_slice(name);
        }
    }
    if !options.is_empty() {
        s.extend_from_slice(if has_fdname { b":" } else { b"::" });
        s.extend_from_slice(&options);
    }
    s
}

/// `CGroupDevicePermissions` bits, with the kernel's `BPF_DEVCG_ACC_*`
/// meanings (`src/core/cgroup.h`).
const CGROUP_DEVICE_MKNOD: u8 = 1 << 0;
const CGROUP_DEVICE_READ: u8 = 1 << 1;
const CGROUP_DEVICE_WRITE: u8 = 1 << 2;
/// `_CGROUP_DEVICE_PERMISSIONS_ALL`
const CGROUP_DEVICE_ALL: u8 = CGROUP_DEVICE_MKNOD | CGROUP_DEVICE_READ | CGROUP_DEVICE_WRITE;

/// `cgroup_device_permissions_from_string()`: `r`, `w` and `m` set the
/// read, write and mknod bits; any other byte makes the whole string
/// invalid. An empty string is all bits clear.
fn device_permissions_from_string(s: &[u8]) -> Option<u8> {
    let mut p = 0u8;
    for &c in s {
        match c {
            b'r' => p |= CGROUP_DEVICE_READ,
            b'w' => p |= CGROUP_DEVICE_WRITE,
            b'm' => p |= CGROUP_DEVICE_MKNOD,
            _ => return None,
        }
    }
    Some(p)
}

/// `cgroup_device_permissions_to_string()`: the bits as `r`, `w`, `m` in
/// that canonical order, matching upstream's lookup table.
fn device_permissions_to_string(p: u8) -> Vec<u8> {
    let mut s = Vec::new();
    if p & CGROUP_DEVICE_READ != 0 {
        s.push(b'r');
    }
    if p & CGROUP_DEVICE_WRITE != 0 {
        s.push(b'w');
    }
    if p & CGROUP_DEVICE_MKNOD != 0 {
        s.push(b'm');
    }
    s
}

/// `valid_device_node_path()`: a superficial check that `path` (already
/// simplified) could be a device node, without looking at the host. It must
/// be below `/dev/` or `/run/systemd/inaccessible/`, must not look like a
/// directory, and must be normalized.
fn valid_device_node_path(p: &[u8]) -> bool {
    (path::startswith(p, b"/dev/").is_some() || path::startswith(p, b"/run/systemd/inaccessible/").is_some())
        && !command::implies_directory(p)
        && path::is_normalized(p)
}

/// `cgroup_io_limit_type_from_string()`: the index of an IO limit key in the
/// four-value tuple, `None` for any other name.
fn io_limit_type(key: &str) -> Option<usize> {
    match key {
        "IOReadBandwidthMax" => Some(0),
        "IOWriteBandwidthMax" => Some(1),
        "IOReadIOPSMax" => Some(2),
        "IOWriteIOPSMax" => Some(3),
        _ => None,
    }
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
pub fn format_timespan(t: u64) -> String {
    String::from_utf8_lossy(&crate::timestamp::format_timespan(t, 0)).into_owned()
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
        Value::I64(i) => text(i.to_string()),
        Value::U32(u) if name.ends_with("DirectoryQuota") => Some(percent::format_percent(*u)),
        Value::U32(u) if name.contains("UMask") || name.contains("Mode") => text(format!("{u:04o}")),
        Value::U32(u) => text(u.to_string()),
        Value::Usec(USEC_INFINITY) if name == "ManagedOOMMemoryPressureDurationUSec" => text("[not set]".to_owned()),
        Value::Usec(u) => text(format_timespan(*u)),
        Value::U64(0) if matches!(name, "CPUWeight" | "StartupCPUWeight") => text("idle".to_owned()),
        Value::U64(u) if name == "CoredumpFilter" => Some(context::format_mask(*u)),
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
            Some(CpuSet { bits: bits.clone() }.to_range_string()).filter(|t| !t.is_empty())
        }
        Value::CpuSet(bits) => Some(hexmem(&CpuSet { bits: bits.clone() }.to_bytes())).filter(|t| !t.is_empty()),
    }
}

/// `cg_mask_supported()`, as far as the memory controller goes: whether the
/// root control group has it, or the `errno` for a host where that cannot
/// be read.
// port: src/basic/cgroup-util.c cg_mask_supported partial
// port: src/basic/cgroup-util.c cg_mask_supported_subtree partial
fn memory_controller() -> Result<bool, i32> {
    const ENOENT: i32 = 2;
    const ESRCH: i32 = 3;
    let errno = |e: std::io::Error| e.raw_os_error().unwrap_or(EINVAL);
    let groups = std::fs::read("/proc/1/cgroup").map_err(|e| match errno(e) {
        ENOENT => ESRCH,
        e => e,
    })?;
    let (from, end) = context::cgroup_root(&groups)?;
    let root = groups.get(from..end).unwrap_or_default();
    let file = [b"/sys/fs/cgroup/", root, b"/cgroup.controllers"].concat();
    let controllers = std::fs::read(Path::new(std::ffi::OsStr::from_bytes(&file))).map_err(errno)?;
    context::has_memory_controller(&controllers)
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
        max = max.max(cpu_set::node_number(entry.file_name().as_bytes()).unwrap_or(0));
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
        // parse_cpu_set(): a word that will not do fails the whole text.
        match cpu_set::parse_cpu_set(&list) {
            Ok(part) if part.refused.is_empty() => all.add_set(&part.set),
            _ => return Err(EINVAL),
        }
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
    /// `UNIT_TRIGGER()` for a `.path` or `.timer`: whether a `Unit=` already
    /// named a unit to trigger, so a second one is ignored.
    trigger_set: bool,
    /// The environment the unit loads in, for the local time zone that
    /// `config_parse_timer()` renders an `OnCalendar=` spec against.
    getenv: Getenv<'a>,
    /// The local time zone, computed once from [`Loader::getenv`] when the
    /// first `OnCalendar=` needs it (`tzset()` reads `/etc/localtime`).
    zone: Option<calendar::LocalZone>,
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

impl<'a> Loader<'a> {
    /// A unit with nothing set yet.
    fn new(name: &[u8], fragment: Option<PathBuf>, scope: Scope, facts: Facts, files: &'a UnitFiles, getenv: Getenv<'a>) -> Loader<'a> {
        Loader {
            unit: Unit {
                name: name.to_vec(),
                load_state: LoadState::Loaded,
                load_error: 0,
                fragment,
                dropins: Vec::new(),
                values: BTreeMap::new(),
                dependencies: Vec::new(),
                mounts_for: Vec::new(),
                conditions: Vec::new(),
                asserts: Vec::new(),
                commands: BTreeMap::new(),
                environment_files: Vec::new(),
                path_specs: Vec::new(),
                socket_ports: Vec::new(),
                socket_fdname: None,
                socket_xattr: Vec::new(),
                socket_extras: false,
                swap_extras: false,
                mount_extras: false,
                automount_extras: false,
                timer_monotonic: Vec::new(),
                timer_calendar: Vec::new(),
                log_extra_fields: Vec::new(),
                open_files: Vec::new(),
                smack_process_label: None,
                bind_mounts: Vec::new(),
                temporary_filesystems: Vec::new(),
                root_hash: Vec::new(),
                root_hash_sig: Vec::new(),
                root_image_options: Vec::new(),
                mount_images: Vec::new(),
                extension_images: Vec::new(),
                device_allow: Vec::new(),
                io_device_weights: Vec::new(),
                io_device_latencies: Vec::new(),
                io_device_limits: Vec::new(),
                bpf_foreign_programs: Vec::new(),
                set_credentials: Vec::new(),
                stdin_data: Vec::new(),
                install: Install::default(),
                diagnostics: Vec::new(),
                dependency_warnings: Vec::new(),
            },
            scope,
            facts,
            files,
            file: PathBuf::new(),
            line: 0,
            trigger_set: false,
            getenv,
            zone: None,
            start_timeout_defined: false,
            job_running_timeout_set: false,
            ioprio: (2, 4),
            read_only_directories: std::collections::BTreeSet::new(),
            refresh_on_reload_flags: 0,
            refresh_on_reload_set: false,
            status_sets: BTreeMap::new(),
        }
    }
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
    fn simplify_path_as(&mut self, p: &[u8], key: &str, fatal: bool, non_api_vfs: bool, relative: bool) -> Option<Vec<u8>> {
        match path::check_setting(p, non_api_vfs, relative) {
            Ok(s) => Some(s),
            Err(problem) => {
                self.refused_path(p, key, fatal, problem);
                None
            }
        }
    }

    /// `path_simplify_and_warn()` with `flags = 0`: like [`simplify_path`]
    /// but with neither `PATH_CHECK_ABSOLUTE` nor `PATH_CHECK_RELATIVE`, so a
    /// relative path is accepted, and with no API-VFS check. Returns the
    /// simplified path, or `None` after logging why it will not do.
    fn simplify_path_any(&mut self, p: &[u8], key: &str) -> Option<Vec<u8>> {
        if !utf8_valid(p) {
            self.refused_path(p, key, false, PathProblem::InvalidUtf8);
            return None;
        }
        let s = path::simplify(p);
        if !path::is_valid(&s) {
            self.refused_path(p, key, false, PathProblem::InvalidLength);
            None
        } else if !path::is_normalized(&s) {
            self.refused_path(p, key, false, PathProblem::NotNormalized);
            None
        } else {
            Some(s)
        }
    }

    /// The log message of `path_simplify_and_warn()`.
    fn refused_path(&mut self, p: &[u8], key: &str, fatal: bool, problem: PathProblem) {
        let what = problem.describe();
        if problem == PathProblem::InvalidUtf8 {
            // log_syntax_invalid_utf8() is always an error.
            self.log(Severity::Error, format!("{key}= path {what}"));
        } else {
            let severity = if fatal { Severity::Error } else { Severity::Warning };
            self.log(severity, format!("{key}= path {what}: {}", String::from_utf8_lossy(p)));
        }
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

    /// `config_parse_unit_description()`, which calls `unit_set_description()`:
    /// the value is specifier-expanded, checked for control characters and
    /// invalid UTF-8, and then stored with `empty_to_null()` — an empty
    /// result clears the description (so `systemctl show` falls back to the
    /// unit id, or, for a `.mount`/`.automount`/`.swap`, to the path its
    /// loading derives).
    // port: src/core/load-fragment.c config_parse_unit_description tested=settings_differential
    // port: src/core/unit.c unit_set_description tested=settings_differential
    fn description(&mut self, value: &[u8]) -> Flow {
        let k = match self.full(value) {
            Ok(k) => k,
            Err(e) => return self.unresolved(value, e),
        };
        if !description_is_valid(&k) {
            return self.warn("Unit description contains control characters or invalid UTF-8, ignoring".to_owned());
        }
        // unit_set_description() stores empty_to_null(description).
        if k.is_empty() {
            self.unit.values.remove("Description");
            return Flow::Continue;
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

    /// `process_deps()`: a dependency of `kind` on the unit each symlink in
    /// `paths` is named after. Where the symlink points only matters for a
    /// warning, and for a target that has no file name.
    // port: src/core/load-dropin.c process_deps tested=settings_differential
    fn process_deps(&mut self, kind: &'static str, paths: &[PathBuf]) {
        let is_instance = resolve::parse(&self.unit.name).is_some_and(|p| p.is_instance());
        // What the manager logs about a unit is held to the unit's own
        // LogLevelMax= (unit_get_log_level_max()), and these are warnings,
        // level 4. The unit file has been read by now, the drop-ins not.
        let logged = !matches!(self.unit.values.get("LogLevelMax"), Some(Value::I32(0..=3)));
        for p in paths {
            let warn = |unit: &mut Unit, problem| {
                if logged {
                    unit.dependency_warnings.push(DependencyWarning { kind, path: p.clone(), problem });
                }
            };
            let (entry_type, entry) = match lookup::classify_dependency_entry(p.as_os_str().as_bytes()) {
                Ok(r) => r,
                Err(_) => {
                    warn(&mut self.unit, DependencyProblem::Unreadable);
                    continue;
                }
            };
            match entry_type {
                // Logged at debug level only.
                DependencyEntry::Mask => continue,
                DependencyEntry::NotSymlink => {
                    warn(&mut self.unit, DependencyProblem::NotSymlink);
                    continue;
                }
                DependencyEntry::InvalidName => {
                    warn(&mut self.unit, DependencyProblem::InvalidName);
                    continue;
                }
                DependencyEntry::Symlink => {}
            }
            let Ok(target) = std::fs::read_link(p) else {
                warn(&mut self.unit, DependencyProblem::Readlink);
                continue;
            };
            let target = target.into_os_string().into_vec();
            let Ok((start, len)) = path::extract_filename(&target) else {
                warn(&mut self.unit, DependencyProblem::TargetName(target));
                continue;
            };
            let target_file = target.get(start..start + len).unwrap_or_default();
            // Not an error, "especially because we didn't check this for a
            // long time".
            if !resolve::symlink_name_compatible(&entry, target_file, is_instance) {
                warn(&mut self.unit, DependencyProblem::DifferentName(target.clone()));
            }
            if self.add_dependency(&[kind], &entry).is_err() {
                warn(&mut self.unit, DependencyProblem::CannotAdd(entry));
            }
        }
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

    /// `config_parse_mount_node()`: `Mount.What=` and `Swap.What=`. The value
    /// is specifier-expanded (`unit_full_printf()`), a `LABEL=`/`UUID=`/…
    /// prefix turned into a `/dev/disk/by-…` node
    /// (`fstab_node_to_udev_node()`), then stored as a plain string
    /// (`config_parse_string()`): an empty result clears it, and one at or
    /// over `PATH_MAX` is refused with a warning. The stored path is not yet
    /// simplified; `swap_add_extras()` does that in [`swap_loaded`].
    // port: src/core/load-fragment.c config_parse_mount_node tested=settings_differential
    fn mount_node(&mut self, key: &'static str, value: &[u8]) -> Flow {
        let resolved = match self.full(value) {
            Ok(k) => k,
            Err(e) => return self.unresolved(value, e),
        };
        let path = fstab_node_to_udev_node(&resolved);
        if path.len() >= path::PATH_MAX {
            return self.warn(format!("Resolved mount path '{}' too long, ignoring.", String::from_utf8_lossy(&path)));
        }
        // config_parse_string(): an empty value removes the setting.
        if path.is_empty() {
            self.unit.values.remove(key);
            return Flow::Continue;
        }
        self.set(key, Value::Str(path))
    }

    /// `config_parse_swap_priority()`: `Swap.Priority=`, a swap priority in
    /// `-1..=32767` (the kernel owns anything below `-1`). An empty value
    /// clears it (back to the `-1` default); anything out of range or not a
    /// number is warned about and ignored.
    // port: src/core/load-fragment.c config_parse_swap_priority tested=settings_differential
    fn swap_priority(&mut self, value: &[u8]) -> Flow {
        if value.is_empty() {
            self.unit.values.remove("Priority");
            return Flow::Continue;
        }
        let priority = match atoi(value) {
            Ok(p) => p,
            Err(_) => return self.warn(format!("Invalid swap priority '{}', ignoring.", String::from_utf8_lossy(value))),
        };
        if priority < -1 {
            return self.warn(format!(
                "Sorry, swap priorities smaller than -1 may only be assigned by the kernel itself, ignoring: {}",
                String::from_utf8_lossy(value)
            ));
        }
        if priority > 32767 {
            return self.warn(format!("Swap priority out of range, ignoring: {}", String::from_utf8_lossy(value)));
        }
        self.set("Priority", Value::I32(priority))
    }

    /// `config_parse_path_spec()`: one entry for `PathExists=` and its like,
    /// the type being the key (`path_type_from_string()` is the inverse of
    /// `path_type_to_string()`, which names the entry in `systemctl show`).
    /// An empty value clears the list, as `path_free_specs()` does.
    // port: src/core/load-fragment.c config_parse_path_spec tested=settings_differential
    fn path_spec(&mut self, key: &'static str, value: &[u8]) -> Flow {
        if value.is_empty() {
            self.unit.path_specs.clear();
            return Flow::Continue;
        }
        let k = match self.path(value) {
            Ok(k) => k,
            Err(e) => return self.unresolved(value, e),
        };
        // path_simplify_and_warn() with PATH_CHECK_ABSOLUTE.
        let Some(s) = self.simplify_path(&k, key, false, false) else {
            return Flow::Continue;
        };
        // LIST_PREPEND(): the list is newest first, so the file's order is
        // kept here and reversed when shown.
        self.unit.path_specs.push((key, s));
        Flow::Continue
    }

    /// `config_parse_trigger_unit()`: the unit a `.path` (or `.timer`)
    /// starts, as a `Before=` and `Triggers=` dependency. Only the first
    /// `Unit=` is taken. `systemctl show` prints it as `Unit=`
    /// (`bus_property_get_triggered_unit()`).
    // port: src/core/load-fragment.c config_parse_trigger_unit tested=settings_differential
    fn trigger_unit(&mut self, value: &[u8]) -> Flow {
        if self.trigger_set {
            return self.warn(format!("Multiple units to trigger specified, ignoring: {}", String::from_utf8_lossy(value)));
        }
        // unit_name_printf()
        let p = match self.printf(value, specifier::UNIT_NAME_MAX, Table::UnitName) {
            Ok(p) => p,
            Err(e) => return self.unresolved(value, e),
        };
        // unit_name_to_type(): a known type suffix. A name that is otherwise
        // invalid is caught by add_dependency, with the same net effect (one
        // warning on this line, no trigger added).
        if name::type_of_name(&p).is_none() {
            return self.warn(format!("Unit type not valid, ignoring: {}", String::from_utf8_lossy(value)));
        }
        if p == self.unit.name {
            return self.warn(format!("Units cannot trigger themselves, ignoring: {}", String::from_utf8_lossy(value)));
        }
        if self.add_dependency(&["Before", "Triggers"], &p).is_err() {
            return self.warn(format!("Failed to add trigger on {}, ignoring", String::from_utf8_lossy(&p)));
        }
        self.trigger_set = true;
        // The dependency carries the name after instance resolution, which
        // is what `systemctl show` prints.
        if let Some((_, name)) = self.unit.dependencies.iter().rev().find(|(k, _)| *k == "Triggers") {
            self.unit.values.insert("Unit", Value::Str(name.clone()));
        }
        Flow::Continue
    }

    /// `patch_var_run()`: rewrite a path below the legacy `/var/run/` to
    /// `/run/`. Logs a notice, which the differential test treats as a
    /// diagnostic on the line, like upstream's `log_syntax(LOG_NOTICE)`.
    fn patch_var_run(&mut self, key: &str, path: &mut Vec<u8>) {
        if let Some(rest) = path::startswith(path, b"/var/run/") {
            let mut z = b"/run/".to_vec();
            z.extend_from_slice(rest);
            self.log(
                Severity::Warning,
                format!(
                    "{key}= references a path below legacy directory /var/run/, updating {} → {}; please update the unit file accordingly.",
                    String::from_utf8_lossy(path),
                    String::from_utf8_lossy(&z),
                ),
            );
            *path = z;
        }
    }

    /// `config_parse_socket_listen()`: one `Listen*=` port, selected by the
    /// `SocketType` the table gives as `ltype`. An empty value clears the
    /// whole list (`socket_free_ports()`). `LIST_APPEND` keeps the file's
    /// order, which `systemctl show` prints as `Listen=` entries.
    // port: src/core/load-fragment.c config_parse_socket_listen tested=settings_differential
    fn socket_listen(&mut self, ltype: &str, key: &str, value: &[u8]) -> Flow {
        if value.is_empty() {
            self.unit.socket_ports.clear();
            return Flow::Continue;
        }
        match ltype {
            "SOCKET_FIFO" | "SOCKET_SPECIAL" | "SOCKET_MQUEUE" | "SOCKET_USB_FUNCTION" => {
                // A file-system node: unit_path_printf(), then
                // path_simplify_and_warn() with PATH_CHECK_ABSOLUTE (and
                // PATH_CHECK_NON_API_VFS for all but ListenSpecial).
                let k = match self.path(value) {
                    Ok(k) => k,
                    Err(e) => return self.unresolved(value, e),
                };
                let non_api = ltype != "SOCKET_SPECIAL";
                let Some(mut s) = self.simplify_path(&k, key, false, non_api) else {
                    return Flow::Continue;
                };
                if ltype == "SOCKET_FIFO" {
                    self.patch_var_run(key, &mut s);
                }
                let (type_name, fs_path) = match ltype {
                    "SOCKET_FIFO" => ("FIFO", Some(s.clone())),
                    "SOCKET_SPECIAL" => ("Special", None),
                    "SOCKET_MQUEUE" => ("MessageQueue", None),
                    _ => ("USBFunction", None),
                };
                self.unit.socket_ports.push(SocketPort { type_name, address: s, fs_path });
                Flow::Continue
            }
            _ if key == "ListenNetlink" => {
                let k = match self.path(value) {
                    Ok(k) => k,
                    Err(e) => return self.unresolved(value, e),
                };
                match socket_address::parse_netlink(&k) {
                    Some(address) => {
                        self.unit.socket_ports.push(SocketPort { type_name: "Netlink", address, fs_path: None });
                        Flow::Continue
                    }
                    None => self.warn(format!("Failed to parse address value in '{}', ignoring: Invalid argument", String::from_utf8_lossy(&k))),
                }
            }
            _ => {
                // ListenStream=/ListenDatagram=/ListenSequentialPacket=: an
                // AF_UNIX, AF_VSOCK or IP address. unit_path_printf(), then
                // patch_var_run() for an absolute path.
                let mut k = match self.path(value) {
                    Ok(k) => k,
                    Err(e) => return self.unresolved(value, e),
                };
                if k.first() == Some(&b'/') {
                    self.patch_var_run(key, &mut k);
                }
                let type_name = match key {
                    "ListenDatagram" => "Datagram",
                    "ListenSequentialPacket" => "SequentialPacket",
                    _ => "Stream",
                };
                match socket_address::parse_socket(&k, socket_ipv6_supported()) {
                    Ok(parsed) => {
                        // socket.c: a SOCK_SEQPACKET address that is not
                        // AF_UNIX is refused.
                        if key == "ListenSequentialPacket" && parsed.family != socket_address::Family::Unix {
                            return self.warn(format!("Address family not supported, ignoring: {}", String::from_utf8_lossy(value)));
                        }
                        self.unit.socket_ports.push(SocketPort { type_name, address: parsed.address, fs_path: parsed.fs_path });
                        Flow::Continue
                    }
                    // -EAFNOSUPPORT (no IPv6 on this host): dropped silently.
                    Err(SocketError::Unsupported) => Flow::Continue,
                    Err(SocketError::Invalid) => {
                        self.warn(format!("Failed to parse address value in '{}', ignoring: Invalid argument", String::from_utf8_lossy(&k)))
                    }
                }
            }
        }
    }

    /// `config_parse_unit_path_strv_printf()` for `Symlinks=`: a list of
    /// absolute paths (unit_path_printf() then path_simplify_and_warn() with
    /// PATH_CHECK_ABSOLUTE). An empty value clears the list; a bad word warns
    /// and stops the line.
    // port: src/core/load-fragment.c config_parse_unit_path_strv_printf tested=settings_differential
    fn socket_symlinks(&mut self, key: &str, value: &[u8]) -> Flow {
        if value.is_empty() {
            self.unit.values.remove("Symlinks");
            return Flow::Continue;
        }
        let mut list: Vec<Vec<u8>> = match self.unit.values.get("Symlinks") {
            Some(Value::Strv(l)) => l.clone(),
            _ => Vec::new(),
        };
        let mut cursor = Some(value);
        // Each word that passes is stored before the next is read
        // (`strv_consume`), so a later failure keeps the earlier words. Here
        // the whole accumulated list is committed before any early return.
        loop {
            let word = match extract_first_word(&mut cursor, None, ExtractFlags::UNQUOTE) {
                Ok(Some(w)) => w,
                Ok(None) => break,
                Err(_) => {
                    self.set("Symlinks", Value::Strv(list));
                    return self.warn(format!("Invalid syntax, ignoring: {}", String::from_utf8_lossy(value)));
                }
            };
            let k = match self.path(&word) {
                Ok(k) => k,
                Err(e) => {
                    self.set("Symlinks", Value::Strv(list));
                    return self.unresolved(&word, e);
                }
            };
            let Some(s) = self.simplify_path(&k, key, false, false) else {
                break;
            };
            list.push(s);
        }
        self.set("Symlinks", Value::Strv(list))
    }

    /// `config_parse_fdname()` for `FileDescriptorName=`: unit_fd_printf()
    /// then fdname_is_valid(). An empty value clears it.
    // port: src/core/load-fragment.c config_parse_fdname tested=settings_differential
    fn fdname(&mut self, value: &[u8]) -> Flow {
        if value.is_empty() {
            self.unit.socket_fdname = None;
            return Flow::Continue;
        }
        let p = match self.printf(value, specifier::FDNAME_MAX, Table::UnitFull) {
            Ok(p) => p,
            Err(e) => return self.unresolved(value, e),
        };
        if !fdname_is_valid(&p) {
            return self.warn(format!("Invalid file descriptor name, ignoring: {}", String::from_utf8_lossy(&p)));
        }
        self.unit.socket_fdname = Some(p);
        Flow::Continue
    }

    /// `config_parse_socket_service()` for `Service=`: unit_name_printf(), a
    /// `.service` suffix, then manager_load_unit() (a valid unit name). The
    /// reference it sets is neither a file dependency nor shown, so only its
    /// warnings are reproduced.
    // port: src/core/load-fragment.c config_parse_socket_service tested=settings_differential
    fn socket_service(&mut self, value: &[u8]) -> Flow {
        let p = match self.printf(value, specifier::UNIT_NAME_MAX, Table::UnitName) {
            Ok(p) => p,
            Err(e) => {
                return self.warn(format!("Failed to resolve unit specifiers in {}, ignoring: {e}", String::from_utf8_lossy(value)));
            }
        };
        if !p.ends_with(b".service") {
            return self.warn(format!("Unit must be of type service, ignoring: {}", String::from_utf8_lossy(value)));
        }
        // manager_load_unit() fails only for a name that is not a valid unit
        // name.
        if !name::is_valid_bytes(&p, name::NameFlags::PLAIN | name::NameFlags::INSTANCE) {
            return self.warn(format!("Failed to load unit {}, ignoring", String::from_utf8_lossy(value)));
        }
        // The reference to the service is set, but it is not shown and the
        // trigger dependency it adds is UNIT_DEPENDENCY_IMPLICIT, so the
        // differential test compares nothing about it.
        Flow::Continue
    }

    /// `config_parse_socket_protocol()` with `parse_socket_protocol()`: the
    /// `SocketProtocol=` value, stored as the integer `systemctl show` prints.
    /// An empty value resets to `IPPROTO_IP` (0); only `udplite`, `sctp`,
    /// `mptcp` and `mptcp-auto` (by name, case-insensitively, or by their
    /// number) are accepted, anything else warns and is ignored
    /// (`-EPROTONOSUPPORT`).
    // port: src/core/load-fragment.c config_parse_socket_protocol tested=settings_differential
    // port: src/core/load-fragment.c parse_socket_protocol tested=settings_differential
    fn socket_protocol(&mut self, key: &'static str, value: &[u8]) -> Flow {
        // IPPROTO_SCTP, IPPROTO_UDPLITE and IPPROTO_MPTCP are fixed Linux
        // numbers; SOCKET_PROTOCOL_AUTO is `1 << 30`
        // (src/shared/ip-protocol-list.h).
        const SCTP: i32 = 132;
        const UDPLITE: i32 = 136;
        const MPTCP: i32 = 262;
        const AUTO: i32 = 1 << 30;
        if value.is_empty() {
            return self.set(key, Value::I32(0));
        }
        if value.eq_ignore_ascii_case(b"mptcp-auto") {
            return self.set(key, Value::I32(MPTCP | AUTO));
        }
        // socket_protocol_from_string() looks up a protocol name (any case),
        // then a base-0 number of a protocol that has a name. Of all those,
        // parse_socket_protocol() keeps only these three.
        let lower = value.to_ascii_lowercase();
        let proto = match lower.as_slice() {
            b"sctp" => Some(SCTP),
            b"udplite" => Some(UDPLITE),
            b"mptcp" => Some(MPTCP),
            _ => atoi(value).ok().filter(|n| matches!(*n, SCTP | UDPLITE | MPTCP)),
        };
        match proto {
            Some(n) => self.set(key, Value::I32(n)),
            None => self.parse_error(key, value),
        }
    }

    /// `config_parse_socket_bind()` for `BindIPv6Only=`
    /// (`socket_address_bind_ipv6_only_or_bool_from_string()`): a boolean
    /// (`yes` is `ipv6-only`, `no` is `both`) or one of `default`, `both`,
    /// `ipv6-only`. Anything else (an empty value included) warns and keeps
    /// the current value.
    // port: src/core/load-fragment.c config_parse_socket_bind tested=settings_differential
    // port: src/shared/socket-label.c socket_address_bind_ipv6_only_or_bool_from_string tested=settings_differential
    fn socket_bind(&mut self, key: &'static str, value: &[u8]) -> Flow {
        let word = match parse::parse_boolean(value) {
            Some(true) => "ipv6-only",
            Some(false) => "both",
            None => match value {
                b"default" => "default",
                b"both" => "both",
                b"ipv6-only" => "ipv6-only",
                _ => return self.parse_error(key, value),
            },
        };
        self.set(key, str_value(word))
    }

    /// `config_parse_socket_bindtodevice()` for `BindToDevice=`:
    /// unit_full_printf() then ifname_valid(). An empty value or `*` clears it;
    /// an invalid interface name warns and is ignored.
    // port: src/core/load-fragment.c config_parse_socket_bindtodevice tested=settings_differential
    fn socket_bindtodevice(&mut self, value: &[u8]) -> Flow {
        if value.is_empty() || value == b"*" {
            self.unit.values.remove("BindToDevice");
            return Flow::Continue;
        }
        let p = match self.full(value) {
            Ok(p) => p,
            Err(e) => return self.unresolved(value, e),
        };
        if !ifname_valid(&p) {
            return self.warn(format!("Invalid interface name, ignoring: {}", String::from_utf8_lossy(&p)));
        }
        self.set("BindToDevice", Value::Str(p))
    }

    /// `config_parse_in_addr_prefixes()` for `IPAddressAllow=`/`IPAddressDeny=`
    /// (`ltype` `AF_UNSPEC`): a whitespace-separated list of address prefixes,
    /// the shortcuts `any`, `localhost`, `link-local` and `multicast` (each a
    /// pair of an IPv4 and an IPv6 prefix), accumulated into a set that masks
    /// each address to its prefix length and drops duplicates
    /// (`in_addr_prefix_add()`). An empty assignment clears the set; an invalid
    /// prefix warns and is skipped; a syntax error warns and stops the line.
    /// `systemctl show` renders the set as one line of the prefixes joined by
    /// spaces (`property_get_ip_address_access()`), in the set's own order,
    /// which is not deterministic across managers, so the differential test
    /// compares the prefixes as a set.
    // port: src/shared/in-addr-prefix-util.c config_parse_in_addr_prefixes tested=settings_differential
    // port: src/shared/in-addr-prefix-util.c in_addr_prefix_add tested=settings_differential
    // port: src/basic/in-addr-util.c in_addr_prefix_from_string_auto_full tested=settings_differential
    // port: src/basic/in-addr-util.c in4_addr_mask tested=settings_differential
    // port: src/basic/in-addr-util.c in6_addr_mask tested=settings_differential
    // port: src/basic/hostname-util.c is_localhost tested=settings_differential
    fn in_addr_prefixes(&mut self, key: &'static str, value: &[u8]) -> Flow {
        if value.is_empty() {
            self.unit.values.remove(key);
            return Flow::Continue;
        }
        let mut list: Vec<Vec<u8>> = match self.unit.values.get(key) {
            Some(Value::Strv(l)) => l.clone(),
            _ => Vec::new(),
        };
        let add = |list: &mut Vec<Vec<u8>>, rendered: Vec<u8>| {
            if !list.contains(&rendered) {
                list.push(rendered);
            }
        };
        let mut p = Some(value);
        loop {
            match extract_first_word(&mut p, None, ExtractFlags::NONE) {
                Ok(Some(word)) => {
                    let shortcut: Option<[InAddrPrefix; 2]> = if word == b"any" {
                        Some([InAddrPrefix::V4([0, 0, 0, 0], 0), InAddrPrefix::V6([0; 16], 0)])
                    } else if is_localhost(&word) {
                        Some([
                            InAddrPrefix::V4([127, 0, 0, 0], 8),
                            InAddrPrefix::V6([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], 128),
                        ])
                    } else if word == b"link-local" {
                        Some([
                            InAddrPrefix::V4([169, 254, 0, 0], 16),
                            InAddrPrefix::V6([0xfe, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 64),
                        ])
                    } else if word == b"multicast" {
                        Some([
                            InAddrPrefix::V4([224, 0, 0, 0], 4),
                            InAddrPrefix::V6([0xff, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 8),
                        ])
                    } else {
                        None
                    };
                    match shortcut {
                        Some(prefixes) => {
                            for pref in &prefixes {
                                add(&mut list, render_in_addr_prefix(pref));
                            }
                        }
                        None => match parse_in_addr_prefix_auto(&word) {
                            Some(pref) => add(&mut list, render_in_addr_prefix(&pref)),
                            None => {
                                self.warn(format!(
                                    "Invalid address prefix is specified in {key}=, ignoring assignment: {}",
                                    String::from_utf8_lossy(&word)
                                ));
                            }
                        },
                    }
                }
                Ok(None) => break,
                // extract_first_word() < 0: warn and stop, keeping what was added.
                Err(_) => {
                    self.warn(format!("Invalid syntax, ignoring: {}", String::from_utf8_lossy(value)));
                    break;
                }
            }
        }
        self.set(key, Value::Strv(list))
    }

    /// `config_parse_cgroup_socket_bind()` for `SocketBindAllow=`/
    /// `SocketBindDeny=`: one `[family:][protocol:]port` item per assignment,
    /// prepended to the list (`LIST_PREPEND`), duplicates kept. An empty
    /// assignment clears the list; a parse failure warns and is ignored.
    /// `systemctl show` prints one line per item, newest first.
    // port: src/core/load-fragment.c config_parse_cgroup_socket_bind tested=settings_differential
    // port: src/shared/parse-helpers.c parse_socket_bind_item tested=settings_differential
    // port: src/basic/parse-util.c parse_ip_port_range tested=settings_differential
    // port: src/basic/parse-util.c parse_range tested=settings_differential
    fn cgroup_socket_bind(&mut self, key: &'static str, value: &[u8]) -> Flow {
        if value.is_empty() {
            self.unit.values.remove(key);
            return Flow::Continue;
        }
        match socket_bind_render(value) {
            Some(rendered) => {
                let mut list: Vec<Vec<u8>> = match self.unit.values.get(key) {
                    Some(Value::Strv(l)) => l.clone(),
                    _ => Vec::new(),
                };
                list.insert(0, rendered);
                self.set(key, Value::Strv(list))
            }
            None => self.warn(format!("Unable to parse {key}= assignment, ignoring: {}", String::from_utf8_lossy(value))),
        }
    }

    /// `config_parse_restrict_network_interfaces()` for
    /// `RestrictNetworkInterfaces=`: a whitespace/comma-separated list of
    /// interface names, with an optional leading `~` that makes it a deny
    /// list. The allow/deny flag is set from the first assignment that creates
    /// the set and kept after; an assignment of the other list type removes
    /// its names rather than adding them. An invalid name warns and is
    /// skipped; a trailing extraction error warns and stops the line. An empty
    /// assignment clears the set (the flag is kept). `systemctl show` prints
    /// the line when the flag is an allow list or the set is non-empty, with a
    /// `~` for a deny list; the set's order is not deterministic across
    /// managers, so the differential test compares the names as a set.
    // port: src/core/load-fragment.c config_parse_restrict_network_interfaces tested=settings_differential
    fn restrict_network_interfaces(&mut self, value: &[u8]) -> Flow {
        const KEY: &str = "RestrictNetworkInterfaces";
        const ALLOW: &str = "RestrictNetworkInterfacesIsAllowList";
        if value.is_empty() {
            // Empty assignment resets the list (the flag is left as it was).
            self.unit.values.remove(KEY);
            return Flow::Continue;
        }
        let (is_allow_rule, rest) = match value.split_first() {
            Some((b'~', tail)) => (false, tail),
            _ => (true, value),
        };
        let mut set: Vec<Vec<u8>> = match self.unit.values.get(KEY) {
            Some(Value::Strv(l)) => l.clone(),
            _ => Vec::new(),
        };
        // set_isempty(): the flag is (re)initialized only when creating the set.
        let allow_list = if set.is_empty() {
            is_allow_rule
        } else {
            matches!(self.unit.values.get(ALLOW), Some(Value::Bool(true)))
        };
        let mut p = Some(rest);
        loop {
            match extract_first_word(&mut p, Some(b" \t\n\r,"), ExtractFlags::UNQUOTE) {
                Ok(Some(word)) => {
                    if !ifname_valid_full(&word, true) {
                        self.warn(format!("Invalid interface name, ignoring: {}", String::from_utf8_lossy(&word)));
                        continue;
                    }
                    if allow_list != is_allow_rule {
                        if let Some(pos) = set.iter().position(|x| x == &word) {
                            set.remove(pos);
                        }
                    } else if !set.contains(&word) {
                        set.push(word);
                    }
                }
                Ok(None) => break,
                Err(_) => {
                    self.warn(format!("Trailing garbage in RestrictNetworkInterfaces, ignoring: {}", String::from_utf8_lossy(rest)));
                    break;
                }
            }
        }
        self.unit.values.insert(KEY, Value::Strv(set));
        self.set(ALLOW, Value::Bool(allow_list))
    }

    /// `config_parse_bind_network_interface()` for `BindNetworkInterface=`:
    /// a single interface name after `unit_full_printf()`. An empty value
    /// clears it; an unresolved specifier or an invalid name warns and is
    /// ignored. `systemctl show` prints it only when it is set.
    // port: src/core/load-fragment.c config_parse_bind_network_interface tested=settings_differential
    fn bind_network_interface(&mut self, value: &[u8]) -> Flow {
        if value.is_empty() {
            self.unit.values.remove("BindNetworkInterface");
            return Flow::Continue;
        }
        let k = match self.full(value) {
            Ok(k) => k,
            Err(e) => return self.unresolved(value, e),
        };
        if !ifname_valid_full(&k, true) {
            return self.warn(format!("Invalid interface name, ignoring: {}", String::from_utf8_lossy(&k)));
        }
        self.set("BindNetworkInterface", Value::Str(k))
    }

    /// `config_parse_bpf_foreign_program()` for `BPFProgram=`: an
    /// `attach-type:path` pair. The attach type (before the first `:`) is
    /// resolved by `bpf_cgroup_attach_type_from_string()`; the path (the
    /// rest) is specifier-expanded (`unit_path_printf()`) and checked with
    /// `path_simplify_and_warn(PATH_CHECK_ABSOLUTE)`. On success the pair is
    /// prepended to the list (`cgroup_context_add_bpf_foreign_program()`,
    /// `LIST_PREPEND`), so `systemctl show` prints it newest first. A missing
    /// colon or empty path, an unknown attach type, an unresolved specifier
    /// or a non-absolute path each warn and leave the list unchanged. An
    /// empty assignment clears the whole list. The `a(ss)` property is
    /// observable under this build (no libbpf is needed to render the stored
    /// configuration).
    // port: src/core/load-fragment.c config_parse_bpf_foreign_program tested=settings_differential
    fn bpf_foreign_program(&mut self, value: &[u8]) -> Flow {
        const KEY: &str = "BPFProgram";
        if value.is_empty() {
            self.unit.bpf_foreign_programs.clear();
            return Flow::Continue;
        }
        // extract_first_word(&p, &word, ":", flags=0): the attach type, with
        // the rest of the line left in `p`.
        let mut p = Some(value);
        let word = match extract_first_word(&mut p, Some(b":"), ExtractFlags::NONE) {
            Ok(w) => w,
            // flags=0 never unescapes, so this only happens on allocation
            // failure upstream; treat it as a syntax error here.
            Err(e) => return self.invalid_syntax_bpf(KEY, value, e),
        };
        let Some(word) = word else {
            return self.warn(format!("Invalid syntax in {KEY}=, ignoring: {}", String::from_utf8_lossy(value)));
        };
        // r == 0 || isempty(p): nothing after the colon.
        let path_part = match p {
            Some(rest) if !rest.is_empty() => rest,
            _ => return self.warn(format!("Invalid syntax in {KEY}=, ignoring: {}", String::from_utf8_lossy(value))),
        };
        if !bpf_cgroup_attach_type_valid(&word) {
            return self.warn(format!(
                "Unknown BPF attach type={}, ignoring: {}",
                String::from_utf8_lossy(&word),
                String::from_utf8_lossy(value)
            ));
        }
        let resolved = match self.path(path_part) {
            Ok(r) => r,
            Err(e) => return self.unresolved(path_part, e),
        };
        let Some(simplified) = self.simplify_path(&resolved, KEY, false, false) else {
            return Flow::Continue;
        };
        // cgroup_context_add_bpf_foreign_program() prepends (LIST_PREPEND).
        self.unit.bpf_foreign_programs.insert(0, (word, simplified));
        Flow::Continue
    }

    /// The "Invalid syntax" warning `config_parse_bpf_foreign_program()`
    /// logs through `log_syntax_parse_error()` on an extraction failure.
    fn invalid_syntax_bpf(&mut self, key: &str, value: &[u8], _e: ExtractError) -> Flow {
        self.warn(format!("Invalid syntax in {key}=, ignoring: {}", String::from_utf8_lossy(value)))
    }

    /// `config_parse_ip_filter_bpf_progs()` for `IPIngressFilterPath=` and
    /// `IPEgressFilterPath=`: one path per assignment, specifier-expanded
    /// (`unit_path_printf()`) and checked with
    /// `path_simplify_and_warn(PATH_CHECK_ABSOLUTE)`, appended to the key's
    /// own list unless already present (`strv_contains()` dedup). An empty
    /// assignment clears the list; an unresolved specifier or a non-absolute
    /// path warns and leaves it unchanged. Upstream also warns once, for the
    /// first unit, when the kernel does not support BPF/cgroup firewalling
    /// (`bpf_program_supported()`); that run-time probe succeeds in the test
    /// environment and `systemd-analyze verify` emits nothing for it, so it
    /// is not reproduced here. The `as` property renders the stored paths and
    /// is observable under this build.
    // port: src/core/load-fragment.c config_parse_ip_filter_bpf_progs tested=settings_differential
    fn ip_filter_bpf_progs(&mut self, key: &'static str, value: &[u8]) -> Flow {
        if value.is_empty() {
            self.unit.values.remove(key);
            return Flow::Continue;
        }
        let resolved = match self.path(value) {
            Ok(r) => r,
            Err(e) => return self.unresolved(value, e),
        };
        let Some(simplified) = self.simplify_path(&resolved, key, false, false) else {
            return Flow::Continue;
        };
        let mut list: Vec<Vec<u8>> = match self.unit.values.get(key) {
            Some(Value::Strv(l)) => l.clone(),
            _ => Vec::new(),
        };
        // strv_contains(): a path already stored is not added again.
        if list.contains(&simplified) {
            return Flow::Continue;
        }
        list.push(simplified);
        self.set(key, Value::Strv(list))
    }

    /// `config_parse_io_uring_filter()` for `IOUringFilter=`: a
    /// whitespace/comma-separated list of io_uring operation names, with an
    /// optional leading `~` that makes it a deny list
    /// (`io_uring_op_from_string()`). The set is "allocated" on the first
    /// non-empty assignment, which fixes the allow/deny flag
    /// (`allow_list = !invert`); later assignments keep the flag, and an
    /// assignment of the other list type removes its operations rather than
    /// adding them. An unknown operation warns and is skipped (the rest of
    /// the line is still read); a trailing extraction error warns and stops
    /// the line but keeps what was already stored (upstream mutates the set
    /// in place). An empty assignment frees the set and resets the flag to a
    /// deny list. `systemctl show` prints the line when the flag is an allow
    /// list or the set is non-empty, with a `~` for a deny list and the
    /// operation names sorted (`exec_context_get_io_uring_filter()`,
    /// `strv_sort()`). The `(bas)` property renders the operation names and
    /// is observable under this build (io_uring filter support is not
    /// gated on libbpf).
    ///
    /// The state is kept in two values: `IOUringFilter`, the sorted
    /// operation names (present, possibly empty, exactly when upstream's set
    /// is allocated), and `IOUringFilterAllowList`, the `allow_list` flag.
    // port: src/core/load-fragment.c config_parse_io_uring_filter tested=settings_differential
    fn io_uring_filter(&mut self, value: &[u8]) -> Flow {
        const KEY: &str = "IOUringFilter";
        const ALLOW: &str = "IOUringFilterAllowList";
        // isempty(rvalue): free the set, allow_list false.
        if value.is_empty() {
            self.unit.values.remove(KEY);
            self.unit.values.remove(ALLOW);
            return Flow::Continue;
        }
        // A leading '~' selects the deny list.
        let (invert, rest) = match value.split_first() {
            Some((b'~', tail)) => (true, tail),
            _ => (false, value),
        };
        // `*filter` is allocated once the key is present (even if empty).
        let allocated = self.unit.values.contains_key(KEY);
        let (mut ops, allow_list) = if allocated {
            let set = match self.unit.values.get(KEY) {
                Some(Value::Strv(l)) => l.clone(),
                _ => Vec::new(),
            };
            (set, matches!(self.unit.values.get(ALLOW), Some(Value::Bool(true))))
        } else {
            // set_new(): a fresh set, allow_list = !invert.
            (Vec::new(), !invert)
        };
        let mut p = Some(rest);
        loop {
            match extract_first_word(&mut p, Some(b" \t\n\r,"), ExtractFlags::UNQUOTE) {
                Ok(Some(word)) => {
                    if !io_uring_op_valid(&word) {
                        self.warn(format!("Unknown io_uring operation, ignoring: {}", String::from_utf8_lossy(&word)));
                        continue;
                    }
                    // invert != allow_list: add the operation, else remove it.
                    if invert != allow_list {
                        if let Err(at) = ops.binary_search(&word) {
                            ops.insert(at, word);
                        }
                    } else if let Ok(at) = ops.binary_search(&word) {
                        ops.remove(at);
                    }
                }
                Ok(None) => break,
                // extract_first_word() < 0: upstream warns and returns, but
                // the set it mutated in place stays as it is, so commit it.
                Err(_) => {
                    self.warn(format!("Invalid syntax, ignoring: {}", String::from_utf8_lossy(value)));
                    break;
                }
            }
        }
        // The set is now allocated (non-NULL).
        self.unit.values.insert(KEY, Value::Strv(ops));
        self.set(ALLOW, Value::Bool(allow_list))
    }

    /// `config_parse_ip_tos()` for `IPTOS=` (`ip_tos_from_string()` with a
    /// fallback to a number): one of `low-delay`, `throughput`, `reliability`
    /// or `low-cost`, or a number from 0 to 255. An empty value resets to the
    /// default (-1); anything else warns and keeps the current value.
    // port: src/core/load-fragment.c config_parse_ip_tos tested=settings_differential
    // port: src/basic/socket-util.c ip_tos_from_string tested=settings_differential
    fn ip_tos(&mut self, key: &'static str, value: &[u8]) -> Flow {
        if value.is_empty() {
            return self.set(key, Value::I32(-1));
        }
        // IPTOS_LOWDELAY 0x10, IPTOS_THROUGHPUT 0x08, IPTOS_RELIABILITY 0x04,
        // IPTOS_LOWCOST 0x02.
        let tos = match value {
            b"low-delay" => Some(0x10),
            b"throughput" => Some(0x08),
            b"reliability" => Some(0x04),
            b"low-cost" => Some(0x02),
            _ => atou(value, 0xff).ok().map(|u| u as i32),
        };
        match tos {
            Some(n) => self.set(key, Value::I32(n)),
            None => self.parse_error(key, value),
        }
    }

    /// `config_parse_socket_timestamping()` for `Timestamping=`
    /// (`socket_timestamping_from_string_harder()`): `off`, `us`, `ns`, the
    /// aliases `usec`/`µs`/`μs` and `nsec`, or a boolean (`yes` is `ns`, `no`
    /// is `off`). Anything else (an empty value included) warns and keeps the
    /// current value.
    // port: src/core/load-fragment.c config_parse_socket_timestamping tested=settings_differential
    // port: src/core/socket.c socket_timestamping_from_string_harder tested=settings_differential
    fn socket_timestamping(&mut self, key: &'static str, value: &[u8]) -> Flow {
        let word = match value {
            b"off" => Some("off"),
            b"us" => Some("us"),
            b"ns" => Some("ns"),
            b"nsec" => Some("ns"),
            // "usec", and the micro sign and the small greek mu.
            b"usec" => Some("us"),
            _ if value == "µs".as_bytes() || value == "μs".as_bytes() => Some("us"),
            _ => match parse::parse_boolean(value) {
                Some(true) => Some("ns"),
                Some(false) => Some("off"),
                None => None,
            },
        };
        match word {
            Some(w) => self.set(key, str_value(w)),
            None => self.parse_error(key, value),
        }
    }

    /// `config_parse_socket_defer_trigger()` for `DeferTrigger=`
    /// (`socket_defer_trigger_from_string()`, a table with a boolean): `no`,
    /// `yes`, `patient`, or a boolean (`no`/`yes`). Anything else (an empty
    /// value included) warns and keeps the current value.
    // port: src/core/load-fragment.c config_parse_socket_defer_trigger tested=settings_differential
    // port: src/core/socket.c socket_defer_trigger_from_string tested=settings_differential
    fn socket_defer_trigger(&mut self, key: &'static str, value: &[u8]) -> Flow {
        let word = match parse::parse_boolean(value) {
            Some(false) => Some("no"),
            Some(true) => Some("yes"),
            None => match value {
                b"no" => Some("no"),
                b"yes" => Some("yes"),
                b"patient" => Some("patient"),
                _ => None,
            },
        };
        match word {
            Some(w) => self.set(key, str_value(w)),
            None => self.parse_error(key, value),
        }
    }

    /// `config_parse_xattr()` for `XAttrEntryPoint=`, `XAttrListen=` and
    /// `XAttrAccept=`: a `name=value` pair, both halves specifier-expanded,
    /// the name required to begin with `user.`. An empty value clears that
    /// key's list; a missing `=`, a specifier that will not resolve or a name
    /// that is not under `user.` warns and is ignored.
    // port: src/core/load-fragment.c config_parse_xattr tested=settings_differential
    fn xattr(&mut self, key: &'static str, value: &[u8]) -> Flow {
        if value.is_empty() {
            self.unit.socket_xattr.retain(|(prop, _, _)| *prop != key);
            return Flow::Continue;
        }
        // split_pair(rvalue, "="): the name up to the first `=`, the value
        // after it.
        let Some(eq) = value.iter().position(|&c| c == b'=') else {
            return self.parse_error(key, value);
        };
        let (name_raw, rest) = value.split_at(eq);
        let value_raw = rest.split_first().map_or(&[][..], |(_, v)| v);
        let name = match self.full(name_raw) {
            Ok(n) => n,
            Err(_) => {
                return self.warn(format!(
                    "Failed to expand specifiers in extended attribute expression, ignoring: {}",
                    String::from_utf8_lossy(name_raw)
                ));
            }
        };
        if !name.starts_with(b"user.") {
            return self.warn(format!(
                "Extended attribute name does not begin with 'user.', ignoring: {}",
                String::from_utf8_lossy(&name)
            ));
        }
        let val = match self.full(value_raw) {
            Ok(v) => v,
            Err(_) => {
                return self.warn(format!(
                    "Failed to expand specifiers in extended attribute expression, ignoring: {}",
                    String::from_utf8_lossy(value_raw)
                ));
            }
        };
        self.unit.socket_xattr.push((key, name, val));
        Flow::Continue
    }

    /// `config_parse_string()` with no flags, for `TCPCongestion=`: the string
    /// as written (no specifier expansion). An empty value clears it.
    // port: src/shared/conf-parser.c config_parse_string tested=settings_differential
    fn plain_string(&mut self, key: &'static str, value: &[u8]) -> Flow {
        if value.is_empty() {
            self.unit.values.remove(key);
            return Flow::Continue;
        }
        self.set(key, Value::Str(value.to_vec()))
    }

    /// The local time zone, computed once from the unit's environment
    /// (`tzset()` reads `/etc/localtime` when `$TZ` is unset), cached for
    /// the next `OnCalendar=`. It is only consulted for a spec that names
    /// a zone implicitly (daylight saving on or off), which the generated
    /// specs never do.
    fn local_zone(&mut self) -> calendar::LocalZone {
        if let Some(z) = &self.zone {
            return z.clone();
        }
        let get = self.getenv;
        let mut clock = localtime::Clock::new(get("TZ").as_deref(), get("TZDIR").as_deref());
        let z = clock.local_zone();
        self.zone = Some(z.clone());
        z
    }

    /// `config_parse_timer()`: an `On…Sec=` monotonic value or an
    /// `OnCalendar=` calendar spec, selected by the `TimerBase` the table
    /// gives as `ltype`. An empty value clears the whole list
    /// (`timer_free_values()`). A monotonic value is a `parse_sec()` µs
    /// count under the `…USec` name `systemctl show` prints; a calendar
    /// value is parsed and rendered now (`calendar_spec_to_string()`) so
    /// the string can be shown without the manager. `LIST_PREPEND()` keeps
    /// the list newest first, which the file order gives when reversed at
    /// show time.
    // port: src/core/load-fragment.c config_parse_timer tested=settings_differential
    fn timer(&mut self, ltype: &str, value: &[u8]) -> Flow {
        if value.is_empty() {
            // timer_free_values(): the monotonic and calendar values share
            // one list upstream.
            self.unit.timer_monotonic.clear();
            self.unit.timer_calendar.clear();
            return Flow::Continue;
        }
        // unit_full_printf()
        let k = match self.full(value) {
            Ok(k) => k,
            Err(e) => return self.unresolved(value, e),
        };
        if ltype == "TIMER_CALENDAR" {
            let zone = self.local_zone();
            let spec = match calendar::from_string(&k, &zone) {
                Ok(c) => c,
                Err(_) => {
                    return self.warn(format!("Failed to parse calendar specification, ignoring: {}", String::from_utf8_lossy(&k)));
                }
            };
            if calendar::calendar_spec_weekday_conflicts(&spec).is_some() {
                // The value is still added; upstream only warns that the
                // timer will never elapse.
                self.log(Severity::Warning, "Weekday constraint does not match the fixed date, so this timer will never elapse.".to_owned());
            }
            self.unit.timer_calendar.push(calendar::calendar_spec_to_string(&spec, &zone));
        } else {
            let usec = match parse::parse_sec(&k) {
                Ok(u) => u,
                Err(_) => return self.warn(format!("Failed to parse timer value, ignoring: {}", String::from_utf8_lossy(&k))),
            };
            // A base the table does not name is impossible; skip it rather
            // than panic.
            if let Some(base) = timer_base_usec_name(ltype) {
                self.unit.timer_monotonic.push((base, usec));
            }
        }
        Flow::Continue
    }

    /// `config_parse_tags()`: the `Tags=` of `[Unit]`. Each word is
    /// specifier-expanded and, if a valid object tag, added to the unit's
    /// tags; `object_tags_edit()` then deduplicates by key (everything up to
    /// and including a first `=`, so a bare tag and an assignment of the same
    /// name coexist), with the later value winning, and sorts the result. An
    /// empty value clears the list. More than `OBJECT_TAGS_MAX` tags warns
    /// and leaves the list as it was.
    // port: src/core/load-fragment.c config_parse_tags tested=settings_differential
    // port: src/shared/object-tags.c object_tags_edit tested=settings_differential
    fn tags(&mut self, value: &[u8]) -> Flow {
        if value.is_empty() {
            self.unit.values.remove("Tags");
            return Flow::Continue;
        }
        // The current tags, keyed as object_tag_key() does; a BTreeMap keeps
        // them in the same order strv_sort() gives (the key is a prefix of
        // the tag, so key order and tag order agree).
        let mut by_key: BTreeMap<Vec<u8>, Vec<u8>> = BTreeMap::new();
        if let Some(Value::Strv(l)) = self.unit.values.get("Tags") {
            for tag in l {
                by_key.insert(object_tag_key(tag), tag.clone());
            }
        }
        let mut cursor = Some(value);
        loop {
            match extract_first_word(&mut cursor, None, ExtractFlags::NONE) {
                Ok(Some(word)) => {
                    // unit_full_printf()
                    let tag = match self.full(&word) {
                        Ok(t) => t,
                        Err(e) => {
                            self.unresolved(&word, e);
                            continue;
                        }
                    };
                    if !object_tag_is_valid(&tag) {
                        self.warn(format!("Unit tag is invalid, ignoring: {}", String::from_utf8_lossy(&tag)));
                        continue;
                    }
                    by_key.insert(object_tag_key(&tag), tag);
                }
                Ok(None) => break,
                Err(_) => return self.warn(format!("Invalid syntax, ignoring: {}", String::from_utf8_lossy(value))),
            }
        }
        if by_key.len() > OBJECT_TAGS_MAX {
            // object_tags_edit() returns -E2BIG, and config_parse_tags()
            // then keeps the tags it had.
            return self.warn("Too many unit tags specified, ignoring.".to_owned());
        }
        self.set("Tags", Value::Strv(by_key.into_values().collect()))
    }

    /// `config_parse_exec_smack_process_label()`: a leading `-` marks the
    /// label as ignorable; the rest is specifier-expanded and stored. An
    /// empty value clears it. A specifier failure is fatal unless the label
    /// is ignorable.
    // port: src/core/load-fragment.c config_parse_exec_smack_process_label tested=settings_differential
    fn smack_process_label(&mut self, value: &[u8]) -> Flow {
        if value.is_empty() {
            self.unit.smack_process_label = None;
            return Flow::Continue;
        }
        let (ignore, rvalue) = match value.split_first() {
            Some((b'-', rest)) => (true, rest),
            _ => (false, value),
        };
        match self.full(rvalue) {
            Ok(k) => {
                self.unit.smack_process_label = Some((ignore, k));
                Flow::Continue
            }
            Err(e) if ignore => self.unresolved(rvalue, e),
            Err(_) => self.fatal(format!("Failed to resolve unit specifiers in '{}'", String::from_utf8_lossy(rvalue))),
        }
    }

    /// `config_parse_log_extra_fields()`: each word (unescaped and unquoted)
    /// is specifier-expanded and kept when it has a `=` and a valid journal
    /// field name; an empty value clears the list.
    // port: src/core/load-fragment.c config_parse_log_extra_fields tested=settings_differential
    fn log_extra_fields(&mut self, value: &[u8]) -> Flow {
        if value.is_empty() {
            self.unit.log_extra_fields.clear();
            return Flow::Continue;
        }
        let mut cursor = Some(value);
        loop {
            match extract_first_word(&mut cursor, None, ExtractFlags::CUNESCAPE | ExtractFlags::UNQUOTE) {
                Ok(Some(word)) => {
                    // unit_full_printf()
                    let k = match self.full(&word) {
                        Ok(k) => k,
                        Err(e) => {
                            self.unresolved(&word, e);
                            continue;
                        }
                    };
                    let Some(eq) = k.iter().position(|&c| c == b'=') else {
                        self.warn(format!("Log field lacks '=' character, ignoring: {}", String::from_utf8_lossy(&k)));
                        continue;
                    };
                    if !journal_field_valid(k.get(..eq).unwrap_or_default()) {
                        self.warn(format!("Log field name is invalid, ignoring: {}", String::from_utf8_lossy(&k)));
                        continue;
                    }
                    if self.unit.log_extra_fields.len() >= LOG_EXTRA_FIELDS_MAX {
                        return self.warn("Too many extra log fields, ignoring some.".to_owned());
                    }
                    self.unit.log_extra_fields.push(k);
                }
                Ok(None) => break,
                Err(_) => return self.warn(format!("Invalid syntax, ignoring: {}", String::from_utf8_lossy(value))),
            }
        }
        Flow::Continue
    }

    /// `config_parse_luo_sessions()`: the `LUOSession=` list, each a valid
    /// LUO session name (an fd name with no whitespace or other unsafe
    /// character), deduplicated in file order and then sorted. An empty value
    /// clears the list.
    // port: src/core/load-fragment.c config_parse_luo_sessions tested=settings_differential
    fn luo_sessions(&mut self, value: &[u8]) -> Flow {
        if value.is_empty() {
            self.unit.values.remove("LUOSession");
            return Flow::Continue;
        }
        let mut sessions: Vec<Vec<u8>> = match self.unit.values.get("LUOSession") {
            Some(Value::Strv(l)) => l.clone(),
            _ => Vec::new(),
        };
        let mut cursor = Some(value);
        loop {
            match extract_first_word(&mut cursor, None, ExtractFlags::NONE) {
                Ok(Some(word)) => {
                    if !luo_session_name_is_valid(&word) {
                        self.warn(format!("LUO session name contains invalid characters, ignoring: {}", String::from_utf8_lossy(&word)));
                        continue;
                    }
                    if sessions.contains(&word) {
                        self.warn(format!("Duplicate LUO session name, ignoring: {}", String::from_utf8_lossy(&word)));
                        continue;
                    }
                    sessions.push(word);
                }
                Ok(None) => break,
                Err(_) => return self.parse_error("LUOSession", value),
            }
        }
        sessions.sort();
        self.set("LUOSession", Value::Strv(sessions))
    }

    /// `config_parse_open_file()`: one `OpenFile=` entry parsed by
    /// `open_file_parse()`, appended to the list. An empty value clears the
    /// list; a malformed entry warns and is dropped.
    // port: src/core/load-fragment.c config_parse_open_file tested=settings_differential
    fn open_file(&mut self, key: &str, value: &[u8]) -> Flow {
        if value.is_empty() {
            self.unit.open_files.clear();
            return Flow::Continue;
        }
        match open_file_parse(value) {
            Some(of) => {
                self.unit.open_files.push(of);
                Flow::Continue
            }
            None => self.parse_error(key, value),
        }
    }

    /// `config_parse_bind_paths()`: `BindPaths=` and `BindReadOnlyPaths=`,
    /// which share one list told apart by `read_only`. Each tuple is
    /// `source[:destination[:options]]`: the source's specifiers are
    /// expanded, then a leading `-` on the result turns on `ignore_enoent`
    /// and is dropped, and both paths are simplified and must be absolute;
    /// `options` is `rbind` (the default) or `norbind`. A fourth field, or
    /// an unknown option, drops the tuple. An empty assignment of either
    /// key clears the whole list.
    // port: src/core/load-fragment.c config_parse_bind_paths tested=settings_differential
    fn bind_paths(&mut self, key: &str, value: &[u8]) -> Flow {
        if value.is_empty() {
            self.unit.bind_mounts.clear();
            return Flow::Continue;
        }
        let read_only = key.contains("ReadOnly");
        let mut p = Some(value);
        loop {
            let tuple = match extract_first_word(&mut p, None, ExtractFlags::UNQUOTE | ExtractFlags::RETAIN_ESCAPE) {
                Ok(Some(t)) => t,
                Ok(None) => break,
                // log_syntax_parse_error() is non-fatal: it keeps what was
                // parsed and stops.
                Err(_) => return self.parse_error(key, value),
            };
            let mut q = Some(tuple.as_slice());
            let flags = ExtractFlags::CUNESCAPE | ExtractFlags::UNESCAPE_SEPARATORS | ExtractFlags::DONT_COALESCE_SEPARATORS;
            let fields = match extract_many_words(&mut q, Some(b":"), flags, 4) {
                Ok(f) if !f.is_empty() => f,
                _ => {
                    self.warn(format!("Failed to parse {key}=, ignoring: {}", String::from_utf8_lossy(&tuple)));
                    continue;
                }
            };
            if fields.len() >= 4 {
                self.warn(format!("Too many parameters in {key}=, ignoring: {}", String::from_utf8_lossy(&tuple)));
                continue;
            }
            let n_fields = fields.len();
            let field = |n: usize| fields.get(n).map(Vec::as_slice).unwrap_or_default();
            // Source: resolve specifiers, then a leading "-" is ignore_enoent.
            let sresolved = match self.path(field(0)) {
                Ok(r) => r,
                Err(e) => {
                    self.unresolved(field(0), e);
                    continue;
                }
            };
            let ignore_enoent = sresolved.first() == Some(&b'-');
            let s = if ignore_enoent { sresolved.get(1..).unwrap_or_default() } else { sresolved.as_slice() };
            let Some(source) = self.simplify_path(s, key, false, false) else {
                continue;
            };
            // Destination: the second field, else the source.
            let destination = if n_fields >= 2 {
                let dresolved = match self.path(field(1)) {
                    Ok(r) => r,
                    Err(e) => {
                        self.unresolved(field(1), e);
                        continue;
                    }
                };
                match self.simplify_path(&dresolved, key, false, false) {
                    Some(d) => d,
                    None => continue,
                }
            } else {
                source.clone()
            };
            // Options: the third field, rbind (default) or norbind.
            let recursive = if n_fields >= 3 {
                let options = field(2);
                if options.is_empty() || options == b"rbind" {
                    true
                } else if options == b"norbind" {
                    false
                } else {
                    self.warn(format!("Invalid option string, ignoring setting: {}", String::from_utf8_lossy(options)));
                    continue;
                }
            } else {
                true
            };
            self.unit.bind_mounts.push(BindMount { source, destination, read_only, recursive, ignore_enoent });
        }
        Flow::Continue
    }

    /// `config_parse_temporary_filesystems()`: `TemporaryFileSystem=`
    /// entries `path[:options]`. The path (the word up to the first `:`) has
    /// its specifiers expanded and is simplified and must be absolute; the
    /// options (the rest of the word) are kept as given. An empty
    /// assignment clears the list.
    // port: src/core/load-fragment.c config_parse_temporary_filesystems tested=settings_differential
    fn temporary_filesystems(&mut self, value: &[u8]) -> Flow {
        if value.is_empty() {
            self.unit.temporary_filesystems.clear();
            return Flow::Continue;
        }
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
            let mut w = Some(word.as_slice());
            let path = match extract_first_word(&mut w, Some(b":"), ExtractFlags::DONT_COALESCE_SEPARATORS) {
                Ok(Some(pp)) => pp,
                Ok(None) => {
                    self.warn(format!("Invalid syntax, ignoring: {}", String::from_utf8_lossy(&word)));
                    continue;
                }
                Err(_) => {
                    self.warn(format!("Failed to extract first word, ignoring: {}", String::from_utf8_lossy(&word)));
                    continue;
                }
            };
            let options = w.map(<[u8]>::to_vec).unwrap_or_default();
            let resolved = match self.path(&path) {
                Ok(r) => r,
                Err(e) => {
                    self.unresolved(&path, e);
                    continue;
                }
            };
            let Some(simplified) = self.simplify_path(&resolved, "TemporaryFileSystem", false, false) else {
                continue;
            };
            self.unit.temporary_filesystems.push((simplified, options));
        }
        Flow::Continue
    }

    /// `config_parse_exec_root_hash()`: `RootHash=`. An absolute path is
    /// stored verbatim in `RootHashPath`; otherwise the value is inline hex,
    /// decoded (whitespace ignored) and kept only when it is at least
    /// `sizeof(sd_id128_t)` (16) bytes. Specifiers are not resolved. An empty
    /// assignment clears both. Each form clears the other.
    // port: src/core/load-fragment.c config_parse_exec_root_hash tested=settings_differential
    fn root_hash(&mut self, value: &[u8]) -> Flow {
        if value.is_empty() {
            self.unit.values.remove("RootHashPath");
            self.unit.root_hash.clear();
            return Flow::Continue;
        }
        // path_is_absolute(): a path to load, kept verbatim.
        if value.first() == Some(&b'/') {
            self.unit.values.insert("RootHashPath", Value::Str(value.to_vec()));
            self.unit.root_hash.clear();
            return Flow::Continue;
        }
        match unhexmem(value) {
            None => self.warn(format!("Failed to decode RootHash=, ignoring: {}", String::from_utf8_lossy(value))),
            Some(bytes) if bytes.len() < 16 => {
                self.warn(format!("RootHash= is too short, ignoring: {}", String::from_utf8_lossy(value)))
            }
            Some(bytes) => {
                self.unit.root_hash = bytes;
                self.unit.values.remove("RootHashPath");
                Flow::Continue
            }
        }
    }

    /// `config_parse_exec_root_hash_sig()`: `RootHashSignature=`. An absolute
    /// path is stored verbatim in `RootHashSignaturePath`; otherwise the
    /// value must start with `base64:` and the rest is Base64-decoded. An
    /// empty assignment clears both. Each form clears the other.
    // port: src/core/load-fragment.c config_parse_exec_root_hash_sig tested=settings_differential
    fn root_hash_sig(&mut self, value: &[u8]) -> Flow {
        if value.is_empty() {
            self.unit.values.remove("RootHashSignaturePath");
            self.unit.root_hash_sig.clear();
            return Flow::Continue;
        }
        if value.first() == Some(&b'/') {
            self.unit.values.insert("RootHashSignaturePath", Value::Str(value.to_vec()));
            self.unit.root_hash_sig.clear();
            return Flow::Continue;
        }
        let Some(rest) = value.strip_prefix(b"base64:") else {
            return self.warn(format!(
                "Failed to decode RootHashSignature=, not a path but doesn't start with 'base64:', ignoring: {}",
                String::from_utf8_lossy(value)
            ));
        };
        match unbase64mem(rest) {
            Some(bytes) => {
                self.unit.root_hash_sig = bytes;
                self.unit.values.remove("RootHashSignaturePath");
                Flow::Continue
            }
            None => self.warn(format!("Failed to decode RootHashSignature=, ignoring: {}", String::from_utf8_lossy(value))),
        }
    }

    /// `config_parse_root_image_options()`: `RootImageOptions=`, a
    /// space-separated list of `partition:options` (or bare `options` for
    /// the root partition). The whole list is parsed up front by
    /// `strv_split_colon_pairs()`, which fails (ignoring the whole setting,
    /// keeping any previous value) if a group has more than two
    /// colon-separated words. Each non-empty assignment replaces the set; an
    /// empty assignment clears it. Options have their specifiers expanded; an
    /// unknown partition name is skipped.
    // port: src/core/load-fragment.c config_parse_root_image_options tested=settings_differential
    fn root_image_options(&mut self, key: &str, value: &[u8]) -> Flow {
        if value.is_empty() {
            self.unit.root_image_options.clear();
            return Flow::Continue;
        }
        // strv_split_colon_pairs(): the (first, second-or-empty) pairs.
        let mut pairs: Vec<(Vec<u8>, Vec<u8>)> = Vec::new();
        let mut p = Some(value);
        loop {
            let tuple = match extract_first_word(&mut p, None, ExtractFlags::UNQUOTE | ExtractFlags::RETAIN_ESCAPE) {
                Ok(Some(t)) => t,
                Ok(None) => break,
                Err(_) => return self.parse_error(key, value),
            };
            let mut q = Some(tuple.as_slice());
            let got = match extract_many_words(&mut q, Some(b":"), ExtractFlags::CUNESCAPE | ExtractFlags::UNESCAPE_SEPARATORS, 2) {
                Ok(w) => w,
                Err(_) => return self.parse_error(key, value),
            };
            if got.is_empty() {
                continue;
            }
            // At most two colon-separated words per group.
            if q.is_some_and(|r| !r.is_empty()) {
                return self.parse_error(key, value);
            }
            let first = got.first().cloned().unwrap_or_default();
            let second = got.get(1).cloned().unwrap_or_default();
            pairs.push((first, second));
        }
        let mut options: [Option<Vec<u8>>; image_policy::PARTITION_DESIGNATOR_MAX] = Default::default();
        for (first, second) in &pairs {
            // Format is either 'root:foo' or 'foo' (root is implied).
            let (partition, mount_options): (&[u8], &[u8]) =
                if second.is_empty() { (b"root", first) } else { (first, second) };
            let Some(designator) = image_policy::designator_from_string(partition) else {
                self.warn(format!("Invalid partition name {}, ignoring", String::from_utf8_lossy(partition)));
                continue;
            };
            let resolved = match self.full(mount_options) {
                Ok(r) => r,
                Err(e) => {
                    self.warn(format!(
                        "Failed to resolve unit specifiers in {}, ignoring: {e}",
                        String::from_utf8_lossy(mount_options)
                    ));
                    continue;
                }
            };
            if let Some(slot) = options.get_mut(designator) {
                *slot = Some(resolved);
            }
        }
        self.unit.root_image_options = collect_mount_options(&options);
        Flow::Continue
    }

    /// `config_parse_mount_images()`: `MountImages=`, a space-separated list
    /// of `[-]source:destination[:partition:options…]` tuples. The source
    /// (whose leading `-` turns on `ignore_enoent`) and destination have
    /// their specifiers expanded and must be absolute and not below an API
    /// VFS other than `/dev`. A bad tuple, or a missing destination, skips
    /// that tuple. An empty assignment clears the list.
    // port: src/core/load-fragment.c config_parse_mount_images tested=settings_differential
    fn mount_images(&mut self, key: &str, value: &[u8]) -> Flow {
        if value.is_empty() {
            self.unit.mount_images.clear();
            return Flow::Continue;
        }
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
            let fields = match extract_many_words(&mut q, Some(b":"), ExtractFlags::CUNESCAPE | ExtractFlags::UNESCAPE_SEPARATORS, 2) {
                Ok(f) => f,
                Err(_) => {
                    self.warn(format!("Invalid syntax in {key}=, ignoring: {}", String::from_utf8_lossy(&tuple)));
                    break;
                }
            };
            if fields.is_empty() {
                continue;
            }
            let first = fields.first().map(Vec::as_slice).unwrap_or_default();
            let (ignore_enoent, s) =
                if first.first() == Some(&b'-') { (true, first.get(1..).unwrap_or_default()) } else { (false, first) };
            let sresolved = match self.path(s) {
                Ok(r) => r,
                Err(e) => {
                    self.unresolved(s, e);
                    continue;
                }
            };
            let Some(source) = self.simplify_path_dev_ok(&sresolved, key) else {
                continue;
            };
            let second = fields.get(1).map(Vec::as_slice).unwrap_or_default();
            if second.is_empty() {
                self.warn(format!("Missing destination in {key}, ignoring: {}", String::from_utf8_lossy(value)));
                continue;
            }
            let dresolved = match self.path(second) {
                Ok(r) => r,
                Err(e) => {
                    self.unresolved(second, e);
                    continue;
                }
            };
            let Some(destination) = self.simplify_path_dev_ok(&dresolved, key) else {
                continue;
            };
            let options = match self.image_options(&mut q) {
                Some(o) => o,
                None => return Flow::Continue,
            };
            self.unit.mount_images.push(ImageMount { source, destination, ignore_enoent, options });
        }
        Flow::Continue
    }

    /// `config_parse_extension_images()`: `ExtensionImages=`, a
    /// space-separated list of `[-]source[:partition:options…]` tuples.
    /// Like `MountImages=` but with no destination, and the source must not
    /// be below any API VFS (`/dev` included).
    // port: src/core/load-fragment.c config_parse_extension_images tested=settings_differential
    fn extension_images(&mut self, key: &str, value: &[u8]) -> Flow {
        if value.is_empty() {
            self.unit.extension_images.clear();
            return Flow::Continue;
        }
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
            let source_field = match extract_first_word(&mut q, Some(b":"), ExtractFlags::CUNESCAPE | ExtractFlags::UNESCAPE_SEPARATORS) {
                Ok(Some(w)) => w,
                Ok(None) => continue,
                Err(_) => {
                    self.warn(format!("Invalid syntax in {key}=, ignoring: {}", String::from_utf8_lossy(&tuple)));
                    break;
                }
            };
            let (ignore_enoent, s) = if source_field.first() == Some(&b'-') {
                (true, source_field.get(1..).unwrap_or_default())
            } else {
                (false, source_field.as_slice())
            };
            let sresolved = match self.path(s) {
                Ok(r) => r,
                Err(e) => {
                    self.unresolved(s, e);
                    continue;
                }
            };
            let Some(source) = self.simplify_path(&sresolved, key, false, true) else {
                continue;
            };
            let options = match self.image_options(&mut q) {
                Some(o) => o,
                None => return Flow::Continue,
            };
            self.unit.extension_images.push(ImageMount { source, destination: Vec::new(), ignore_enoent, options });
        }
        Flow::Continue
    }

    /// The `partition:options` loop shared by `MountImages=` and
    /// `ExtensionImages=`: reads the rest of a tuple (`q`) into a set of
    /// per-partition mount options. A lone word applies to the root
    /// partition; an unknown partition name is skipped; an extract failure
    /// aborts the whole setting (`None`). Options have their specifiers
    /// expanded.
    fn image_options(&mut self, q: &mut Option<&[u8]>) -> Option<Vec<(usize, Vec<u8>)>> {
        let mut options: [Option<Vec<u8>>; image_policy::PARTITION_DESIGNATOR_MAX] = Default::default();
        loop {
            let words = match extract_many_words(q, Some(b":"), ExtractFlags::CUNESCAPE | ExtractFlags::UNESCAPE_SEPARATORS, 2) {
                Ok(w) => w,
                Err(_) => {
                    self.warn(format!("Invalid syntax, ignoring: {}", String::from_utf8_lossy(q.unwrap_or_default())));
                    return None;
                }
            };
            if words.is_empty() {
                break;
            }
            if words.len() == 1 {
                // A single set of options, applying to the root partition.
                let single = words.first().map(Vec::as_slice).unwrap_or_default();
                match self.full(single) {
                    Ok(r) => {
                        if let Some(slot) = options.get_mut(image_policy::PARTITION_ROOT) {
                            *slot = Some(r);
                        }
                    }
                    Err(e) => {
                        self.unresolved(single, e);
                    }
                }
                break;
            }
            let partition = words.first().map(Vec::as_slice).unwrap_or_default();
            let mount_options = words.get(1).map(Vec::as_slice).unwrap_or_default();
            let Some(designator) = image_policy::designator_from_string(partition) else {
                self.warn(format!("Invalid partition name {}, ignoring", String::from_utf8_lossy(partition)));
                continue;
            };
            match self.full(mount_options) {
                Ok(r) => {
                    if let Some(slot) = options.get_mut(designator) {
                        *slot = Some(r);
                    }
                }
                Err(e) => {
                    self.unresolved(mount_options, e);
                }
            }
        }
        Some(collect_mount_options(&options))
    }

    /// `path_simplify_and_warn()` with `PATH_CHECK_ABSOLUTE |
    /// PATH_CHECK_NON_API_VFS_DEV_OK`: like [`simplify_path`] with
    /// `non_api_vfs`, but a path below `/dev/` is allowed.
    fn simplify_path_dev_ok(&mut self, p: &[u8], key: &str) -> Option<Vec<u8>> {
        match path::check_setting(p, false, false) {
            Ok(s) => {
                if path::below_api_vfs(&s) && path::startswith(&s, b"/dev").is_none() {
                    self.refused_path(&s, key, false, path::PathProblem::BelowApiVfs);
                    None
                } else {
                    Some(s)
                }
            }
            Err(problem) => {
                self.refused_path(p, key, false, problem);
                None
            }
        }
    }

    /// `config_parse_image_policy()`: `RootImagePolicy=`, `MountImagePolicy=`
    /// and `ExtensionImagePolicy=`. The policy string is parsed and stored in
    /// its canonical (simplified) rendered form, the way `systemctl show`
    /// prints it. A duplicate rule or a malformed expression is a fatal error
    /// that fails the unit. An empty assignment resets to the default.
    // port: src/shared/image-policy.c config_parse_image_policy tested=settings_differential
    fn image_policy(&mut self, key: &str, value: &[u8]) -> Flow {
        let prop: &'static str = match key {
            "RootImagePolicy" => "RootImagePolicy",
            "MountImagePolicy" => "MountImagePolicy",
            "ExtensionImagePolicy" => "ExtensionImagePolicy",
            _ => return Flow::Continue,
        };
        if value.is_empty() {
            self.unit.values.remove(prop);
            return Flow::Continue;
        }
        match image_policy::from_string(value) {
            Ok(policy) => self.set(prop, Value::Str(image_policy::to_string(Some(&policy)))),
            Err(errno) => {
                self.log(
                    Severity::Error,
                    format!("Invalid image policy in {key}=, refusing: {}", String::from_utf8_lossy(value)),
                );
                Flow::Stop(errno)
            }
        }
    }

    /// `config_parse_device_allow()`: one `DeviceAllow=` entry `path [rwm]`.
    /// The device path has its specifiers expanded; unless it is a
    /// `block-`/`char-` subsystem pattern it is then simplified, must be
    /// absolute and must be a valid device node path. The permission string
    /// is any mix of `r`, `w` and `m`; an empty one means all three
    /// (`cgroup_context_add_device_allow()`). An empty assignment clears the
    /// whole list.
    // port: src/core/load-fragment.c config_parse_device_allow tested=settings_differential
    fn device_allow(&mut self, value: &[u8]) -> Flow {
        if value.is_empty() {
            self.unit.device_allow.clear();
            return Flow::Continue;
        }
        let mut p = Some(value);
        let path = match extract_first_word(&mut p, None, ExtractFlags::UNQUOTE) {
            Ok(Some(w)) => w,
            // r <= 0: an extract failure or nothing extracted both warn.
            Ok(None) | Err(_) => {
                return self
                    .warn(format!("Failed to extract device path and rights from '{}', ignoring.", String::from_utf8_lossy(value)));
            }
        };
        let resolved = match self.path(&path) {
            Ok(r) => r,
            Err(e) => return self.unresolved(&path, e),
        };
        // A "block-"/"char-" subsystem pattern (a literal prefix, not a path
        // component) skips the path validation.
        let stored = if resolved.starts_with(b"block-") || resolved.starts_with(b"char-") {
            resolved
        } else {
            let Some(s) = self.simplify_path_any(&resolved, "DeviceAllow") else {
                return Flow::Continue;
            };
            if !valid_device_node_path(&s) {
                return self.warn(format!("Invalid device node path '{}', ignoring.", String::from_utf8_lossy(&s)));
            }
            s
        };
        let rest = p.unwrap_or_default();
        let permissions = if rest.is_empty() {
            0
        } else {
            match device_permissions_from_string(rest) {
                Some(bits) => bits,
                None => return self.warn(format!("Invalid device rights '{}', ignoring.", String::from_utf8_lossy(rest))),
            }
        };
        self.add_device_allow(stored, permissions);
        Flow::Continue
    }

    /// `cgroup_context_add_device_allow()`: append (upstream prepends, and
    /// [`Unit::show`] reverses the list to match); no permission bits means
    /// all three.
    fn add_device_allow(&mut self, dev: Vec<u8>, permissions: u8) {
        let permissions = if permissions == 0 { CGROUP_DEVICE_ALL } else { permissions };
        self.unit.device_allow.push((dev, permissions));
    }

    /// [`add_device_allow`] for a device given as a byte slice.
    fn patch_device_allow(&mut self, dev: &[u8], permissions: u8) {
        self.add_device_allow(dev.to_vec(), permissions);
    }

    /// `config_parse_io_device_weight()`: one `IODeviceWeight=` entry
    /// `path weight`. The path has its specifiers expanded, is simplified and
    /// must be absolute; the weight is `cg_weight_parse()` (1..=10000). An
    /// empty assignment clears the whole list.
    // port: src/core/load-fragment.c config_parse_io_device_weight tested=settings_differential
    fn io_device_weight(&mut self, key: &str, value: &[u8]) -> Flow {
        if value.is_empty() {
            self.unit.io_device_weights.clear();
            return Flow::Continue;
        }
        let mut p = Some(value);
        let path = match extract_first_word(&mut p, None, ExtractFlags::UNQUOTE) {
            Ok(Some(w)) => w,
            Err(_) => {
                return self
                    .warn(format!("Failed to extract device path and weight from '{}', ignoring.", String::from_utf8_lossy(value)));
            }
            Ok(None) => {
                return self.warn(format!("Invalid device path or weight specified in '{}', ignoring.", String::from_utf8_lossy(value)));
            }
        };
        let rest = p.unwrap_or_default();
        if rest.is_empty() {
            return self.warn(format!("Invalid device path or weight specified in '{}', ignoring.", String::from_utf8_lossy(value)));
        }
        let resolved = match self.path(&path) {
            Ok(r) => r,
            Err(e) => return self.unresolved(&path, e),
        };
        let Some(simplified) = self.simplify_path_any(&resolved, key) else {
            return Flow::Continue;
        };
        let weight = match context::cg_weight_parse(rest, false) {
            Ok(w) => w,
            Err(_) => return self.warn(format!("IO weight '{}' invalid, ignoring", String::from_utf8_lossy(rest))),
        };
        self.unit.io_device_weights.push((simplified, weight));
        Flow::Continue
    }

    /// `config_parse_io_device_latency()`: one `IODeviceLatencyTargetSec=`
    /// entry `path <time>`. The path has its specifiers expanded, is
    /// simplified and must be absolute; the time is `parse_sec()`. An empty
    /// assignment clears the whole list.
    // port: src/core/load-fragment.c config_parse_io_device_latency tested=settings_differential
    fn io_device_latency(&mut self, key: &str, value: &[u8]) -> Flow {
        if value.is_empty() {
            self.unit.io_device_latencies.clear();
            return Flow::Continue;
        }
        let mut p = Some(value);
        let path = match extract_first_word(&mut p, None, ExtractFlags::UNQUOTE) {
            Ok(Some(w)) => w,
            Err(_) => {
                return self
                    .warn(format!("Failed to extract device path and latency from '{}', ignoring.", String::from_utf8_lossy(value)));
            }
            Ok(None) => {
                return self.warn(format!("Invalid device path or latency specified in '{}', ignoring.", String::from_utf8_lossy(value)));
            }
        };
        let rest = p.unwrap_or_default();
        if rest.is_empty() {
            return self.warn(format!("Invalid device path or latency specified in '{}', ignoring.", String::from_utf8_lossy(value)));
        }
        let resolved = match self.path(&path) {
            Ok(r) => r,
            Err(e) => return self.unresolved(&path, e),
        };
        let Some(simplified) = self.simplify_path_any(&resolved, key) else {
            return Flow::Continue;
        };
        let usec = match parse::parse_sec(rest) {
            Ok(u) => u,
            Err(_) => return self.warn(format!("Failed to parse timer value, ignoring: {}", String::from_utf8_lossy(rest))),
        };
        self.unit.io_device_latencies.push((simplified, usec));
        Flow::Continue
    }

    /// `config_parse_io_limit()`: one entry of `IOReadBandwidthMax=`,
    /// `IOWriteBandwidthMax=`, `IOReadIOPSMax=` or `IOWriteIOPSMax=`,
    /// `path <value>`. The path has its specifiers expanded, is simplified
    /// and must be absolute; the value is `infinity` or `parse_size()` with
    /// base 1000 and must be positive. The four keys share one list keyed by
    /// path (`path_equal`); a new path starts an entry whose four limits are
    /// all `u64::MAX`. An empty assignment resets this key's limit in every
    /// existing entry.
    // port: src/core/load-fragment.c config_parse_io_limit tested=settings_differential
    fn io_limit(&mut self, key: &str, value: &[u8]) -> Flow {
        // cgroup_io_limit_type_from_string(lvalue) cannot fail: the table
        // only routes the four keys here.
        let Some(ty) = io_limit_type(key) else {
            return Flow::Continue;
        };
        if value.is_empty() {
            for (_, limits) in &mut self.unit.io_device_limits {
                if let Some(slot) = limits.get_mut(ty) {
                    *slot = u64::MAX;
                }
            }
            return Flow::Continue;
        }
        let mut p = Some(value);
        let path = match extract_first_word(&mut p, None, ExtractFlags::UNQUOTE) {
            Ok(Some(w)) => w,
            Err(_) => {
                return self
                    .warn(format!("Failed to extract device node and bandwidth from '{}', ignoring.", String::from_utf8_lossy(value)));
            }
            Ok(None) => {
                return self.warn(format!("Invalid device node or bandwidth specified in '{}', ignoring.", String::from_utf8_lossy(value)));
            }
        };
        let rest = p.unwrap_or_default();
        if rest.is_empty() {
            return self.warn(format!("Invalid device node or bandwidth specified in '{}', ignoring.", String::from_utf8_lossy(value)));
        }
        let resolved = match self.path(&path) {
            Ok(r) => r,
            Err(e) => return self.unresolved(&path, e),
        };
        let Some(simplified) = self.simplify_path_any(&resolved, key) else {
            return Flow::Continue;
        };
        let num = if rest == b"infinity" {
            u64::MAX
        } else {
            match parse::parse_size(rest, false) {
                Ok(n) if n > 0 => n,
                _ => return self.warn(format!("Invalid IO limit '{}', ignoring.", String::from_utf8_lossy(rest))),
            }
        };
        match self.unit.io_device_limits.iter_mut().find(|(pth, _)| path::equal(pth, &simplified)) {
            Some((_, limits)) => {
                if let Some(slot) = limits.get_mut(ty) {
                    *slot = num;
                }
            }
            None => {
                let mut limits = [u64::MAX; 4];
                if let Some(slot) = limits.get_mut(ty) {
                    *slot = num;
                }
                self.unit.io_device_limits.push((simplified, limits));
            }
        }
        Flow::Continue
    }

    /// `config_parse_nsec()`: a nanosecond count (`TimerSlackNSec=`). A parse
    /// failure warns and leaves the value as it was. `TimerSlackNSec`'s own
    /// getter (`exec_context_get_timer_slack_nsec()`) reads the manager's
    /// `prctl(PR_GET_TIMERSLACK)` when the stored value is `NSEC_INFINITY`,
    /// so an `infinity` here is kept as "unset" rather than shown.
    // port: src/shared/conf-parser.c config_parse_nsec tested=settings_differential
    fn nsec(&mut self, key: &'static str, value: &[u8]) -> Flow {
        match parse::parse_nsec(value) {
            Ok(parse::NSEC_INFINITY) => {
                self.unit.values.remove(key);
                Flow::Continue
            }
            Ok(n) => self.set(key, Value::U64(n)),
            Err(_) => self.parse_error(key, value),
        }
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
        let table: Vec<&[u8]> = words.iter().map(|w| w.as_bytes()).collect();
        let yes = boolean.and_then(|yes| words.iter().position(|w| *w == yes));
        match context::lookup_with_boolean(&table, yes, value).and_then(|i| words.get(i)) {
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
            if !env::assignment_is_valid(&resolved) {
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

    /// The list of strings `key` has now, to be set again.
    fn take_strv(&mut self, key: &str) -> Vec<Vec<u8>> {
        match self.unit.values.remove(key) {
            Some(Value::Strv(l)) => l,
            _ => Vec::new(),
        }
    }

    /// `PassEnvironment=` and, with `assignments`, `UnsetEnvironment=`: see
    /// [`env::names_parse`].
    fn environment_names(&mut self, key: &'static str, assignments: bool, value: &[u8]) -> Flow {
        if value.is_empty() {
            return self.set(key, Value::Strv(Vec::new()));
        }
        let before = self.take_strv(key);
        let names = env::names_parse(before, value, assignments, self.scope, &self.facts);
        for c in names.complaints {
            match c {
                env::Complaint::Unreadable => {
                    self.warn(format!("Trailing garbage in {key}, ignoring: {}", String::from_utf8_lossy(value)))
                }
                env::Complaint::Unresolved { word, error } => self.unresolved(&word, error),
                env::Complaint::Invalid(k) => {
                    self.warn(format!("Invalid environment name for {key}, ignoring: {}", String::from_utf8_lossy(&k)))
                }
            };
        }
        self.set(key, Value::Strv(names.list))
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

    /// What `slice_load_root_slice()` and `slice_load_system_slice()` give
    /// the two slices that are always there before their files are read.
    /// The files can change it; only a mask has no effect. Whether the
    /// unit is one of the two.
    // port: src/core/slice.c slice_load_root_slice tested=settings_differential
    // port: src/core/slice.c slice_load_system_slice tested=settings_differential
    fn perpetual_slice(&mut self) -> bool {
        let description = match self.unit.name.as_slice() {
            b"-.slice" => "Root Slice",
            b"system.slice" if self.scope == Scope::System => "System Slice",
            _ => return false,
        };
        self.unit.values.insert("DefaultDependencies", Value::Bool(false));
        self.unit.values.insert("Description", str_value(description));
        self.unit.values.insert("Documentation", Value::Strv(vec![b"man:systemd.special(7)".to_vec()]));
        true
    }

    /// The error of `unit_add_oomd_dependencies()`: a unit that systemd-oomd
    /// may kill fails to load on a host whose control group controllers
    /// cannot be read. The dependency on systemd-oomd.service that it adds
    /// elsewhere is left out, as all are that no file asks for.
    // port: src/core/unit.c unit_add_oomd_dependencies partial
    fn oomd_error(&self) -> Option<i32> {
        let kill = |p: &str| self.get_str(p) == b"kill";
        let rules = matches!(self.unit.values.get("OOMRules"), Some(Value::Strv(l)) if !l.is_empty());
        let default_dependencies = !matches!(self.unit.values.get("DefaultDependencies"), Some(Value::Bool(false)));
        if !default_dependencies || !(kill("ManagedOOMSwap") || kill("ManagedOOMMemoryPressure") || rules) {
            return None;
        }
        memory_controller().err()
    }

    /// `config_parse_managed_oom_rules()`: `OOMRules=`, added to what is
    /// there without duplicates.
    // port: src/core/load-fragment.c config_parse_managed_oom_rules tested=settings_differential
    fn oom_rules(&mut self, key: &'static str, value: &[u8]) -> Flow {
        if value.is_empty() {
            return self.set(key, Value::Strv(Vec::new()));
        }
        let Ok(OomRules { rules, refused }) = context::oom_rules_parse(value) else {
            return self.parse_error(key, value);
        };
        for word in refused {
            self.warn(format!("Invalid rule name in {key}=, ignoring: {}", String::from_utf8_lossy(&word)));
        }
        let mut list = match self.unit.values.remove(key) {
            Some(Value::Strv(l)) => l,
            _ => Vec::new(),
        };
        for rule in rules {
            if !list.contains(&rule) {
                list.push(rule);
            }
        }
        self.set(key, Value::Strv(list))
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
        let Ok(ParsedCpuSet { set, refused }) = cpu_set::parse_cpu_set(&k) else {
            return (self.parse_error(key, &k), false);
        };
        for (word, problem) in refused {
            let word = String::from_utf8_lossy(&word);
            self.warn(match problem {
                Problem::Syntax => format!("Failed to parse CPU range, ignoring assignment: {word}"),
                Problem::Backwards(lower, upper) => format!("Invalid CPU range ({lower} > {upper}), ignoring assignment: {word}"),
                Problem::TooLarge => format!("Failed to set CPU(s), ignoring assignment: {word}"),
            });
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

    /// `ExecSearchPath=`: see [`env::search_path_parse`].
    fn colon_separated_paths(&mut self, key: &'static str, value: &[u8]) -> Flow {
        if value.is_empty() {
            return self.set(key, Value::Strv(Vec::new()));
        }
        let before = self.take_strv(key);
        let paths = env::search_path_parse(before, value, self.scope, &self.facts);
        match paths.stop {
            None => {}
            Some(env::Stop::Unreadable) => {
                self.warn(format!("Failed to extract first word, ignoring: {}", String::from_utf8_lossy(value)));
            }
            Some(env::Stop::Unresolved { word, error }) => {
                self.unresolved(&word, error);
            }
            Some(env::Stop::Refused { path, problem }) => self.refused_path(&path, key, false, problem),
        }
        self.set(key, Value::Strv(paths.list))
    }

    /// `config_parse_log_namespace()`
    // port: src/core/load-fragment.c config_parse_log_namespace tested=settings_differential
    fn log_namespace(&mut self, value: &[u8]) -> Flow {
        if value.is_empty() {
            return self.set("LogNamespace", Value::Str(Vec::new()));
        }
        let k = match self.printf(value, command::NAME_MAX, Table::UnitFull) {
            Ok(k) => k,
            Err(e) => return self.unresolved(value, e),
        };
        if !context::log_namespace_name_valid(&k) {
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
        let current = self.refresh_on_reload_set.then_some(self.refresh_on_reload_flags);
        let Some(flags) = context::refresh_on_reload_parse(current, value) else {
            return self.parse_error(key, value.strip_prefix(b"~").unwrap_or(value));
        };
        self.refresh_on_reload_flags = flags;
        self.refresh_on_reload_set = true;
        // A unit that fails to load shows the flags as they were read.
        self.set("RefreshOnReload", Value::Strv(context::refresh_on_reload_to_strv(self.refresh_on_reload_flags)))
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
        // strstr(lvalue, "User"): User= and SocketUser=, not the Group= keys.
        if prop.contains("User") && k == b"nobody" {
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
    // port: src/shared/conf-parser.c config_parse_int tested=settings_differential
    // port: src/shared/conf-parser.c config_parse_long tested=settings_differential
    // port: src/shared/conf-parser.c config_parse_iec_size tested=settings_differential
    // port: src/shared/conf-parser.c config_parse_iec_size_long tested=settings_differential
    // port: src/core/load-fragment.c config_parse_exit_status tested=settings_differential
    // port: src/shared/conf-parser.c config_parse_mode tested=settings_differential
    // port: src/shared/conf-parser.c config_parse_signal tested=settings_differential
    // port: src/core/load-fragment.c config_parse_kill_mode tested=settings_differential
    // port: src/core/load-fragment.c config_parse_exec_nice tested=settings_differential
    // port: src/core/load-fragment.c config_parse_exec_oom_score_adjust tested=settings_differential
    // port: src/core/load-fragment.c config_parse_exec_io_class tested=settings_differential
    // port: src/core/load-fragment.c config_parse_exec_io_priority tested=settings_differential
    // port: src/core/load-fragment.c config_parse_obsolete_unit_deps tested=settings_differential
    // The value of config_parse_tty_size() is not shown by anything, so
    // only whether it is taken is compared.
    // port: src/core/load-fragment.c config_parse_tty_size
    // port: src/core/load-fragment.c config_parse_cg_cpu_weight tested=settings_differential
    // port: src/core/load-fragment.c config_parse_cg_weight tested=settings_differential
    // port: src/shared/conf-parser.c config_parse_sec_def_infinity tested=settings_differential
    // port: src/core/load-fragment.c config_parse_managed_oom_mem_pressure_limit tested=settings_differential
    // port: src/core/load-fragment.c config_parse_managed_oom_mem_pressure_duration_sec tested=settings_differential
    // port: src/core/load-fragment.c config_parse_cpuset_partition tested=settings_differential
    // port: src/core/load-fragment.c config_parse_numa_policy tested=settings_differential
    // port: src/core/load-fragment.c config_parse_exec_cpu_sched_prio tested=settings_differential
    // port: src/core/load-fragment.c config_parse_exec_secure_bits tested=settings_differential
    // port: src/core/load-fragment.c config_parse_exec_mount_propagation_flag tested=settings_differential
    // port: src/core/load-fragment.c config_parse_exec_coredump_filter tested=settings_differential
    // port: src/core/load-fragment.c config_parse_exec_quota tested=settings_differential
    // port: src/core/load-fragment.c config_parse_delegate_subgroup tested=settings_differential
    // port: src/core/load-fragment.c config_parse_concurrency_max tested=settings_differential
    // port: src/core/load-fragment.c config_parse_managed_oom_mode tested=settings_differential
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
            "config_parse_mount_node" => self.mount_node(key, value),
            "config_parse_swap_priority" => self.swap_priority(value),
            "config_parse_path_spec" => self.path_spec(key, value),
            "config_parse_tags" => self.tags(value),
            "config_parse_exec_smack_process_label" => self.smack_process_label(value),
            "config_parse_log_extra_fields" => self.log_extra_fields(value),
            "config_parse_bind_paths" => self.bind_paths(key, value),
            "config_parse_device_allow" => self.device_allow(value),
            "config_parse_io_device_weight" => self.io_device_weight(key, value),
            "config_parse_io_device_latency" => self.io_device_latency(key, value),
            "config_parse_io_limit" => self.io_limit(key, value),
            "config_parse_set_credential" => self.set_credential(item.ltype != "0", value),
            "config_parse_exec_input_text" => self.exec_input_text(value),
            "config_parse_exec_input_data" => self.exec_input_data(value),
            "config_parse_temporary_filesystems" => self.temporary_filesystems(value),
            "config_parse_exec_root_hash" => self.root_hash(value),
            "config_parse_exec_root_hash_sig" => self.root_hash_sig(value),
            "config_parse_root_image_options" => self.root_image_options(key, value),
            "config_parse_mount_images" => self.mount_images(key, value),
            "config_parse_extension_images" => self.extension_images(key, value),
            "config_parse_image_policy" => self.image_policy(key, value),
            "config_parse_luo_sessions" => self.luo_sessions(value),
            "config_parse_open_file" => self.open_file(key, value),
            "config_parse_nsec" => self.nsec(key, value),
            "config_parse_timer" => self.timer(item.ltype, value),
            "config_parse_socket_listen" => self.socket_listen(item.ltype, key, value),
            "config_parse_unit_path_strv_printf" => self.socket_symlinks(key, value),
            "config_parse_fdname" => self.fdname(value),
            "config_parse_socket_service" => self.socket_service(value),
            "config_parse_socket_protocol" => self.socket_protocol(key, value),
            "config_parse_socket_bind" => self.socket_bind(key, value),
            "config_parse_in_addr_prefixes" => self.in_addr_prefixes(key, value),
            "config_parse_cgroup_socket_bind" => self.cgroup_socket_bind(key, value),
            "config_parse_restrict_network_interfaces" => self.restrict_network_interfaces(value),
            "config_parse_bind_network_interface" => self.bind_network_interface(value),
            "config_parse_bpf_foreign_program" => self.bpf_foreign_program(value),
            "config_parse_ip_filter_bpf_progs" => self.ip_filter_bpf_progs(key, value),
            "config_parse_io_uring_filter" => self.io_uring_filter(value),
            "config_parse_socket_bindtodevice" => self.socket_bindtodevice(value),
            "config_parse_ip_tos" => self.ip_tos(key, value),
            "config_parse_socket_timestamping" => self.socket_timestamping(key, value),
            "config_parse_socket_defer_trigger" => self.socket_defer_trigger(key, value),
            "config_parse_xattr" => self.xattr(key, value),
            "config_parse_int" => match atoi(value) {
                Ok(i) => self.set(key, Value::I32(i)),
                Err(_) => self.parse_error(key, value),
            },
            "config_parse_long" => match atol(value) {
                Ok(i) => self.set(key, Value::I64(i)),
                Err(_) => self.parse_error(key, value),
            },
            "config_parse_iec_size" => match parse::parse_size(value, true) {
                Ok(v) => self.set(key, Value::U64(v)),
                Err(_) => self.parse_error(key, value),
            },
            "config_parse_iec_size_long" => match parse::parse_size(value, true) {
                // config_parse_iec_size_long caps at LONG_MAX (i64::MAX).
                Ok(v) if v <= i64::MAX as u64 => self.set(key, Value::I64(v as i64)),
                _ => self.parse_error(key, value),
            },
            "config_parse_string" => self.plain_string(key, value),
            "config_parse_trigger_unit" => self.trigger_unit(value),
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
            "config_parse_concurrency_max" => match context::concurrency_max_parse(value) {
                Ok(u) => self.set(key, Value::U32(u)),
                Err(_) => self.parse_error(key, value),
            },
            "config_parse_unsigned" => match atou(value, u64::from(u32::MAX)) {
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
                } else if context::personality_is_known(value) {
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
            "config_parse_disable_controllers" => self.disable_controllers(value),
            "config_parse_unit_slice" => self.unit_slice(value),
            "config_parse_capability_set" => self.capability_set(key, value),
            "config_parse_namespace_flags" => self.namespace_flags(key, value),
            "config_parse_address_families" => self.address_families(value),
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
                match context::cg_weight_parse(value, item.parser == "config_parse_cg_cpu_weight") {
                    Ok(w) => self.set(key, Value::U64(w)),
                    Err(_) => self.parse_error(key, value),
                }
            }
            "config_parse_cpu_quota" => self.cpu_quota(value),
            "config_parse_sec_def_infinity" => {
                match parse::parse_sec_def_infinity(value) {
                    Ok(u) => self.set(sec_property(key), Value::Usec(u)),
                    Err(_) => self.parse_error(key, value),
                }
            }
            "config_parse_managed_oom_mem_pressure_limit" => {
                if value.is_empty() {
                    return self.set(key, Value::U32(0));
                }
                match percent::parse_permyriad(value) {
                    Ok(r) => self.set(key, Value::U32(percent::scale_from_permyriad(r))),
                    Err(_) => self.parse_error(key, value),
                }
            }
            "config_parse_managed_oom_mem_pressure_duration_sec" => {
                match context::managed_oom_duration_parse(value) {
                    Ok(u) => self.set("ManagedOOMMemoryPressureDurationUSec", Value::Usec(u)),
                    Err(Refused::Range) => self.warn(format!(
                        "{key}= must be at least 1s and less than infinity, ignoring: {}",
                        String::from_utf8_lossy(value)
                    )),
                    Err(Refused::Syntax) => self.parse_error(key, value),
                }
            }
            "config_parse_managed_oom_mode" => {
                if value.is_empty() {
                    return self.set(key, str_value("auto"));
                }
                self.enumeration(key, key, &["auto", "kill"], None, value)
            }
            "config_parse_managed_oom_rules" => self.oom_rules(key, value),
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
            "config_parse_exec_cpu_sched_prio" => match context::sched_priority_parse(value) {
                Ok(i) => self.set(key, Value::I32(i)),
                Err(Refused::Range) => self.warn(format!(
                    "CPU scheduling priority is out of range, ignoring: {}",
                    String::from_utf8_lossy(value)
                )),
                Err(Refused::Syntax) => self.parse_error(key, value),
            },
            "config_parse_exec_secure_bits" => {
                let bits = context::secure_bits_from_string(value);
                self.set(key, Value::I32(bits))
            }
            "config_parse_exec_mount_propagation_flag" => {
                if !context::mount_propagation_flag_is_valid(value) {
                    return self.parse_error(key, value);
                }
                self.set(key, Value::Str(value.to_vec()))
            }
            "config_parse_exec_coredump_filter" => {
                if value.is_empty() {
                    self.unit.values.remove(key);
                    return Flow::Continue;
                }
                match context::coredump_filter_mask_from_string(value) {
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
            "config_parse_exec_quota" => match context::exec_quota_parse(value) {
                Ok(ExecQuota::Off) => {
                    self.unit.values.remove(key);
                    Flow::Continue
                }
                Ok(ExecQuota::Scale(scale)) => self.set(key, Value::U32(scale)),
                Ok(ExecQuota::Size(bytes)) => self.set(key, Value::U64(bytes)),
                Err(_) => self.parse_error(key, value),
            },
            "config_parse_delegate_subgroup" => {
                if value.is_empty() {
                    self.unit.values.remove(key);
                    return Flow::Continue;
                }
                if crate::cgroup::needs_escape(value) {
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
        let v = if key == "SyslogFacility" {
            context::log_facility_from_string(value).map(|f| context::set_syslog_facility(current, f))
        } else {
            context::log_level_from_string(value).map(|l| context::set_syslog_level(current, l))
        };
        match v {
            Some(v) => self.set(prop, Value::I32(v)),
            None => self.parse_error(key, value),
        }
    }

    /// `config_parse_cpu_quota()`
    // port: src/core/load-fragment.c config_parse_cpu_quota tested=settings_differential
    fn cpu_quota(&mut self, value: &[u8]) -> Flow {
        if value.is_empty() {
            return self.set("CPUQuotaPerSecUSec", Value::Usec(USEC_INFINITY));
        }
        match context::cpu_quota_parse(value) {
            Some(quota) => self.set("CPUQuotaPerSecUSec", Value::Usec(quota)),
            None => self.warn(format!("Invalid CPU quota '{}', ignoring.", String::from_utf8_lossy(value))),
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
        let Some(policy) = context::sched_policy_from_string(value) else {
            return self.parse_error(key, value);
        };
        // Whether the kernel has SCHED_EXT is told by its version.
        let release = std::fs::read("/proc/sys/kernel/osrelease").unwrap_or_default();
        let range = context::sched_priority_range(policy, &release);
        if range.is_none() {
            self.log(Severity::Warning, format!("Unsupported CPU scheduling policy: {}", String::from_utf8_lossy(value)));
        }
        let priority = match self.unit.values.get("CPUSchedulingPriority") {
            Some(Value::I32(p)) => *p,
            _ => 0,
        };
        self.unit.values.insert("CPUSchedulingPriority", Value::I32(context::clamp_priority(priority, range)));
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
            let bytes = match percent::parse_permyriad(value) {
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
        if let Ok(r) = percent::parse_permyriad(value) {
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
            let h = match self.printf(rest, parse::HOST_NAME_MAX, Table::UnitFull) {
                Ok(h) => h,
                Err(e) => return self.unresolved(rest, e),
            };
            if !parse::hostname_is_valid(&h) {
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
        if value.is_empty() {
            return self.set("Delegate", Value::Bool(true));
        }
        if let Some(b) = parse::parse_boolean(value) {
            return self.set("Delegate", Value::Bool(b));
        }
        let mut p = Some(value);
        while let Some(word) = self.word(&mut p, ExtractFlags::UNQUOTE, value) {
            if !CGROUP_CONTROLLERS.iter().any(|c| c.as_bytes() == word) {
                self.warn(format!("Invalid controller name '{}', ignoring", String::from_utf8_lossy(&word)));
            }
        }
        // A list that cannot be read to its end changes nothing.
        if p.is_some() {
            return Flow::Continue;
        }
        self.set("Delegate", Value::Bool(true))
    }

    /// `config_parse_address_families()` and `parse_address_families_full()`:
    /// `RestrictAddressFamilies=` is a list of address-family names, with an
    /// optional leading `~` that makes it a deny list. `af_from_name()`
    /// resolves each name (case-insensitively, with or without the `AF_`
    /// prefix); an unknown one warns and is skipped. An empty assignment
    /// resets the list (`allow_list` false); the word `none` resets it to an
    /// empty allow list. An assignment of the other list type removes the
    /// named families rather than adding them. A trailing extraction error
    /// (unbalanced quoting) warns and leaves the previous list untouched,
    /// since upstream only commits the new set once the whole line parsed.
    ///
    /// The state is kept in two values: `RestrictAddressFamilies`, the
    /// sorted canonical family names (present, possibly empty, exactly when
    /// upstream's set is allocated — i.e. non-NULL), and
    /// `RestrictAddressFamiliesAllowList`, the `allow_list` flag.
    /// `property_get_address_families()`/`exec_context_get_address_families()`
    /// sort the names; `systemctl show` prints the line only when the flag
    /// is set or the set is non-empty, with a `~` for a deny list.
    // port: src/core/load-fragment.c config_parse_address_families tested=settings_differential
    // port: src/shared/parse-helpers.c parse_address_families_full tested=settings_differential
    fn address_families(&mut self, value: &[u8]) -> Flow {
        const KEY: &str = "RestrictAddressFamilies";
        const ALLOW: &str = "RestrictAddressFamiliesAllowList";
        // isempty(rvalue): reset the list, allow_list false.
        if value.is_empty() {
            self.unit.values.remove(KEY);
            self.unit.values.remove(ALLOW);
            return Flow::Continue;
        }
        // streq(rvalue, "none"): empty allow list (set freed to NULL).
        if value == b"none" {
            self.unit.values.remove(KEY);
            self.unit.values.insert(ALLOW, Value::Bool(true));
            return Flow::Continue;
        }
        // A leading '~' selects the deny list.
        let (invert, rest) = match value.split_first() {
            Some((b'~', tail)) => (true, tail),
            _ => (false, value),
        };
        // `*families` is allocated once the key is present (even if empty).
        let allocated = self.unit.values.contains_key(KEY);
        let (mut families, allow_list) = if allocated {
            let set = match self.unit.values.get(KEY) {
                Some(Value::Strv(l)) => l.clone(),
                _ => Vec::new(),
            };
            (set, matches!(self.unit.values.get(ALLOW), Some(Value::Bool(true))))
        } else {
            // set_new(): a fresh list, allow_list = !invert.
            (Vec::new(), !invert)
        };
        let mut p = Some(rest);
        loop {
            match extract_first_word(&mut p, Some(b" \t\n\r,"), ExtractFlags::UNQUOTE) {
                Ok(Some(word)) => {
                    let Some(canonical) = af_from_name(&word) else {
                        self.warn(format!("Failed to parse address family, ignoring: {}", String::from_utf8_lossy(&word)));
                        continue;
                    };
                    let name = canonical.as_bytes().to_vec();
                    // invert != allow_list: add to the list, else remove.
                    if invert != allow_list {
                        if let Err(at) = families.binary_search(&name) {
                            families.insert(at, name);
                        }
                    } else if let Ok(at) = families.binary_search(&name) {
                        families.remove(at);
                    }
                }
                Ok(None) => break,
                // extract_first_word() < 0: upstream returns the error without
                // committing, so warn and keep the previous list as-is.
                Err(_) => {
                    return self.warn(format!(
                        "Failed to parse {KEY}={}, ignoring: Invalid argument",
                        String::from_utf8_lossy(value)
                    ));
                }
            }
        }
        // set_free_and_replace(): the set is now allocated (non-NULL).
        self.unit.values.insert(KEY, Value::Strv(families));
        self.set(ALLOW, Value::Bool(allow_list))
    }

    /// `config_parse_disable_controllers()`: a space-separated list of
    /// control group controller names, accumulated into a mask. An empty
    /// assignment makes every controller eligible again (clears the mask);
    /// a non-empty one with no recognized controller is ignored with a
    /// warning and leaves the mask untouched (`cg_mask_from_string()`
    /// skips unknown names). `systemctl show` renders the mask as the
    /// controller names in control-group-controller order
    /// (`property_get_cgroup_mask()`).
    // port: src/core/load-fragment.c config_parse_disable_controllers tested=settings_differential
    fn disable_controllers(&mut self, value: &[u8]) -> Flow {
        // 1. Empty: all controllers eligible again.
        if value.is_empty() {
            self.unit.values.remove("DisableControllers");
            return Flow::Continue;
        }
        // cg_mask_from_string(): extract_first_word(separators=NULL, flags=0),
        // mapping each known controller name to its mask bit, skipping the
        // rest.
        let controller_bit = |name: &[u8]| CGROUP_CONTROLLERS.iter().position(|c| c.as_bytes() == name).map(|i| 1u16 << i);
        let mut mask: u16 = 0;
        let mut p = Some(value);
        loop {
            match extract_first_word(&mut p, None, ExtractFlags::NONE) {
                Ok(Some(word)) => {
                    if let Some(bit) = controller_bit(&word) {
                        mask |= bit;
                    }
                }
                Ok(None) => break,
                // extract_first_word() < 0: cg_mask_from_string() returns it.
                Err(_) => {
                    return self
                        .warn(format!("Invalid cgroup string: {}, ignoring", String::from_utf8_lossy(value)));
                }
            }
        }
        // r == 0 but disabled_mask <= 0: nothing recognized.
        if mask == 0 {
            return self.warn(format!("Invalid cgroup string: {}, ignoring", String::from_utf8_lossy(value)));
        }
        // c->disable_controllers |= disabled_mask: union with what is there.
        if let Some(Value::Strv(cur)) = self.unit.values.get("DisableControllers") {
            for name in cur {
                if let Some(bit) = controller_bit(name) {
                    mask |= bit;
                }
            }
        }
        // property_get_cgroup_mask() renders the names in controller order.
        let list: Vec<Vec<u8>> = CGROUP_CONTROLLERS
            .iter()
            .enumerate()
            .filter(|(i, _)| mask & (1u16 << i) != 0)
            .map(|(_, c)| c.as_bytes().to_vec())
            .collect();
        self.set("DisableControllers", Value::Strv(list))
    }

    /// `config_parse_unit_slice()`: the slice unit the unit belongs to.
    /// The value is specifier-expanded (`unit_name_printf()`), then loaded
    /// (`manager_load_unit()`) and assigned (`unit_set_slice()`). The
    /// assignment succeeds only for a non-slice unit given a loadable slice
    /// name; a slice unit (its parent is derived from its name), a
    /// non-slice target or an unloadable name are each refused with a
    /// warning and leave the slice unchanged, as upstream logs and ignores.
    /// The slice is stored here, when it is assigned (`unit_set_slice()`
    /// runs during parsing), so it survives a later load failure; the
    /// default, when nothing is assigned, is [`Loader::set_default_slice`]
    /// (`unit_set_default_slice()`, run later in `service_add_extras()`).
    // port: src/core/load-fragment.c config_parse_unit_slice tested=settings_differential
    fn unit_slice(&mut self, value: &[u8]) -> Flow {
        // unit_name_printf()
        let k = match self.printf(value, specifier::UNIT_NAME_MAX, Table::UnitName) {
            Ok(k) => k,
            Err(e) => return self.unresolved(value, e),
        };
        // unit_set_slice(): slices derive their parent from their own name,
        // so Slice= in a [Slice] unit is always refused (-EINVAL).
        if self.unit.name.ends_with(b".slice") {
            return self.warn(format!(
                "Failed to assign slice {}, ignoring: Invalid argument",
                String::from_utf8_lossy(&k)
            ));
        }
        // manager_load_unit() refuses a name that is not a loadable unit;
        // unit_set_slice() then refuses one whose type is not a slice. Both
        // are logged and ignored, leaving the slice (and so the default)
        // in place.
        if !(k.ends_with(b".slice") && name::is_valid_bytes(&k, name::NameFlags::PLAIN)) {
            return self.warn(format!("Failed to load slice unit {}, ignoring", String::from_utf8_lossy(&k)));
        }
        // unit_set_slice() takes effect now, before service_add_extras(), so
        // an assigned slice shows even when the unit later fails to load.
        self.unit.values.insert("Slice", Value::Str(k));
        Flow::Continue
    }

    /// `unit_set_default_slice()`: the slice a non-slice unit with a control
    /// group context falls into when no `Slice=` is assigned. Instanced
    /// units go into a per-template slice, a user manager's app units into a
    /// per-app slice, everything else into `system.slice` (`app.slice` for a
    /// user manager). The root and extrinsic cases do not arise for the unit
    /// types this port covers.
    // port: src/core/unit.c unit_set_default_slice partial
    fn default_slice(&self) -> Vec<u8> {
        // MANAGER_IS_USER: the app ID naming scheme comes first.
        if self.scope != Scope::System {
            if let Some(app) = unit_name_to_app_id(&self.unit.name) {
                return [b"app-".to_vec(), escape::escape(&app), b".slice".to_vec()].concat();
            }
        }
        // u->instance: a per-template slice, the prefix escaped again so a
        // "-" in it does not read as a slice separator.
        if let Some(parts) = resolve::parse(&self.unit.name) {
            if parts.is_instance() {
                let prefix = self.unit.name.get(..parts.prefix_len()).unwrap_or_default();
                let escaped = escape::escape(prefix);
                let lead: &[u8] = if self.scope == Scope::System { b"system-" } else { b"app-" };
                return [lead.to_vec(), escaped, b".slice".to_vec()].concat();
            }
        }
        // SPECIAL_SYSTEM_SLICE / SPECIAL_APP_SLICE.
        if self.scope == Scope::System {
            b"system.slice".to_vec()
        } else {
            b"app.slice".to_vec()
        }
    }

    /// Stores the unit's slice as `systemctl show` renders it
    /// (`property_get_slice()` over `unit_slice_name()`): the one `Slice=`
    /// assigned, or else the default from [`Loader::default_slice`]. Run
    /// for a non-slice unit with a control group context once its fragment
    /// and drop-ins have been read (`service_add_extras()` and its kin),
    /// the point at which `unit_set_default_slice()` runs.
    fn set_default_slice(&mut self) {
        // unit_set_default_slice() leaves an already-assigned slice alone.
        if self.unit.values.contains_key("Slice") {
            return;
        }
        let v = self.default_slice();
        self.unit.values.insert("Slice", Value::Str(v));
    }

    /// Stores a slice unit's parent slice (`slice_add_parent_slice()` over
    /// `slice_build_parent_slice()`), which `systemctl show` renders as
    /// `Slice=`. The root slice has none, and so shows nothing.
    // port: src/core/slice.c slice_add_parent_slice partial
    fn set_slice_parent(&mut self) {
        if let Ok(Some(parent)) = name::slice_build_parent_bytes(&self.unit.name) {
            self.unit.values.insert("Slice", Value::Str(parent));
        }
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

    /// `config_parse_set_credential()`: `SetCredential=` (`encrypted` false)
    /// and `SetCredentialEncrypted=` (true), each `id:value`. The id is
    /// specifier-expanded (`unit_cred_printf()`) and validated by
    /// `credential_name_valid()`. For `SetCredential=` the value is
    /// C-unescaped (with `UNESCAPE_ACCEPT_NUL`) and stored as raw bytes; for
    /// `SetCredentialEncrypted=` it is Base64 text, which only has to decode.
    /// The decoded bytes are not kept: `systemctl show` does not print these
    /// properties, so the only thing they move is `Type=` (via
    /// `exec_context_has_credentials()`). An empty assignment clears the list;
    /// a later entry with an id already present replaces it (last wins).
    // port: src/core/load-fragment.c config_parse_set_credential tested=settings_differential
    fn set_credential(&mut self, encrypted: bool, value: &[u8]) -> Flow {
        if value.is_empty() {
            // Empty assignment resets the list.
            self.unit.set_credentials.clear();
            return Flow::Continue;
        }
        let mut p = Some(value);
        let word = match extract_first_word(&mut p, Some(b":"), ExtractFlags::DONT_COALESCE_SEPARATORS) {
            Ok(Some(w)) => w,
            _ => return self.warn(format!("Failed to extract credential name, ignoring: {}", String::from_utf8_lossy(value))),
        };
        let rest = p.unwrap_or_default();
        // Upstream: r == 0 || isempty(p) is invalid syntax.
        if rest.is_empty() {
            return self.warn(format!("Invalid syntax, ignoring: {}", String::from_utf8_lossy(value)));
        }
        // unit_cred_printf()
        let id = match self.printf(&word, specifier::FDNAME_MAX, Table::UnitFull) {
            Ok(id) => id,
            Err(e) => return self.unresolved(&word, e),
        };
        // credential_name_valid()
        if !(command::filename_is_valid(&id) && fdname_is_valid(&id)) {
            return self.warn(format!("Credential name \"{}\" not valid, ignoring.", String::from_utf8_lossy(&id)));
        }
        // The data only has to be well-formed: cunescape (accepting NUL) for
        // the plain form, valid Base64 for the encrypted one.
        let ok = if encrypted { unbase64mem(rest).is_some() } else { cunescape(rest, true).is_some() };
        if !ok {
            return if encrypted {
                self.warn("Encrypted credential data not valid Base64 data, ignoring.".to_owned())
            } else {
                self.warn(format!("Can't unescape \"{}\", ignoring.", String::from_utf8_lossy(rest)))
            };
        }
        // exec_context_put_set_credential(): last wins on the id.
        if let Some(c) = self.unit.set_credentials.iter_mut().find(|c| c.id == id) {
            c.encrypted = encrypted;
        } else {
            self.unit.set_credentials.push(SetCredential { id, encrypted });
        }
        Flow::Continue
    }

    /// `config_parse_exec_input_text()`: `StandardInputText=`, C-unescaped,
    /// then specifier-expanded, with a trailing newline, appended to the
    /// accumulated standard input. An empty assignment resets it. Too much
    /// data (over `EXEC_STDIN_DATA_MAX`) is ignored.
    // port: src/core/load-fragment.c config_parse_exec_input_text tested=settings_differential
    fn exec_input_text(&mut self, value: &[u8]) -> Flow {
        if value.is_empty() {
            // Reset if the empty string is assigned.
            self.unit.stdin_data.clear();
            return Flow::Continue;
        }
        let Some(unescaped) = cunescape(value, false) else {
            return self.warn(format!("Failed to decode C escaped text '{}', ignoring.", String::from_utf8_lossy(value)));
        };
        let resolved = match self.printf(&unescaped, EXEC_STDIN_DATA_MAX, Table::UnitFull) {
            Ok(r) => r,
            Err(e) => {
                return self
                    .warn(format!("Failed to resolve unit specifiers in '{}', ignoring: {e}", String::from_utf8_lossy(&unescaped)));
            }
        };
        let sz = resolved.len();
        // The appended newline is the + 1; guard against overflow and the max.
        if self.unit.stdin_data.len().checked_add(sz).and_then(|n| n.checked_add(1)).is_none_or(|n| n > EXEC_STDIN_DATA_MAX) {
            return self.warn(format!(
                "Standard input data too large ({}), maximum of {} permitted, ignoring.",
                self.unit.stdin_data.len() + sz,
                EXEC_STDIN_DATA_MAX
            ));
        }
        self.unit.stdin_data.extend_from_slice(&resolved);
        self.unit.stdin_data.push(b'\n');
        Flow::Continue
    }

    /// `config_parse_exec_input_data()`: `StandardInputData=`, Base64-decoded
    /// and appended to the accumulated standard input. An empty assignment
    /// resets it. Invalid Base64 or too much data is ignored.
    // port: src/core/load-fragment.c config_parse_exec_input_data tested=settings_differential
    fn exec_input_data(&mut self, value: &[u8]) -> Flow {
        if value.is_empty() {
            // Reset if the empty string is assigned.
            self.unit.stdin_data.clear();
            return Flow::Continue;
        }
        let Some(decoded) = unbase64mem(value) else {
            return self.warn(format!("Failed to decode base64 data, ignoring: {}", String::from_utf8_lossy(value)));
        };
        // unbase64mem() asserts a non-empty result for a non-empty input.
        let sz = decoded.len();
        if self.unit.stdin_data.len().checked_add(sz).is_none_or(|n| n > EXEC_STDIN_DATA_MAX) {
            return self.warn(format!(
                "Standard input data too large ({}), maximum of {} permitted, ignoring.",
                self.unit.stdin_data.len() + sz,
                EXEC_STDIN_DATA_MAX
            ));
        }
        self.unit.stdin_data.extend_from_slice(&decoded);
        Flow::Continue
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
        self.read_data(file, &data, sections)
    }

    /// `config_parse()` for the contents of `file`.
    fn read_data(&mut self, file: &Path, data: &[u8], sections: &[&str]) -> Result<(), i32> {
        let lexed = lex(data, Sections::Known(sections));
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
            // exec_context_has_credentials(): set, load or import credentials.
            let credentials = !self.unit.set_credentials.is_empty()
                || ["LoadCredential", "ImportCredential"]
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
        // service_add_extras(): the slice, assigned or the default, after
        // unit_patch_contexts() and before service_verify() can fail the
        // unit (so a bad-setting service still carries its slice).
        self.set_default_slice();
        // service_add_extras(): each LUOSession= is handed to the service
        // through the fd store, so the store must be large enough to hold
        // them all (`n_fd_store_max += strv_length(s->luo_sessions)`), which
        // the shown FileDescriptorStoreMax and the notify check below both
        // see.
        let luo = match self.unit.values.get("LUOSession") {
            Some(Value::Strv(l)) => l.len() as u32,
            _ => 0,
        };
        if luo > 0 {
            let base = match self.unit.values.get("FileDescriptorStoreMax") {
                Some(Value::U32(n)) => *n,
                _ => 0,
            };
            self.unit.values.insert("FileDescriptorStoreMax", Value::U32(base.saturating_add(luo)));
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
            let vpicked = matches!(self.unit.values.get("ExtensionDirectories"), Some(Value::Strv(l)) if l.iter().any(|d| context::path_uses_vpick(d)));
            let can = vpicked && self.unit.commands.get("ExecStart").is_some_and(|l| !l.is_empty()) && self.scope == Scope::System;
            self.refresh_on_reload_flags = if can { context::REFRESH_DEFAULT } else { 0 };
            self.unit.values.insert("RefreshOnReload", Value::Strv(context::refresh_on_reload_to_strv(self.refresh_on_reload_flags)));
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

    /// `path_add_extras()` and `path_verify()`, run once a `.path`'s files
    /// have been read. The trigger limit gets its defaults, a `.service` of
    /// the same name becomes the triggered unit unless `Unit=` named one
    /// (`UNIT_DEPENDENCY_IMPLICIT`, so not a file dependency), each path spec
    /// adds a mount requirement, and a unit without a spec is refused.
    // port: src/core/path.c path_add_extras tested=settings_differential
    // port: src/core/path.c path_add_trigger_dependencies tested=settings_differential
    // port: src/core/path.c path_add_mount_dependencies tested=settings_differential
    // port: src/core/path.c path_verify tested=settings_differential
    fn path_loaded(&mut self) {
        // "set a default trigger limit if the user didn't specify any".
        if matches!(self.unit.values.get("TriggerLimitIntervalUSec"), Some(Value::Usec(USEC_INFINITY))) {
            self.unit.values.insert("TriggerLimitIntervalUSec", Value::Usec(2 * USEC_PER_SEC));
        }
        if matches!(self.unit.values.get("TriggerLimitBurst"), Some(Value::U32(u32::MAX))) {
            self.unit.values.insert("TriggerLimitBurst", Value::U32(200));
        }
        // path_add_trigger_dependencies(): unit_load_related_unit(".service").
        if !self.trigger_set {
            if let Ok(related) = name::change_suffix_bytes(&self.unit.name, b".service") {
                self.unit.values.insert("Unit", Value::Str(related));
            }
        }
        // path_add_mount_dependencies()
        for (_, path) in self.unit.path_specs.clone() {
            if !self.unit.mounts_for.iter().any(|(k, q)| *k == "RequiresMountsFor" && *q == path) {
                self.unit.mounts_for.push(("RequiresMountsFor", path));
            }
        }
        // path_verify(): "Path unit lacks path setting. Refusing."
        if self.unit.path_specs.is_empty() {
            self.unit.load_state = LoadState::BadSetting;
            self.unit.load_error = ENOEXEC;
        }
    }

    /// `timer_add_trigger_dependencies()` and `timer_verify()`, run once a
    /// `.timer`'s files have been read. A `.service` of the same name
    /// becomes the triggered unit unless `Unit=` named one
    /// (`UNIT_DEPENDENCY_IMPLICIT`, so not a file dependency, as the trigger
    /// dep is added before the verify), and a timer with no value and
    /// neither `OnClockChange=` nor `OnTimezoneChange=` is refused.
    /// `timer_add_default_dependencies()` adds only `UNIT_DEPENDENCY_DEFAULT`
    /// edges, and `timer_setup_persistent()` a `UNIT_DEPENDENCY_FILE` mount
    /// the differential test treats as implied, so neither is reproduced.
    // port: src/core/timer.c timer_add_trigger_dependencies tested=settings_differential
    // port: src/core/timer.c timer_verify tested=settings_differential
    fn timer_loaded(&mut self) {
        // timer_add_trigger_dependencies(): unit_load_related_unit(".service").
        if !self.trigger_set {
            if let Ok(related) = name::change_suffix_bytes(&self.unit.name, b".service") {
                self.unit.values.insert("Unit", Value::Str(related));
            }
        }
        // timer_verify(): "Timer unit lacks value setting. Refusing."
        if self.unit.timer_monotonic.is_empty()
            && self.unit.timer_calendar.is_empty()
            && !self.flag("OnClockChange")
            && !self.flag("OnTimezoneChange")
        {
            self.unit.load_state = LoadState::BadSetting;
            self.unit.load_error = ENOEXEC;
        }
    }

    /// `socket_verify()`, run once a `.socket`'s files have been read. A
    /// socket with no `Listen*=` port is refused, as is one with `Symlinks=`
    /// set but not exactly one file-system node to point at
    /// (`socket_find_symlink_target()`). The other refusals need
    /// `Accept=yes`, which this port does not cover, so they cannot trigger.
    /// `socket_add_extras()` adds the implicit `<name>.service`, the default
    /// dependencies and the mount dependencies, none of which the
    /// differential test compares (implicit, default or implied origins).
    // port: src/core/socket.c socket_verify partial
    // port: src/core/socket.c socket_add_extras partial
    // port: src/core/socket.c socket_add_device_dependencies tested=settings_differential
    // port: src/core/unit.c unit_add_node_dependency partial
    fn socket_loaded(&mut self) {
        // This runs only once the fragment has loaded cleanly, so
        // socket_add_extras() runs here, before socket_verify() can fail the
        // unit. Record that it ran so the rate limits are shown resolved.
        self.unit.socket_extras = true;
        // socket_add_device_dependencies(): BindToDevice= other than "lo" ties
        // the socket to the network device's `.device` unit with a FILE-origin
        // After + BindsTo (Wants in a user manager) + References
        // (unit_add_node_dependency() with add_reference).
        let device = match self.unit.values.get("BindToDevice") {
            Some(Value::Str(dev)) if !dev.is_empty() && dev != b"lo" => {
                let path = [b"/sys/subsystem/net/devices/".as_slice(), dev.as_slice()].concat();
                name::from_path_bytes(&path, b".device").ok()
            }
            _ => None,
        };
        if let Some(unit) = device {
            let bind = if self.scope == Scope::System { "BindsTo" } else { "Wants" };
            for kind in ["After", bind, "References"] {
                self.unit.dependencies.push((kind, unit.clone()));
            }
        }
        if self.unit.socket_ports.is_empty() {
            self.unit.load_state = LoadState::BadSetting;
            self.unit.load_error = ENOEXEC;
            return;
        }
        // socket_find_symlink_target(): the one FIFO or AF_UNIX file-system
        // node among the ports, or none when there is not exactly one.
        let symlinks_set = matches!(self.unit.values.get("Symlinks"), Some(Value::Strv(l)) if !l.is_empty());
        if symlinks_set {
            let nodes = self.unit.socket_ports.iter().filter(|p| p.fs_path.is_some()).count();
            if nodes != 1 {
                self.unit.load_state = LoadState::BadSetting;
                self.unit.load_error = ENOEXEC;
            }
        }
    }

    /// `swap_verify()` and the parts of `swap_add_extras()` the differential
    /// test observes, run once a `.swap`'s files have been read without a
    /// fatal error (`swap_load()` reaches here only with `load_state ==
    /// UNIT_LOADED`). `swap_add_extras()` resolves `What=` — from the
    /// fragment, or from the unit name when the fragment leaves it unset —
    /// and from a device `What=` derives the device dependencies
    /// (`swap_add_device_dependencies()`). `swap_verify()` then refuses a
    /// unit whose name does not match its `What=`. The implicit
    /// `RequiresMountsFor` (`unit_add_mounts_for()`, UNIT_DEPENDENCY_IMPLICIT),
    /// the default dependencies (`swap_add_default_dependencies()`,
    /// UNIT_DEPENDENCY_DEFAULT) and the slice are added under origins the
    /// differential test does not compare.
    // port: src/core/swap.c swap_load partial
    // port: src/core/swap.c swap_add_extras partial
    // port: src/core/swap.c swap_add_device_dependencies tested=settings_differential
    // port: src/core/swap.c swap_verify tested=settings_differential
    // port: src/core/unit.c unit_add_node_dependency partial
    // port: src/core/unit.c unit_add_blockdev_dependency tested=settings_differential
    fn swap_loaded(&mut self) {
        self.unit.swap_extras = true;
        // swap_add_extras(): s->what from the fragment's What=, or, when it is
        // unset, from the unit name (unit_name_to_path()). The fragment's
        // What= (parameters_fragment.what), unsimplified, is what
        // swap_add_device_dependencies() looks at.
        let fragment_what = match self.unit.values.get("What") {
            Some(Value::Str(w)) if !w.is_empty() => Some(w.clone()),
            _ => None,
        };
        let what = match &fragment_what {
            Some(w) => w.clone(),
            None => match name::to_path_bytes(&self.unit.name) {
                Ok(p) => p,
                Err(_) => {
                    // unit_name_to_path() failed: swap_add_extras() returns the
                    // error and the unit does not load.
                    self.unit.load_state = LoadState::Error;
                    self.unit.load_error = EINVAL;
                    return;
                }
            },
        };
        // path_simplify(s->what): What= is shown as the simplified path.
        let what = path::simplify(&what);
        self.unit.values.insert("What", Value::Str(what.clone()));
        // swap_add_extras() calls unit_add_mounts_for(s->what) before the
        // device dependencies. A What= that is not absolute (-EINVAL) or not
        // normalized (-EPERM) fails it, so swap_add_extras() returns the error
        // and the unit does not load — no device dependency is added, and
        // swap_verify() is not reached.
        const EPERM: i32 = 1;
        if what.first() != Some(&b'/') {
            self.unit.load_state = LoadState::Error;
            self.unit.load_error = EINVAL;
            return;
        }
        if !path::is_normalized(&what) {
            self.unit.load_state = LoadState::Error;
            self.unit.load_error = EPERM;
            return;
        }
        // swap_add_device_dependencies(): only when the fragment set What=
        // (it reads parameters_fragment.what, which is NULL otherwise).
        if let Some(node) = &fragment_what {
            self.swap_add_device_dependencies(node);
        }
        // swap_verify(): the unit's name must be the one What= yields.
        match name::from_path_bytes(&what, b".swap") {
            Ok(e) if e == self.unit.name => {}
            Ok(_) => {
                self.unit.load_state = LoadState::BadSetting;
                self.unit.load_error = ENOEXEC;
            }
            Err(_) => {
                self.unit.load_state = LoadState::Error;
                self.unit.load_error = EINVAL;
            }
        }
    }

    /// `swap_add_device_dependencies()`: a device `What=` ties the swap to the
    /// `.device` unit named for it (After + Requires, Wants in a user manager,
    /// plus References — `unit_add_node_dependency()`) and, for a `/dev/`
    /// path, to the blockdev target (`unit_add_blockdev_dependency()`); a
    /// non-device What= orders the swap after systemd-remount-fs.service
    /// instead. All with add_reference under a FILE origin.
    /// `device_shall_be_bound_by()` is false for a swap, so the device
    /// dependency stays Requires (never BindsTo). `node` is the unsimplified
    /// fragment What=, as upstream passes it (unit_name_from_path() and
    /// unit_name_path_escape() simplify it themselves).
    fn swap_add_device_dependencies(&mut self, node: &[u8]) {
        if path::is_device_path(node) {
            if let Ok(device) = name::from_path_bytes(node, b".device") {
                let want: &'static str = if self.scope == Scope::System { "Requires" } else { "Wants" };
                let _ = self.add_dependency(&["After", want], &device);
            }
            // unit_add_blockdev_dependency(): only for a /dev/ path.
            if path::startswith(node, b"/dev/").is_some() {
                if let Ok(escaped) = name::path_escape(node) {
                    if let Ok(target) = name::build_bytes(b"blockdev", Some(escaped.as_bytes()), b".target") {
                        let _ = self.add_dependency(&["After"], &target);
                    }
                }
            }
        } else {
            let _ = self.add_dependency(&["After"], b"systemd-remount-fs.service");
        }
    }

    /// `mount_verify()` and the parts of `mount_add_extras()` the differential
    /// test observes, run once a `.mount`'s files have loaded without a fatal
    /// error (`mount_load()` reaches here only with `load_state ==
    /// UNIT_LOADED`). `mount_add_extras()` sets `m->from_fragment` and resolves
    /// `Where=` — from the fragment, or from the unit name
    /// (`unit_name_to_path()`) when the fragment leaves it unset — then
    /// simplifies it. `mount_verify()` then refuses a unit whose name does not
    /// match its `Where=`, or whose fragment set no `What=`.
    ///
    /// The implicit device dependencies (`mount_add_device_dependencies()`)
    /// and the mount/default dependencies all go in under
    /// `UNIT_DEPENDENCY_MOUNT_FILE`, `UNIT_DEPENDENCY_IMPLICIT` or
    /// `UNIT_DEPENDENCY_DEFAULT`, none of which the oracle's `deps` command
    /// reports (it reads only `UNIT_DEPENDENCY_FILE`); unlike a swap, whose
    /// device dependencies use `UNIT_DEPENDENCY_FILE`, a mount's are not
    /// observable, so none is ported. The `mount_point_is_api()`/`_ignore()`/
    /// `_credentials()` refusals of `mount_verify()` change only the load
    /// state, which `systemctl show` does not vary on and the test does not
    /// compare for a `.mount`, so they are not ported either.
    /// The observable part of `mount_add_extras()`: set `m->from_fragment`
    /// (`mount_extras`) and resolve `Where=` — from the fragment, else from
    /// the unit name (`unit_name_to_path()`), simplified. It runs whether or
    /// not the fragment parsed cleanly, because `unit_load_fragment()` sets
    /// `load_state = UNIT_LOADED` before `config_parse()`, so a later parse
    /// error (an invalid-UTF-8 line, say) aborts the fragment but still leaves
    /// `mount_add_extras()` to run (the error then propagates and
    /// `mount_verify()` is skipped). Returns the resolved `Where=`, or `None`
    /// when deriving it failed (a hashed name).
    // port: src/core/mount.c mount_add_extras partial
    fn mount_add_extras(&mut self) -> Option<Vec<u8>> {
        self.unit.mount_extras = true;
        // mount_add_extras(): derive Where= from the unit name when unset
        // (config_parse_path() resets an empty Where= to NULL), then
        // path_simplify() it. An explicit Where= is already simplified by
        // config_parse_path().
        let where_bytes = match self.unit.values.get("Where") {
            Some(Value::Str(w)) if !w.is_empty() => w.clone(),
            _ => match name::to_path_bytes(&self.unit.name) {
                Ok(p) => path::simplify(&p),
                // unit_name_to_path() failed (a hashed name): no Where=.
                Err(_) => return None,
            },
        };
        self.unit.values.insert("Where", Value::Str(where_bytes.clone()));
        Some(where_bytes)
    }

    /// `mount_verify()` and the observable part of `mount_add_extras()`, for a
    /// `.mount` whose fragment and drop-ins loaded without a fatal error
    /// (`load_state == UNIT_LOADED`). `mount_add_extras()` sets
    /// `m->from_fragment` and resolves `Where=`; `mount_verify()` then refuses
    /// a unit whose name does not match its `Where=`, or whose fragment set no
    /// `What=`.
    ///
    /// The implicit device dependencies (`mount_add_device_dependencies()`)
    /// and the mount/default dependencies all go in under
    /// `UNIT_DEPENDENCY_MOUNT_FILE`, `UNIT_DEPENDENCY_IMPLICIT` or
    /// `UNIT_DEPENDENCY_DEFAULT`, none of which the oracle's `deps` command
    /// reports (it reads only `UNIT_DEPENDENCY_FILE`); unlike a swap, whose
    /// device dependencies use `UNIT_DEPENDENCY_FILE`, a mount's are not
    /// observable, so none is ported. The `mount_point_is_api()`/`_ignore()`/
    /// `_credentials()` refusals of `mount_verify()` change only the load
    /// state, which `systemctl show` does not vary on and the test does not
    /// compare for a `.mount`, so they are not ported either.
    // port: src/core/mount.c mount_load partial
    // port: src/core/mount.c mount_verify partial
    fn mount_loaded(&mut self) {
        let Some(where_bytes) = self.mount_add_extras() else {
            self.unit.load_state = LoadState::Error;
            self.unit.load_error = EINVAL;
            return;
        };
        // mount_verify(): the unit's name must be the one Where= yields, and
        // the fragment must have set What=.
        match name::from_path_bytes(&where_bytes, b".mount") {
            Ok(e) if e == self.unit.name => {
                let has_what = matches!(self.unit.values.get("What"), Some(Value::Str(w)) if !w.is_empty());
                if !has_what {
                    self.unit.load_state = LoadState::BadSetting;
                    self.unit.load_error = ENOEXEC;
                }
            }
            Ok(_) => {
                self.unit.load_state = LoadState::BadSetting;
                self.unit.load_error = ENOEXEC;
            }
            Err(_) => {
                self.unit.load_state = LoadState::Error;
                self.unit.load_error = EINVAL;
            }
        }
    }

    /// `automount_verify()` and the `Where=` resolution of
    /// `automount_add_extras()` (`automount_set_where()`), run once a
    /// `.automount`'s files have loaded without a fatal error. `Where=` is
    /// resolved from the unit name when unset, then simplified;
    /// `automount_verify()` refuses `Where=/` and a unit whose name does not
    /// match its `Where=`. Its trigger/mount/default dependencies are added
    /// under origins the oracle's `deps` command does not report. (The
    /// reserved-`ExtraOptions=` refusal changes only the uncompared load
    /// state and is not ported.)
    /// `automount_set_where()` and the `automount_extras` flag: resolve
    /// `Where=` from the unit name when the fragment leaves it unset, then
    /// simplify it. Like [`mount_add_extras`], it runs whether or not the
    /// fragment parsed cleanly. Returns the resolved `Where=`, or `None` when
    /// deriving it failed.
    // port: src/core/automount.c automount_add_extras partial
    // port: src/core/automount.c automount_set_where tested=settings_differential
    fn automount_add_extras(&mut self) -> Option<Vec<u8>> {
        self.unit.automount_extras = true;
        let where_bytes = match self.unit.values.get("Where") {
            Some(Value::Str(w)) if !w.is_empty() => w.clone(),
            _ => match name::to_path_bytes(&self.unit.name) {
                Ok(p) => path::simplify(&p),
                Err(_) => return None,
            },
        };
        self.unit.values.insert("Where", Value::Str(where_bytes.clone()));
        Some(where_bytes)
    }

    /// `automount_verify()` and the observable part of
    /// `automount_add_extras()`, for a `.automount` whose fragment loaded
    /// without a fatal error. `automount_verify()` refuses `Where=/` and a
    /// unit whose name does not match its `Where=`. Its trigger/mount/default
    /// dependencies are added under origins the oracle's `deps` command does
    /// not report. (The reserved-`ExtraOptions=` refusal changes only the
    /// uncompared load state and is not ported.)
    // port: src/core/automount.c automount_load partial
    // port: src/core/automount.c automount_verify partial
    fn automount_loaded(&mut self) {
        let Some(where_bytes) = self.automount_add_extras() else {
            self.unit.load_state = LoadState::Error;
            self.unit.load_error = EINVAL;
            return;
        };
        if where_bytes == b"/" {
            self.unit.load_state = LoadState::BadSetting;
            self.unit.load_error = ENOEXEC;
            return;
        }
        match name::from_path_bytes(&where_bytes, b".automount") {
            Ok(e) if e == self.unit.name => {}
            Ok(_) => {
                self.unit.load_state = LoadState::BadSetting;
                self.unit.load_error = ENOEXEC;
            }
            Err(_) => {
                self.unit.load_state = LoadState::Error;
                self.unit.load_error = EINVAL;
            }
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
        // An unset StandardInput= with accumulated stdin data becomes "data".
        let mut input = self.text("StandardInput", "null");
        if input == "null" && !self.unit.stdin_data.is_empty() {
            self.unit.values.insert("StandardInput", str_value("data"));
            input = "data".to_owned();
        }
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
        // The device allows a cgroup context with a device policy gets. These
        // are only added "if needed, as they imply that everything else is
        // blocked" (`cgroup_context_has_device_policy()`: a non-`auto`
        // `DevicePolicy=` or any `DeviceAllow=`). The matching modprobe
        // dependencies are not added here (the differential test's `implied()`
        // accounts for them). The image devices are added when `RootImage=`,
        // `MountImages=` or `RootMStack=` is set (`unit_patch_contexts()`).
        if self.text("DevicePolicy", "auto") != "auto" || !self.unit.device_allow.is_empty() {
            if !self.get_str("RootImage").is_empty() || !self.unit.mount_images.is_empty() || !self.get_str("RootMStack").is_empty() {
                for dev in [&b"/dev/loop-control"[..], b"/dev/mapper/control"] {
                    self.patch_device_allow(dev, CGROUP_DEVICE_READ | CGROUP_DEVICE_WRITE);
                }
                for dev in [&b"block-loop"[..], b"block-blkext", b"block-device-mapper"] {
                    self.patch_device_allow(dev, CGROUP_DEVICE_READ | CGROUP_DEVICE_WRITE | CGROUP_DEVICE_MKNOD);
                }
            }
            if self.flag("ProtectClock") {
                self.patch_device_allow(b"char-rtc", CGROUP_DEVICE_READ);
            }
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
            || (path::below_api_vfs(working_directory) && self.needs_mount_namespace())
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
            // context->n_bind_mounts > 0 (BindPaths=/BindReadOnlyPaths=) and
            // context->n_temporary_filesystems > 0 (TemporaryFileSystem=).
            || !self.unit.bind_mounts.is_empty()
            || !self.unit.temporary_filesystems.is_empty()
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

/// `mpol_table`
const MPOL: &[&str] = &["default", "preferred", "bind", "interleave", "local", "preferred-many", "weighted-interleave"];

/// The property a `…Sec=` setting is shown as.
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
        "TriggerLimitIntervalSec" => "TriggerLimitIntervalUSec",
        // `[Socket]`/`[Mount]` timeouts (config_parse_sec / config_parse_sec_fix_0).
        "TimeoutSec" => "TimeoutUSec",
        // `[Automount]` (config_parse_sec_fix_0).
        "TimeoutIdleSec" => "TimeoutIdleUSec",
        "KeepAliveTimeSec" => "KeepAliveTimeUSec",
        "KeepAliveIntervalSec" => "KeepAliveIntervalUSec",
        "DeferAcceptSec" => "DeferAcceptUSec",
        "PollLimitIntervalSec" => "PollLimitIntervalUSec",
        "DeferTriggerMaxSec" => "DeferTriggerMaxUSec",
        "AccuracySec" => "AccuracyUSec",
        "RandomizedDelaySec" => "RandomizedDelayUSec",
        "RandomizedOffsetSec" => "RandomizedOffsetUSec",
        k => k,
    }
}

/// The `…USec` name `systemctl show` prints a monotonic timer value under
/// (`timer_base_to_usec_string()` of the `timer_base_table`), `None` for a
/// base that is not monotonic.
fn timer_base_usec_name(ltype: &str) -> Option<&'static str> {
    Some(match ltype {
        "TIMER_ACTIVE" => "OnActiveUSec",
        "TIMER_BOOT" => "OnBootUSec",
        "TIMER_STARTUP" => "OnStartupUSec",
        "TIMER_UNIT_ACTIVE" => "OnUnitActiveUSec",
        "TIMER_UNIT_INACTIVE" => "OnUnitInactiveUSec",
        _ => return None,
    })
}

const EILSEQ: i32 = 84;
const PAGE_SIZE: u64 = 4096;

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

/// `parse_condition()` of `systemd-analyze condition`: the conditions and
/// asserts that `lines` (`ConditionPathExists=/etc`, as in a unit file)
/// give the unit `test.service`, which has no unit file. The unit comes
/// back with its `conditions`, `asserts` and `diagnostics` filled in; a
/// line that is no condition is the error.
// (`src/analyze/analyze-condition.c` is outside the port map's scope, so
// this carries no `port:` annotation.)
pub fn parse_conditions(scope: Scope, lines: &[Vec<u8>], getenv: Getenv) -> Result<Unit, LoadError> {
    const NAME: &[u8] = b"test.service";
    let facts = facts::unit(scope, &UnitInput::named(NAME), getenv).map_err(LoadError::Facts)?;
    let files = UnitFiles::load(&crate::LookupPaths { search_path: Vec::new(), root: None });
    let mut l = Loader::new(NAME, None, scope, facts, &files, getenv);
    l.file = PathBuf::from("(cmdline)");
    let blank = |c: &u8| crate::words::WHITESPACE.contains(c);
    for line in lines {
        let cannot = || LoadError::NotACondition(String::from_utf8_lossy(line).into_owned());
        let start = line.iter().position(|c| !blank(c)).unwrap_or(line.len());
        let text = line.get(start..).unwrap_or_default();
        let eq = text.iter().position(|&c| c == b'=').ok_or_else(cannot)?;
        let key = text.get(..eq).unwrap_or_default();
        let key = key.get(..key.iter().rposition(|c| !blank(c)).map_or(0, |i| i + 1)).unwrap_or_default();
        let key = std::str::from_utf8(key).map_err(|_| cannot())?;
        // condition_type_from_string() and assert_type_from_string(): the
        // settings of [Unit] that are conditions, and the old names of
        // ConditionVersion=.
        let item = find_item("Unit", key)
            .filter(|i| i.parser.starts_with("config_parse_unit_condition_"))
            .ok_or_else(cannot)?;
        let kind = condition_name(item.ltype).ok_or_else(cannot)?;
        let value = text.get(eq + 1..).unwrap_or_default();
        let value = value.get(value.iter().position(|c| !blank(c)).unwrap_or(value.len())..).unwrap_or_default();
        l.condition(key, kind, item.parser.ends_with("path"), value);
    }
    Ok(l.unit)
}

/// The contents of the unit file the manager itself carries for `name`.
// port: src/core/load-fragment.c builtin_unit_lookup tested=settings_differential
pub fn builtin_unit_lookup(name: &[u8]) -> Option<&'static str> {
    crate::builtin_units::UNITS.iter().find(|(n, _)| n.as_bytes() == name).map(|(_, data)| *data)
}

/// `unit_name_to_app_id()` for a `.service`: the application ID of the
/// `app[-<launcher>]-<ApplicationID>[@<instance>].service` naming scheme,
/// unescaped, or `None` when the name does not follow it. The scope case
/// (`.scope`) is not needed here, since only services take a default slice
/// through this path in the covered unit types.
// port: src/basic/unit-name.c unit_name_to_app_id partial
fn unit_name_to_app_id(name: &[u8]) -> Option<Vec<u8>> {
    if !name.ends_with(b".service") {
        return None;
    }
    let parts = resolve::parse(name)?;
    // A pure template has no concrete unit to load.
    if parts.is_template() {
        return None;
    }
    // unit_name_to_prefix(): the name up to the "@" or the type.
    let prefix = name.get(..parts.prefix_len())?;
    // startswith(prefix, "app-")
    let mut escaped = prefix.strip_prefix(b"app-")?;
    // The optional "<launcher>-" is dropped; an empty launcher is refused.
    if let Some(sep) = escaped.iter().position(|&c| c == b'-') {
        if sep == 0 {
            return None;
        }
        escaped = escaped.get(sep + 1..)?;
    }
    // What is left is the application ID, which carries no further "-".
    if escaped.is_empty() || escaped.contains(&b'-') {
        return None;
    }
    escape::unescape(escaped).ok()
}

/// `manager_load_unit()` for a unit that is not loaded yet: the unit
/// `name` as the manager of `scope` reads it from `files`.
// port: src/core/manager.c manager_load_unit partial
// port: src/core/load-fragment.c unit_load_fragment partial
// port: src/core/load-dropin.c unit_load_dropin tested=settings_differential
pub fn load(files: &UnitFiles, scope: Scope, name: &[u8], getenv: Getenv) -> Result<Unit, LoadError> {
    let parts = resolve::parse(name).ok_or(LoadError::InvalidName)?;
    if parts.is_template() || (parts.is_instance() && !resolve::may_template(parts.ty)) {
        return Err(LoadError::InvalidName);
    }
    let name_str = std::str::from_utf8(name).map_err(|_| LoadError::InvalidName)?;
    let suffix = name::to_type(name_str).ok_or(LoadError::InvalidName)?.as_str();
    let sections = sections_for_unit_type(suffix).ok_or(LoadError::InvalidName)?;

    let mut found = files.find(name).unwrap_or(ResolvedUnit {
        fragment: None,
        masked: false,
        names: Vec::new(),
        dropins: Vec::new(),
        wants: Vec::new(),
        requires: Vec::new(),
        upholds: Vec::new(),
    });
    let fragment_bytes = found.fragment.as_ref().map(|f| f.as_os_str().as_bytes().to_vec());
    let input = UnitInput { fragment_path: fragment_bytes.as_deref(), ..UnitInput::named(name) };
    let facts = facts::unit(scope, &input, getenv).map_err(LoadError::Facts)?;

    let mut l = Loader::new(name, found.fragment.clone(), scope, facts, files, getenv);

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
    if suffix == "path" {
        // path_init(): the values `systemctl show` prints before (and when)
        // the unit loads. The trigger limit begins at RATELIMIT_OFF;
        // path_add_extras() lowers it to the defaults once the unit loads.
        l.unit.values.insert("MakeDirectory", Value::Bool(false));
        l.unit.values.insert("DirectoryMode", Value::U32(0o755));
        l.unit.values.insert("Result", str_value("success"));
        l.unit.values.insert("TriggerLimitIntervalUSec", Value::Usec(USEC_INFINITY));
        l.unit.values.insert("TriggerLimitBurst", Value::U32(u32::MAX));
    }
    if suffix == "timer" {
        // timer_init(): the values `systemctl show` prints before (and
        // when) the unit loads. The accuracy default is the manager's
        // `defaults.timer_accuracy_usec`, 1 minute.
        l.unit.values.insert("AccuracyUSec", Value::Usec(60 * USEC_PER_SEC));
        l.unit.values.insert("RandomizedDelayUSec", Value::Usec(0));
        l.unit.values.insert("RandomizedOffsetUSec", Value::Usec(0));
        l.unit.values.insert("OnClockChange", Value::Bool(false));
        l.unit.values.insert("OnTimezoneChange", Value::Bool(false));
        l.unit.values.insert("FixedRandomDelay", Value::Bool(false));
        l.unit.values.insert("Persistent", Value::Bool(false));
        l.unit.values.insert("WakeSystem", Value::Bool(false));
        l.unit.values.insert("RemainAfterElapse", Value::Bool(true));
        l.unit.values.insert("DeferReactivation", Value::Bool(false));
        l.unit.values.insert("Result", str_value("success"));
    }
    if suffix == "swap" {
        // swap_init(): the values `systemctl show` prints whatever the load
        // reaches. The timeout default is the manager's
        // `defaults.timeout_start_usec`, 90s. `Result` is `success`.
        l.unit.values.insert("TimeoutUSec", Value::Usec(90 * USEC_PER_SEC));
        l.unit.values.insert("Result", str_value("success"));
    }
    if suffix == "mount" {
        // mount_init(): the values `systemctl show` always prints
        // (bus_mount_vtable's non-string properties). `DirectoryMode` is
        // 0755, `TimeoutUSec` the manager's `defaults.timeout_start_usec`
        // (90s), the four booleans false, and `Result` is `success`. `Where`,
        // `What`, `Options` and `Type` have no default (their getters print
        // nothing until set), so they are not inserted here.
        l.unit.values.insert("DirectoryMode", Value::U32(0o755));
        l.unit.values.insert("TimeoutUSec", Value::Usec(90 * USEC_PER_SEC));
        l.unit.values.insert("SloppyOptions", Value::Bool(false));
        l.unit.values.insert("LazyUnmount", Value::Bool(false));
        l.unit.values.insert("ForceUnmount", Value::Bool(false));
        l.unit.values.insert("ReadWriteOnly", Value::Bool(false));
        l.unit.values.insert("Result", str_value("success"));
    }
    if suffix == "automount" {
        // automount_init(): `DirectoryMode` is 0755, `TimeoutIdleUSec` 0 (the
        // field is left zero), and `Result` is `success`. `Where` and
        // `ExtraOptions` have no default.
        l.unit.values.insert("DirectoryMode", Value::U32(0o755));
        l.unit.values.insert("TimeoutIdleUSec", Value::Usec(0));
        l.unit.values.insert("Result", str_value("success"));
    }
    let perpetual = suffix == "slice" && l.perpetual_slice();
    match &found.fragment {
        // "don't allow perpetual units to ever be masked"
        Some(_) if found.masked && perpetual => files.find_dropins(&mut found),
        Some(_) if found.masked => {
            l.unit.load_state = LoadState::Masked;
            l.describe_by_path(suffix);
            return Ok(l.unit);
        }
        Some(fragment) => {
            if let Err(errno) = l.read_file(fragment, sections) {
                l.unit.load_state = if errno == ENOEXEC { LoadState::BadSetting } else { LoadState::Error };
                l.unit.load_error = errno;
                // unit_load_fragment() sets load_state = UNIT_LOADED before
                // config_parse(), so for a mount or automount
                // mount_add_extras()/automount_add_extras() still runs after a
                // fatal parse error (deriving Where= from the name), while
                // mount_verify()/automount_verify() do not. The parse error
                // keeps the load state (RET_GATHER returns the first error).
                if suffix == "mount" {
                    let _ = l.mount_add_extras();
                }
                if suffix == "automount" {
                    let _ = l.automount_add_extras();
                }
                return Ok(l.unit);
            }
        }
        // The system manager carries copies of a few essential unit files
        // and falls back on them. Anything on disk comes first, a mask
        // included. The unit has no fragment path then, and what the file
        // gets wrong is reported under the unit's name.
        None if scope == Scope::System && builtin_unit_lookup(name).is_some() => {
            let data = builtin_unit_lookup(name).unwrap_or_default();
            if let Err(errno) = l.read_data(Path::new(OsStr::from_bytes(name)), data.as_bytes(), sections) {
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
    // unit_load_dropin(): the dependency directories first.
    l.process_deps("Wants", &found.wants);
    l.process_deps("Requires", &found.requires);
    l.process_deps("Upholds", &found.upholds);
    for dropin in &found.dropins {
        // What goes wrong in a drop-in stays in the drop-in.
        let _ = l.read_file(dropin, sections);
    }
    l.unit.dropins = found.dropins;
    if suffix == "service" {
        l.service_loaded();
    }
    if suffix == "path" {
        l.path_loaded();
    }
    if suffix == "timer" {
        l.timer_loaded();
    }
    if suffix == "socket" {
        l.socket_loaded();
    }
    if suffix == "swap" {
        l.swap_loaded();
    }
    if suffix == "mount" {
        l.mount_loaded();
    }
    if suffix == "automount" {
        l.automount_loaded();
    }
    if suffix == "slice" && l.unit.load_state == LoadState::Loaded && !name::slice_name_is_valid_bytes(&l.unit.name) {
        // slice_load(): slice_add_parent_slice() cannot name the parent
        // of such a slice (slice_build_parent_slice(), -EINVAL), and
        // that ends the loading before slice_verify() gets to say so.
        l.unit.load_state = LoadState::Error;
        l.unit.load_error = EINVAL;
        return Ok(l.unit);
    }
    if suffix == "slice" && l.unit.load_state == LoadState::Loaded {
        // slice_add_parent_slice(): the parent derived from the name, which
        // `systemctl show` renders as Slice= (the root slice has none).
        l.set_slice_parent();
    }
    l.describe_by_path(suffix);
    if l.unit.load_state == LoadState::Loaded {
        // unit_load() fails with what unit_add_oomd_dependencies() returns.
        if let Some(errno) = l.oomd_error() {
            l.unit.load_state = LoadState::Error;
            l.unit.load_error = errno;
            return Ok(l.unit);
        }
    }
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
    "ManagedOOMSwap", "ManagedOOMMemoryPressure", "OOMRules",
    "CPUPressureWatch", "IOPressureWatch", "CPUSetPartition", "AllowedCPUs", "StartupAllowedCPUs", "AllowedMemoryNodes",
    "StartupAllowedMemoryNodes", "DelegateSubgroup", "DevicePolicy", "CoredumpReceive", "IOAccounting", "IPAccounting",
    "MemoryAccounting", "MemoryZSwapWriteback", "TasksAccounting", "Delegate", "DisableControllers", "MemoryMin", "MemoryLow", "StartupMemoryLow",
    "MemoryHigh", "StartupMemoryHigh", "MemoryMax", "StartupMemoryMax", "MemorySwapMax", "StartupMemorySwapMax", "MemoryZSwapMax",
    "StartupMemoryZSwapMax",
];

/// The control group controller names, in `CGroupController` order
/// (`cgroup_controller_table` in `src/basic/cgroup-util.c`). This is the
/// order `property_get_cgroup_mask()` walks when it renders a mask, and the
/// set of names `cg_mask_from_string()` and `config_parse_delegate()`
/// recognize.
const CGROUP_CONTROLLERS: &[&str] = &[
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

/// The scalar options of `[Socket]` that `systemctl show` always prints, with
/// the default `socket_init()` gives them (`bus_socket_vtable`). The string
/// options (shown only when set), the `XAttr*=` pairs and the rate limits
/// (`socket_add_extras()`) are rendered apart.
fn socket_defaults() -> Vec<(&'static str, Value)> {
    let b = |n: &'static str, v: bool| (n, Value::Bool(v));
    let i = |n: &'static str, v: i32| (n, Value::I32(v));
    let u = |n: &'static str, v: u32| (n, Value::U32(v));
    let t = |n: &'static str, v: u64| (n, Value::Usec(v));
    vec![
        b("Accept", false),
        b("FlushPending", false),
        b("Writable", false),
        b("KeepAlive", false),
        b("NoDelay", false),
        b("FreeBind", false),
        b("Transparent", false),
        b("Broadcast", false),
        b("PassCredentials", false),
        b("PassPIDFD", false),
        b("PassSecurity", false),
        b("PassPacketInfo", false),
        // pass_rights defaults to true (enabled in the kernel).
        b("AcceptFileDescriptors", true),
        b("ReusePort", false),
        b("RemoveOnStop", false),
        b("PassFileDescriptorsToExec", false),
        i("Priority", -1),
        i("IPTOS", -1),
        i("IPTTL", -1),
        i("Mark", -1),
        i("SocketProtocol", 0),
        // SOMAXCONN_DELUXE is INT_MAX.
        u("Backlog", i32::MAX as u32),
        u("MaxConnections", 64),
        u("MaxConnectionsPerSource", 0),
        u("KeepAliveProbes", 0),
        u("SocketMode", 0o666),
        u("DirectoryMode", 0o755),
        t("TimeoutUSec", 90 * USEC_PER_SEC),
        t("KeepAliveTimeUSec", 0),
        t("KeepAliveIntervalUSec", 0),
        t("DeferAcceptUSec", 0),
        t("DeferTriggerMaxUSec", USEC_INFINITY),
        ("ReceiveBuffer", Value::U64(0)),
        ("SendBuffer", Value::U64(0)),
        ("PipeSize", Value::U64(0)),
        ("MessageQueueMaxMessages", Value::I64(0)),
        ("MessageQueueMessageSize", Value::I64(0)),
        ("BindIPv6Only", str_value("default")),
        ("Timestamping", str_value("off")),
        ("DeferTrigger", str_value("no")),
    ]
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
        s("ManagedOOMSwap", "auto"),
        s("ManagedOOMMemoryPressure", "auto"),
        ("OOMRules", Value::Strv(Vec::new())),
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
        ("DisableControllers", Value::Strv(Vec::new())),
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
        // Tags= of [Unit], shown for every unit type (bus_unit_vtable).
        if let Some(text) = self.values.get("Tags").and_then(|v| format_value("Tags", v)) {
            line("Tags", text);
        }
        // Slice (bus_unit_vtable, property_get_slice()): the slice a unit
        // belongs to, stored only for the types that have one. Empty (the
        // root slice, or a unit with no cgroup context) prints nothing.
        if let Some(text) = self.values.get("Slice").and_then(|v| format_value("Slice", v)) {
            line("Slice", text);
        }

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
        if self.name.ends_with(b".path") {
            // bus_path_vtable. Unit= is empty (and so left out) until the
            // unit loads. The specs are printed newest first.
            if let Some(text) = self.values.get("Unit").and_then(|v| format_value("Unit", v)) {
                line("Unit", text);
            }
            for (ty, path) in self.path_specs.iter().rev() {
                let mut v = path.clone();
                v.extend_from_slice(format!(" ({ty})").as_bytes());
                line("Paths", v);
            }
            for name in ["MakeDirectory", "DirectoryMode", "Result", "TriggerLimitIntervalUSec", "TriggerLimitBurst"] {
                if let Some(text) = self.values.get(name).and_then(|v| format_value(name, v)) {
                    line(name, text);
                }
            }
        }
        if self.name.ends_with(b".timer") {
            // bus_timer_vtable. Unit= is empty (and so left out) until the
            // unit loads. The timer values are printed newest first, split
            // into the monotonic and calendar properties. `next_elapse` is
            // a run-time field, 0 (shown as `0`, and `(null)` for a
            // calendar time) before the timer is armed.
            if let Some(text) = self.values.get("Unit").and_then(|v| format_value("Unit", v)) {
                line("Unit", text);
            }
            for (base, usec) in self.timer_monotonic.iter().rev() {
                line("TimersMonotonic", format!("{{ {base}={} ; next_elapse=0 }}", format_timespan(*usec)).into_bytes());
            }
            for spec in self.timer_calendar.iter().rev() {
                let mut v = b"{ OnCalendar=".to_vec();
                v.extend_from_slice(spec);
                v.extend_from_slice(b" ; next_elapse=(null) }");
                line("TimersCalendar", v);
            }
            for name in [
                "OnClockChange", "OnTimezoneChange", "Result", "AccuracyUSec", "RandomizedDelayUSec",
                "RandomizedOffsetUSec", "FixedRandomDelay", "Persistent", "WakeSystem", "RemainAfterElapse",
                "DeferReactivation",
            ] {
                if let Some(text) = self.values.get(name).and_then(|v| format_value(name, v)) {
                    line(name, text);
                }
            }
        }
        if self.name.ends_with(b".socket") {
            // bus_socket_vtable. Listen= (property_get_listen(), "a(ss)")
            // prints one `address (Type)` line per port in file order, the
            // way systemctl-show.c renders it. Symlinks= is a plain string
            // array.
            for port in &self.socket_ports {
                let mut v = port.address.clone();
                v.extend_from_slice(format!(" ({})", port.type_name).as_bytes());
                line("Listen", v);
            }
            if let Some(text) = self.values.get("Symlinks").and_then(|v| format_value("Symlinks", v)) {
                line("Symlinks", text);
            }
            // FileDescriptorName (property_get_fdname()): the name, or, when
            // unset, "connection" for an Accept=yes socket and the unit's own
            // name otherwise.
            let accept = matches!(self.values.get("Accept"), Some(Value::Bool(true)));
            let fdname = self
                .socket_fdname
                .clone()
                .unwrap_or_else(|| if accept { b"connection".to_vec() } else { self.name.clone() });
            line("FileDescriptorName", fdname);
            // The socket's own options, each shown with its socket_init()
            // default when the files do not set it.
            for (name, default) in socket_defaults() {
                let v = self.values.get(name).unwrap_or(&default);
                if let Some(text) = format_value(name, v) {
                    line(name, text);
                }
            }
            // String options (property with a NULL getter): shown only when
            // set to a non-empty value (format_value drops the empty ones).
            for name in ["BindToDevice", "SocketUser", "SocketGroup", "TCPCongestion", "SmackLabel", "SmackLabelIPIn", "SmackLabelIPOut"]
            {
                if let Some(text) = self.values.get(name).and_then(|v| format_value(name, v)) {
                    line(name, text);
                }
            }
            // XAttr*= ("a(ss)"): one `name=value` line per pair, in file order.
            for (prop, xname, xvalue) in &self.socket_xattr {
                let mut v = xname.clone();
                v.push(b'=');
                v.extend_from_slice(xvalue);
                line(prop, v);
            }
            // The trigger and poll rate limits. socket_init() leaves them at
            // RATELIMIT_OFF (interval USEC_INFINITY, burst UINT_MAX);
            // socket_add_extras() then resets an infinite interval to 2s and a
            // UINT_MAX burst to an Accept=-dependent value. When the fragment
            // failed to parse, socket_add_extras() did not run and the
            // sentinels (or whatever was parsed) are shown as they are.
            let interval = |name: &str| match self.values.get(name) {
                Some(Value::Usec(u)) => *u,
                _ => USEC_INFINITY,
            };
            let burst = |name: &str| match self.values.get(name) {
                Some(Value::U32(u)) => *u,
                _ => u32::MAX,
            };
            let reset_interval = |u: u64| if self.socket_extras && u == USEC_INFINITY { 2 * USEC_PER_SEC } else { u };
            let reset_burst = |u: u32, dfault: u32| if self.socket_extras && u == u32::MAX { dfault } else { u };
            line("TriggerLimitIntervalUSec", format_timespan(reset_interval(interval("TriggerLimitIntervalUSec"))).into_bytes());
            line(
                "TriggerLimitBurst",
                reset_burst(burst("TriggerLimitBurst"), if accept { 200 } else { 20 }).to_string().into_bytes(),
            );
            line("PollLimitIntervalUSec", format_timespan(reset_interval(interval("PollLimitIntervalUSec"))).into_bytes());
            line("PollLimitBurst", reset_burst(burst("PollLimitBurst"), if accept { 150 } else { 15 }).to_string().into_bytes());
        }
        if self.name.ends_with(b".swap") {
            // bus_swap_vtable. What= (offsetof Swap.what) and Options=
            // (property_get_options(), from_fragment) are set by
            // swap_add_extras(), so they print only once the fragment has
            // loaded; a NULL string getter errors and the property is left
            // out, so an unset What= or Options= prints nothing. Priority=
            // (property_get_priority()) always prints, defaulting to -1 and
            // reading the fragment's value only when swap_add_extras() ran
            // and Priority= was set. TimeoutUSec= (the field, written during
            // parsing) and Result= always print.
            if self.swap_extras {
                if let Some(Value::Str(w)) = self.values.get("What") {
                    if !w.is_empty() {
                        line("What", w.clone());
                    }
                }
            }
            let priority = match (self.swap_extras, self.values.get("Priority")) {
                (true, Some(Value::I32(p))) => *p,
                _ => -1,
            };
            line("Priority", priority.to_string().into_bytes());
            if self.swap_extras {
                if let Some(Value::Str(o)) = self.values.get("Options") {
                    if !o.is_empty() {
                        line("Options", o.clone());
                    }
                }
            }
            if let Some(text) = self.values.get("TimeoutUSec").and_then(|v| format_value("TimeoutUSec", v)) {
                line("TimeoutUSec", text);
            }
            if let Some(text) = self.values.get("Result").and_then(|v| format_value("Result", v)) {
                line("Result", text);
            }
        }
        if self.name.ends_with(b".mount") {
            // bus_mount_vtable. Where= (property_get_where(), from m->where),
            // What= (property_get_what(), from_fragment), Options=
            // (property_get_options(), from_fragment) and Type=
            // (property_get_type()->mount_get_fstype(), from_fragment) are
            // strings `systemctl show` leaves out when empty — and all four
            // read fields that mount_add_extras() fills, so they print only
            // once the fragment loaded (`mount_extras`). The mode, bool and
            // USec properties (DirectoryMode=, SloppyOptions=, LazyUnmount=,
            // ForceUnmount=, ReadWriteOnly=, TimeoutUSec=) and Result= always
            // print, from their defaults. ControlPID, UID, GID and the
            // ExecMount/ExecUnmount/ExecRemount commands are runtime or exec
            // state, not covered.
            if self.mount_extras {
                for name in ["Where", "What", "Options", "Type"] {
                    if let Some(text) = self.values.get(name).and_then(|v| format_value(name, v)) {
                        line(name, text);
                    }
                }
            }
            for name in ["TimeoutUSec", "DirectoryMode", "SloppyOptions", "LazyUnmount", "ForceUnmount", "ReadWriteOnly", "Result"] {
                if let Some(text) = self.values.get(name).and_then(|v| format_value(name, v)) {
                    line(name, text);
                }
            }
        }
        if self.name.ends_with(b".automount") {
            // bus_automount_vtable. Where= and ExtraOptions= are strings left
            // out when empty; both read fields automount_add_extras() fills
            // (Where= also derived from the name), so they print only once the
            // fragment loaded (`automount_extras`). DirectoryMode=, Result=
            // and TimeoutIdleUSec= always print, from their defaults.
            if self.automount_extras {
                for name in ["Where", "ExtraOptions"] {
                    if let Some(text) = self.values.get(name).and_then(|v| format_value(name, v)) {
                        line(name, text);
                    }
                }
            }
            for name in ["DirectoryMode", "Result", "TimeoutIdleUSec"] {
                if let Some(text) = self.values.get(name).and_then(|v| format_value(name, v)) {
                    line(name, text);
                }
            }
        }
        // The cgroup device and I/O device settings, shown for both services
        // and slices. Each entry is its own `Name=value` line
        // (systemctl-show.c, one `bus_print_property_valuef()` per array
        // element).
        if service || slice {
            // DeviceAllow ("a(ss)"): "path rwm", printed newest first
            // (cgroup_context_add_device_allow() prepends).
            for (path, perms) in self.device_allow.iter().rev() {
                let mut v = path.clone();
                v.push(b' ');
                v.extend_from_slice(&device_permissions_to_string(*perms));
                line("DeviceAllow", v);
            }
            // IODeviceWeight ("a(st)"): "path weight", in file order.
            for (path, weight) in &self.io_device_weights {
                let mut v = path.clone();
                v.push(b' ');
                v.extend_from_slice(weight.to_string().as_bytes());
                line("IODeviceWeight", v);
            }
            // The four IO limit properties ("a(st)"): "path value", one line
            // per entry whose value for the key is not the default
            // (u64::MAX), in the order each path first appeared.
            for (idx, prop) in ["IOReadBandwidthMax", "IOWriteBandwidthMax", "IOReadIOPSMax", "IOWriteIOPSMax"].into_iter().enumerate() {
                for (path, limits) in &self.io_device_limits {
                    if let Some(&v) = limits.get(idx) {
                        if v != u64::MAX {
                            let mut text = path.clone();
                            text.push(b' ');
                            text.extend_from_slice(v.to_string().as_bytes());
                            line(prop, text);
                        }
                    }
                }
            }
            // IODeviceLatencyTargetUSec ("a(st)"): "path <timespan>", in file
            // order, the value a timespan at microsecond accuracy
            // (FORMAT_TIMESPAN(target, 1)).
            for (path, usec) in &self.io_device_latencies {
                let mut v = path.clone();
                v.push(b' ');
                v.extend_from_slice(&crate::timestamp::format_timespan(*usec, 1));
                line("IODeviceLatencyTargetUSec", v);
            }
            // IPAddressAllow/IPAddressDeny ("a(iayu)"): the prefixes of the set
            // joined by spaces on one line, printed only when the set is
            // non-empty (property_get_ip_address_access()).
            for key in ["IPAddressAllow", "IPAddressDeny"] {
                if let Some(Value::Strv(l)) = self.values.get(key) {
                    if !l.is_empty() {
                        line(key, l.join(&b' '));
                    }
                }
            }
            // SocketBindAllow/SocketBindDeny ("a(iiqq)"): one line per item,
            // newest first (the list is stored with the newest at the front).
            for key in ["SocketBindAllow", "SocketBindDeny"] {
                if let Some(Value::Strv(l)) = self.values.get(key) {
                    for item in l {
                        line(key, item.clone());
                    }
                }
            }
            // RestrictNetworkInterfaces ("(bas)"): the interface names joined
            // by spaces, with a leading `~` for a deny list; printed when the
            // flag is an allow list or the set is non-empty.
            {
                let allow = matches!(self.values.get("RestrictNetworkInterfacesIsAllowList"), Some(Value::Bool(true)));
                let ifaces: &[Vec<u8>] = match self.values.get("RestrictNetworkInterfaces") {
                    Some(Value::Strv(l)) => l.as_slice(),
                    _ => &[],
                };
                if allow || !ifaces.is_empty() {
                    let mut v = if allow { Vec::new() } else { b"~".to_vec() };
                    v.extend_from_slice(&ifaces.join(&b' '));
                    line("RestrictNetworkInterfaces", v);
                }
            }
            // BindNetworkInterface ("s"): printed only when set.
            if let Some(Value::Str(s)) = self.values.get("BindNetworkInterface") {
                if !s.is_empty() {
                    line("BindNetworkInterface", s.clone());
                }
            }
            // IPIngressFilterPath/IPEgressFilterPath ("as"): the stored paths
            // joined by spaces on one line, printed only when the list is
            // non-empty (the default string-list property printer, which the
            // differential test exercises without `--all`).
            for key in ["IPIngressFilterPath", "IPEgressFilterPath"] {
                if let Some(Value::Strv(l)) = self.values.get(key) {
                    if !l.is_empty() {
                        line(key, l.join(&b' '));
                    }
                }
            }
            // BPFProgram ("a(ss)"): one `attach:path` line per entry, newest
            // first (cgroup_context_add_bpf_foreign_program() prepends, and
            // property_get_bpf_foreign_program() walks from the head).
            for (attach, path) in &self.bpf_foreign_programs {
                let mut v = attach.clone();
                v.push(b':');
                v.extend_from_slice(path);
                line("BPFProgram", v);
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
        let (level, facility) = context::format_syslog_parts(priority);
        line("SyslogLevel", level);
        line("SyslogFacility", facility);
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
        // RestrictAddressFamilies= (property_get_address_families(),
        // bus-print-properties.c): the line is printed only when the list is
        // an allow list or holds families, with a leading `~` for a deny
        // list and the families (already sorted) joined by spaces.
        {
            let allow = matches!(self.values.get("RestrictAddressFamiliesAllowList"), Some(Value::Bool(true)));
            let families = match self.values.get("RestrictAddressFamilies") {
                Some(Value::Strv(l)) => l.as_slice(),
                _ => &[],
            };
            if allow || !families.is_empty() {
                let mut v = if allow { Vec::new() } else { b"~".to_vec() };
                v.extend_from_slice(&families.join(&b' '));
                line("RestrictAddressFamilies", v);
            }
        }
        // IOUringFilter ("(bas)", property_get_io_uring_filter(),
        // systemctl-show.c): the line is printed only when the filter is an
        // allow list or holds operations, with a leading `~` for a deny list
        // and the operation names (already sorted) joined by spaces.
        {
            let allow = matches!(self.values.get("IOUringFilterAllowList"), Some(Value::Bool(true)));
            let ops = match self.values.get("IOUringFilter") {
                Some(Value::Strv(l)) => l.as_slice(),
                _ => &[],
            };
            if allow || !ops.is_empty() {
                let mut v = if allow { Vec::new() } else { b"~".to_vec() };
                v.extend_from_slice(&ops.join(&b' '));
                line("IOUringFilter", v);
            }
        }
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
        // SmackProcessLabel= ("(bs)"): the label, with a leading "-" when
        // ignorable, and only when it is not empty (systemctl-show.c).
        if let Some((ignore, label)) = &self.smack_process_label {
            if !label.is_empty() {
                let mut v = Vec::new();
                if *ignore {
                    v.push(b'-');
                }
                v.extend_from_slice(label);
                line("SmackProcessLabel", v);
            }
        }
        // LogExtraFields= ("aay"): the valid fields joined with a space
        // (systemctl re-checks each has a "=", a valid field name and is
        // UTF-8; the stored ones already pass, so this is just the join).
        let fields: Vec<&Vec<u8>> = self
            .log_extra_fields
            .iter()
            .filter(|f| {
                !f.contains(&0)
                    && f.iter().position(|&c| c == b'=').is_some_and(|eq| journal_field_valid(f.get(..eq).unwrap_or_default()))
                    && std::str::from_utf8(f).is_ok()
            })
            .collect();
        if !fields.is_empty() {
            line("LogExtraFields", fields.iter().map(|f| f.as_slice()).collect::<Vec<_>>().join(&b' '));
        }
        // LUOSession= ("as") is shown by the generic strv printer, like the
        // other string lists.
        if let Some(text) = self.values.get("LUOSession").and_then(|v| format_value("LUOSession", v)) {
            line("LUOSession", text);
        }
        // OpenFile= ("a(sst)"): one line per entry, in file order.
        for of in &self.open_files {
            line("OpenFile", open_file_to_string(of));
        }
        // BindPaths= / BindReadOnlyPaths= ("a(ssbt)"): the shared list,
        // filtered by read_only, each entry "[-]source[:dest][:rbind]"
        // (systemctl-show.c: a leading "-" when ignore_enoent, ":dest" only
        // when the destination is not empty, ":rbind" when recursive). All
        // the matching entries are joined with a space into one property
        // value, which is left out when there is none (an entry with an
        // empty source is skipped).
        for (prop, read_only) in [("BindPaths", false), ("BindReadOnlyPaths", true)] {
            let mut joined: Vec<u8> = Vec::new();
            for m in self.bind_mounts.iter().filter(|m| m.read_only == read_only && !m.source.is_empty()) {
                if !joined.is_empty() {
                    joined.push(b' ');
                }
                if m.ignore_enoent {
                    joined.push(b'-');
                }
                joined.extend_from_slice(&m.source);
                if !m.destination.is_empty() {
                    joined.push(b':');
                    joined.extend_from_slice(&m.destination);
                }
                if m.recursive {
                    joined.extend_from_slice(b":rbind");
                }
            }
            if !joined.is_empty() {
                line(prop, joined);
            }
        }
        // TemporaryFileSystem= ("a(ss)"): the entries "path[:options]"
        // (systemctl-show.c: ":options" only when they are not empty) joined
        // with a space into one property value, left out when there is none
        // (an entry with an empty path is skipped).
        let mut joined: Vec<u8> = Vec::new();
        for (path, options) in self.temporary_filesystems.iter().filter(|(p, _)| !p.is_empty()) {
            if !joined.is_empty() {
                joined.push(b' ');
            }
            joined.extend_from_slice(path);
            if !options.is_empty() {
                joined.push(b':');
                joined.extend_from_slice(options);
            }
        }
        if !joined.is_empty() {
            line("TemporaryFileSystem", joined);
        }
        // TimerSlackNSec ("t"): the raw nanosecond count, shown only when
        // set (its unset value is the manager's own, via prctl).
        if let Some(text) = self.values.get("TimerSlackNSec").and_then(|v| format_value("TimerSlackNSec", v)) {
            line("TimerSlackNSec", text);
        }
        // StandardInputData ("ay"): the accumulated standard input, rendered
        // Base64-encoded. systemctl omits the line when the array is empty.
        if !self.stdin_data.is_empty() {
            line("StandardInputData", base64mem(&self.stdin_data));
        }
        // The disk-image settings of a service's ExecContext.
        if service {
            // RootHash ("ay"): the hex of the inline root hash bytes, omitted
            // when none (RootHashPath takes a path instead, a plain string).
            if !self.root_hash.is_empty() {
                line("RootHash", hexmem(&self.root_hash));
            }
            if let Some(text) = self.values.get("RootHashPath").and_then(|v| format_value("RootHashPath", v)) {
                line("RootHashPath", text);
            }
            // RootHashSignature ("ay"): Base64 of the signature bytes, omitted
            // when none; RootHashSignaturePath takes a path instead.
            if !self.root_hash_sig.is_empty() {
                line("RootHashSignature", base64mem(&self.root_hash_sig));
            }
            if let Some(text) = self.values.get("RootHashSignaturePath").and_then(|v| format_value("RootHashSignaturePath", v)) {
                line("RootHashSignaturePath", text);
            }
            // RootImageOptions ("a(ss)"): one `partition:options` line per
            // designator, in designator order (property_get_root_image_options).
            for (designator, opts) in &self.root_image_options {
                let mut v = image_policy::designator_to_string(*designator).to_vec();
                v.push(b':');
                v.extend_from_slice(opts);
                line("RootImageOptions", v);
            }
            // MountImages ("a(ssba(ss))") and ExtensionImages ("a(sba(ss))"):
            // one line each, the entries joined with a space. Each entry is
            // "[-]source[:dest]" followed by ":partition:options" for every
            // mount option, as systemctl-show.c renders them.
            let render_image = |img: &ImageMount, with_dest: bool| -> Vec<u8> {
                let mut s: Vec<u8> = Vec::new();
                if img.ignore_enoent {
                    s.push(b'-');
                }
                s.extend_from_slice(&img.source);
                if with_dest {
                    s.push(b':');
                    s.extend_from_slice(&img.destination);
                }
                for (designator, opts) in &img.options {
                    s.push(b':');
                    s.extend_from_slice(image_policy::designator_to_string(*designator));
                    s.push(b':');
                    s.extend_from_slice(opts);
                }
                s
            };
            if !self.mount_images.is_empty() {
                let joined: Vec<Vec<u8>> = self.mount_images.iter().map(|i| render_image(i, true)).collect();
                line("MountImages", joined.join(&b' '));
            }
            if !self.extension_images.is_empty() {
                let joined: Vec<Vec<u8>> = self.extension_images.iter().map(|i| render_image(i, false)).collect();
                line("ExtensionImages", joined.join(&b' '));
            }
            // RootImagePolicy, MountImagePolicy, ExtensionImagePolicy ("s"):
            // the stored canonical policy string, or the service default
            // (image_policy_service) when unset. Always shown for a service.
            for prop in ["RootImagePolicy", "MountImagePolicy", "ExtensionImagePolicy"] {
                let text = match self.values.get(prop) {
                    Some(Value::Str(s)) if !s.is_empty() => s.clone(),
                    _ => image_policy::service_default_string(),
                };
                line(prop, text);
            }
        }
        out
    }

    /// The `errno` `systemctl show` fails with for this unit, when a
    /// property cannot be read: upstream then prints no property at all.
    /// The one case covered is `CPUAffinity=numa` with a node in
    /// `NUMAMask=` whose `cpulist` the host does not have
    /// (`property_get_cpu_affinity()`; docs/upstream-issues.md, entry 42).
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
        let mut names: Vec<String> = vec!["LoadState".to_owned(), "Description".to_owned(), "IgnoreOnIsolate".to_owned(), "Tags".to_owned()];
        names.extend(unit_defaults().iter().map(|(n, _)| (*n).to_owned()));
        if name.ends_with(b".slice") {
            names.extend(slice_defaults().iter().map(|(n, _)| (*n).to_owned()));
            names.push("TasksMax".to_owned());
            // A slice's parent slice (bus_unit_vtable), empty for the root.
            names.push("Slice".to_owned());
            // The cgroup device and I/O device settings (bus_cgroup_vtable).
            names.extend(DEVICE_IO_PROPERTIES.iter().map(|n| (*n).to_owned()));
        }
        if name.ends_with(b".path") {
            for n in ["Unit", "Paths", "MakeDirectory", "DirectoryMode", "Result", "TriggerLimitIntervalUSec", "TriggerLimitBurst"] {
                names.push(n.to_owned());
            }
        }
        if name.ends_with(b".timer") {
            for n in [
                "Unit", "TimersMonotonic", "TimersCalendar", "OnClockChange", "OnTimezoneChange", "Result",
                "AccuracyUSec", "RandomizedDelayUSec", "RandomizedOffsetUSec", "FixedRandomDelay", "Persistent",
                "WakeSystem", "RemainAfterElapse", "DeferReactivation",
            ] {
                names.push(n.to_owned());
            }
        }
        if name.ends_with(b".socket") {
            for n in ["Listen", "Symlinks", "FileDescriptorName"] {
                names.push(n.to_owned());
            }
            // The socket's own options (bus_socket_vtable).
            names.extend(socket_defaults().iter().map(|(n, _)| (*n).to_owned()));
            for n in [
                "BindToDevice", "SocketUser", "SocketGroup", "TCPCongestion", "SmackLabel", "SmackLabelIPIn",
                "SmackLabelIPOut", "XAttrEntryPoint", "XAttrListen", "XAttrAccept", "TriggerLimitIntervalUSec",
                "TriggerLimitBurst", "PollLimitIntervalUSec", "PollLimitBurst",
            ] {
                names.push(n.to_owned());
            }
        }
        if name.ends_with(b".swap") {
            // bus_swap_vtable: the swap's own options. ControlPID, UID, GID
            // and the ExecActivate/ExecDeactivate commands are runtime or
            // exec state, not covered.
            for n in ["What", "Priority", "Options", "TimeoutUSec", "Result"] {
                names.push(n.to_owned());
            }
        }
        if name.ends_with(b".mount") {
            // bus_mount_vtable: the mount's own options. ControlPID, UID, GID,
            // ReloadResult, CleanResult and the ExecMount/ExecUnmount/
            // ExecRemount commands are runtime or exec state, not covered.
            for n in [
                "Where", "What", "Options", "Type", "TimeoutUSec", "DirectoryMode", "SloppyOptions", "LazyUnmount", "ForceUnmount",
                "ReadWriteOnly", "Result",
            ] {
                names.push(n.to_owned());
            }
        }
        if name.ends_with(b".automount") {
            // bus_automount_vtable: the automount's own options.
            for n in ["Where", "ExtraOptions", "DirectoryMode", "Result", "TimeoutIdleUSec"] {
                names.push(n.to_owned());
            }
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
                "SyslogLevel", "SyslogFacility", "CoredumpFilter", "RestrictAddressFamilies", "IOUringFilter",
                "SmackProcessLabel", "LogExtraFields", "LUOSession", "OpenFile", "TimerSlackNSec",
                "BindPaths", "BindReadOnlyPaths", "TemporaryFileSystem", "StandardInputData",
                // Disk images and their policies.
                "RootHash", "RootHashPath", "RootHashSignature", "RootHashSignaturePath", "RootImageOptions",
                "MountImages", "ExtensionImages", "RootImagePolicy", "MountImagePolicy", "ExtensionImagePolicy",
                // The slice the service belongs to (bus_unit_vtable).
                "Slice",
            ] {
                names.push(n.to_owned());
            }
            // The cgroup device and I/O device settings (bus_cgroup_vtable).
            names.extend(DEVICE_IO_PROPERTIES.iter().map(|n| (*n).to_owned()));
            for (hard, soft, _) in RLIMITS {
                names.push((*hard).to_owned());
                names.push((*soft).to_owned());
            }
        }
        names
    }
}
