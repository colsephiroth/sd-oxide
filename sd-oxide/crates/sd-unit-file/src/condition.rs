// SPDX-License-Identifier: LGPL-2.1-or-later
//! Testing `Condition…=` and `Assert…=`, ported from systemd v263's
//! `src/shared/condition.c` and `src/shared/compare-operator.c`.
//!
//! Parsing the settings is in `settings.rs`; this module answers whether a
//! parsed condition holds on this host, and whether a list of them does.
//!
//! # What is here
//!
//! The first part is in `verus!` and has no I/O: the comparison operators
//! ([`parse_compare_operator`], [`test_order`],
//! [`version_or_fnmatch_compare`]), how a list of results becomes one
//! ([`combine`]), how a word of the environment or of the kernel command
//! line answers a parameter ([`assignment_matches`]), and the arithmetic of
//! `ConditionFraction=`. Verus proves that none of it panics, and about
//! [`combine`] that a list only holds if every plain condition held and, if
//! there are triggering ones (`|`), one of them held; see
//! `docs/properties/condition.md`.
//!
//! The second part reads the host, as `facts.rs` does for the specifiers,
//! and is not verified. [`condition_test`] is `condition_test()`, and
//! [`condition_test_list`] is `condition_test_list()` with the log lines
//! upstream writes.
//!
//! # Which conditions are tested
//!
//! Thirty-two of the thirty-seven types: `PathExists`, `PathExistsGlob`,
//! `PathIsDirectory`, `PathIsSymbolicLink`, `PathIsSocket`,
//! `PathIsMountPoint`, `PathIsReadWrite`, `PathIsEncrypted`,
//! `DirectoryNotEmpty`, `FileNotEmpty`, `FileIsExecutable`, `NeedsUpdate`,
//! `KernelModuleLoaded`, `KernelCommandLine`, `Version` (`systemd` and the
//! kernel), `OSRelease`, `MachineTag`, `Environment`, `User`, `Group`,
//! `Host`, `Fraction`, `FirstBoot`, `CPUs`, `Architecture`, `Memory`,
//! `ACPower`, `Firmware`, `Security`, `Capability`, `Credential`,
//! `ControlGroupController`, `MemoryPressure`, `CPUPressure` and
//! `IOPressure`.
//!
//! The others answer [`TestError::NotPorted`], and a list with one of them
//! has no result: `Virtualization`, `CPUFeature`,
//! `Version` for `glibc`, and `Security` for `cvm`. `CPUFeature` and the
//! `Security=cvm` sub-case need the CPUID instruction (or `getauxval`),
//! which cannot be read without `unsafe`; `/proc/cpuinfo` names CPU features
//! by different flags (`pclmul` vs `pclmulqdq`, `fma3` vs `fma`), so
//! `CPUFeature` cannot match upstream faithfully here. `Version=glibc`
//! compares against `gnu_get_libc_version()`, whose value can only be had
//! through an FFI call (`unsafe`) or a helper process, so it is left
//! unported rather than read unfaithfully; its parsing (`test_version_cmp`)
//! is the same as the ported `systemd`/`kernel` arms.
//!
//! # Where this differs from upstream on purpose
//!
//! - user and group names come from `/etc/passwd` and `/etc/group`, not
//!   through NSS, as in `facts.rs`;
//! - the IDs of this process, its groups and its CPU affinity are read from
//!   `/proc/self/status`, where upstream makes the system calls. The
//!   affinity is counted among the CPUs in `/sys/devices/system/cpu/online`,
//!   where `sched_getaffinity()` counts among the active ones; the two
//!   differ while a CPU is being plugged, and where a container shows
//!   another file there; without the file the test is an error;
//! - the host name and the kernel release come from `/proc/sys/kernel/`,
//!   where upstream calls `uname()`, and the default host name, which only
//!   matters while the kernel has none, is always `localhost`
//!   (`$SYSTEMD_DEFAULT_HOSTNAME` and `DEFAULT_HOSTNAME=` are not read);
//! - a file is tested with `stat()` where upstream calls `access(F_OK)`.
//!   `stat()` can set off an automount that `access()` leaves alone; if it
//!   then cannot be mounted, the file is not there for us and is for
//!   upstream;
//! - `PathIsMountPoint` and `PathIsReadWrite` read `/proc/self/mountinfo`
//!   and a canonicalised path where upstream calls `statx()` for
//!   `STATX_ATTR_MOUNT_ROOT` and `statfs()` for `ST_RDONLY`: a path is a
//!   mount point when its real path is a mount's mount point (or resolves
//!   to the root inode), and read-only when the mount it lies under is
//!   marked `ro`. The result matches a modern kernel's `statx` attribute
//!   and the `statfs` flag;
//! - `PathIsEncrypted` walks `/sys/dev/block/…/dm/uuid` and `slaves/`, as
//!   upstream does, but reaches the device through the `st_dev` of a
//!   `lstat()` rather than opening the path; a `btrfs` file system whose
//!   backing device upstream finds through an ioctl is treated as having no
//!   block device (so, as not encrypted). This is why it is `partial`;
//! - patterns are matched as glibc 2.39 does in the "C" locale
//!   (`sd_verified::fnmatch`). Upstream's manager runs in the locale of
//!   its environment, where `?` can stand for one character of UTF-8.
//! - `Architecture` reads `/proc/sys/kernel/arch` where upstream calls
//!   `uname()`, as `facts.rs` does for `%a`; a `personality()` that changes
//!   `uname()`'s machine is not seen;
//! - `Memory` uses the same `physical_memory()` as the memory-scale
//!   settings: it reads `MemTotal` of `/proc/meminfo` where upstream
//!   multiplies `sysconf(_SC_PHYS_PAGES)` by the page size (the two agree
//!   whenever `MemTotal` is a whole number of pages) and caps by the
//!   unified `/sys/fs/cgroup/memory.max` where upstream caps by the root
//!   control group's, so it is `partial`;
//! - `ACPower` and `Firmware` read `/sys` directly, as upstream does, with
//!   no condition root to redirect them. This environment has no power
//!   supply and no firmware of its own, so `on_ac_power()` is only ever
//!   observed to return `true` (its discharging-battery and USB-C
//!   source-mode branches are never reached) and every `Firmware` sub-case
//!   is only ever observed `false`. Both are tested against the host but
//!   reach only one outcome here, so neither is counted among the types the
//!   differential test proves reach both answers.
//! - `Capability` reads the bounding set from `/proc/self/status` (`CapBnd`)
//!   where upstream reads it through `pidref_get_capability()`, and only the
//!   capability names the reference 263 was compiled with are known by name
//!   (numbers always work);
//! - `ControlGroupController` reads `/proc/1/cgroup` and the root cgroup's
//!   `cgroup.controllers` as `cg_mask_supported()` does; on a host whose
//!   `/sys/fs/cgroup` is not the unified hierarchy (as here) that file is
//!   absent, so every controller but `v2`/`v1` is an error, matching
//!   upstream;
//! - `Credential` tests existence with `lstat()` where upstream calls
//!   `access_nofollow(F_OK)`; it searches `$CREDENTIALS_DIRECTORY`,
//!   `$ENCRYPTED_CREDENTIALS_DIRECTORY` and, depending on the manager scope,
//!   either the system credential stores or the user scope's stores (the
//!   configuration directory `$XDG_CONFIG_HOME`/`$HOME/.config`, the runtime
//!   directory `$XDG_RUNTIME_DIR`, and the private library directory
//!   `$HOME/.local/lib`); the passwd fallback for `$HOME` is not ported;
//! - `Security` detectors read `/sys` as upstream does: `selinux` approximates
//!   `libselinux`'s `is_selinux_enabled()` by whether `selinuxfs` is mounted
//!   (the library is not called), `apparmor` and `audit` follow the reference
//!   build's `HAVE_APPARMOR=0`/`HAVE_AUDIT=0` (compiled out to false),
//!   `uefi-secureboot`/`tpm2`/`measured-uki` are gated by `is_efi_boot()` and
//!   the TPM subsystem, which are absent here. This environment has none of
//!   the security modules, EFI firmware or a TPM, so every sub-case but
//!   `measured-os` is only ever observed `false`; `measured-os` reaches both
//!   outcomes through `$SYSTEMD_FORCE_MEASURE` and the
//!   `systemd.tpm2_measured_os` kernel command line, so `Security` is counted
//!   among the types the differential test proves reach both answers;
//!
//! To check: `tools/verus.sh`, and `tests/condition_differential.rs`
//! against `systemd-analyze condition` of v263.
// Verus proves the indexing in bounds and wants its own shapes of loops.
#![allow(
    clippy::indexing_slicing,
    clippy::assign_op_pattern,
    clippy::manual_range_contains,
    clippy::collapsible_else_if,
    clippy::collapsible_if,
    clippy::needless_return,
    clippy::needless_range_loop,
    clippy::if_same_then_else,
    clippy::byte_char_slices
)]

use crate::facts::{self, Getenv};
use crate::resolve::Scope;
use crate::settings::Condition;
use crate::words::{self, ExtractFlags, WHITESPACE};
use crate::{env, env_file, parse, path, percent};
use sd_verified::bytes::bytes_eq;
use sd_verified::fnmatch::fnmatch;
use sd_verified::hmac::hmac_sha256;
use sd_verified::vercmp::strverscmp_improved;
use std::collections::BTreeMap;
use std::ffi::OsStr;
use std::fs;
use std::io;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::{FileTypeExt, MetadataExt, PermissionsExt};
use std::path::{Path, PathBuf};
use vstd::prelude::*;

verus! {

pub const EINVAL: i32 = 22;

/// `CompareOperator`
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CompareOperator {
    /// `$=`
    FnmatchEqual,
    /// `!$=`
    FnmatchUnequal,
    /// `=` with `COMPARE_EQUAL_BY_STRING`
    StringEqual,
    /// `!=` with `COMPARE_EQUAL_BY_STRING`
    StringUnequal,
    Lower,
    LowerOrEqual,
    Equal,
    Unequal,
    GreaterOrEqual,
    Greater,
}

/// `CompareOperatorParseFlags`
#[derive(Clone, Copy)]
pub struct CompareFlags {
    /// `COMPARE_ALLOW_FNMATCH`
    pub allow_fnmatch: bool,
    /// `COMPARE_EQUAL_BY_STRING`
    pub equal_by_string: bool,
    /// `COMPARE_ALLOW_TEXTUAL`
    pub allow_textual: bool,
}

/// `s[i]` of a C string: NUL at the end and after it.
fn at(s: &[u8], i: usize) -> (c: u8)
    ensures
        c == (if i < s.len() { s[i as int] } else { 0u8 }),
{
    if i < s.len() {
        s[i]
    } else {
        0
    }
}

/// `parse_compare_operator()`: the operator `s` starts with at `p` and the
/// index after it. `None` is upstream's `_COMPARE_OPERATOR_INVALID`, where
/// the cursor stays.
// port: src/shared/compare-operator.c parse_compare_operator tested=condition_differential
pub fn parse_compare_operator(s: &[u8], p: usize, flags: CompareFlags) -> (r: Option<(CompareOperator, usize)>)
    requires
        p <= s.len(),
    ensures
        match r {
            Some((_, q)) => p < q && q <= p + 3 && q <= s.len(),
            None => true,
        },
{
    let c0 = at(s, p);
    if c0 == 0 {
        return None;
    }
    let c1 = at(s, p + 1);
    if c0 == 36 && c1 == 61 {
        // "$="
        return if flags.allow_fnmatch {
            Some((CompareOperator::FnmatchEqual, p + 2))
        } else {
            None
        };
    }
    if c0 == 33 && c1 == 36 && p + 2 < s.len() && s[p + 2] == 61 {
        // "!$="
        return if flags.allow_fnmatch {
            Some((CompareOperator::FnmatchUnequal, p + 3))
        } else {
            None
        };
    }
    if c0 == 60 && c1 == 62 {
        return Some((CompareOperator::Unequal, p + 2));
    }
    if c0 == 60 && c1 == 61 {
        return Some((CompareOperator::LowerOrEqual, p + 2));
    }
    if c0 == 62 && c1 == 61 {
        return Some((CompareOperator::GreaterOrEqual, p + 2));
    }
    if c0 == 60 {
        return Some((CompareOperator::Lower, p + 1));
    }
    if c0 == 62 {
        return Some((CompareOperator::Greater, p + 1));
    }
    if c0 == 61 && c1 == 61 {
        return Some((CompareOperator::Equal, p + 2));
    }
    if c0 == 61 {
        return if flags.equal_by_string {
            Some((CompareOperator::StringEqual, p + 1))
        } else {
            Some((CompareOperator::Equal, p + 1))
        };
    }
    if c0 == 33 && c1 == 61 {
        return if flags.equal_by_string {
            Some((CompareOperator::StringUnequal, p + 2))
        } else {
            Some((CompareOperator::Unequal, p + 2))
        };
    }
    if !flags.allow_textual {
        // "lt" and its like without COMPARE_ALLOW_TEXTUAL are invalid.
        return None;
    }
    if c0 == 108 && c1 == 116 {
        return Some((CompareOperator::Lower, p + 2));
    }
    if c0 == 108 && c1 == 101 {
        return Some((CompareOperator::LowerOrEqual, p + 2));
    }
    if c0 == 101 && c1 == 113 {
        return Some((CompareOperator::Equal, p + 2));
    }
    if c0 == 110 && c1 == 101 {
        return Some((CompareOperator::Unequal, p + 2));
    }
    if c0 == 103 && c1 == 101 {
        return Some((CompareOperator::GreaterOrEqual, p + 2));
    }
    if c0 == 103 && c1 == 116 {
        return Some((CompareOperator::Greater, p + 2));
    }
    None
}

/// `test_order()`: whether an order `k` (negative, zero, positive)
/// satisfies `op`; `-EINVAL` for an operator that is not about order.
// port: src/shared/compare-operator.c test_order tested=condition_differential
pub fn test_order(k: i32, op: CompareOperator) -> (r: Result<bool, i32>)
    ensures
        r matches Err(e) ==> e == EINVAL,
{
    match op {
        CompareOperator::Lower => Ok(k < 0),
        CompareOperator::LowerOrEqual => Ok(k <= 0),
        CompareOperator::Equal => Ok(k == 0),
        CompareOperator::Unequal => Ok(k != 0),
        CompareOperator::GreaterOrEqual => Ok(k >= 0),
        CompareOperator::Greater => Ok(k > 0),
        _ => Err(EINVAL),
    }
}

/// `version_or_fnmatch_compare()`: `a` against `b` as strings, with `b` as
/// a pattern, or as versions.
// port: src/shared/compare-operator.c version_or_fnmatch_compare tested=condition_differential
pub fn version_or_fnmatch_compare(op: CompareOperator, a: &[u8], b: &[u8]) -> (r: Result<bool, i32>)
    ensures
        r matches Err(e) ==> e == EINVAL,
{
    match op {
        CompareOperator::StringEqual => Ok(bytes_eq(a, b)),
        CompareOperator::StringUnequal => Ok(!bytes_eq(a, b)),
        CompareOperator::FnmatchEqual => Ok(fnmatch(b, a, false)),
        CompareOperator::FnmatchUnequal => Ok(!fnmatch(b, a, false)),
        _ => test_order(strverscmp_improved(a, b), op),
    }
}

/// What testing one condition of a list gave: `result` is negative for an
/// `errno`, zero for false and positive for true, after `!` is applied.
#[derive(Clone, Copy, Debug)]
pub struct Tested {
    pub trigger: bool,
    pub result: i32,
}

/// The first `n` results hold no plain condition that failed or could not
/// be tested.
pub open spec fn plain_all_true(l: Seq<Tested>, n: int) -> bool {
    forall|i: int| #![auto] 0 <= i < n ==> !l[i].trigger ==> l[i].result > 0
}

/// One of the first `n` results is a triggering condition.
pub open spec fn has_trigger(l: Seq<Tested>, n: int) -> bool {
    exists|i: int| #![auto] 0 <= i < n && l[i].trigger
}

/// One of the first `n` results is a triggering condition that held.
pub open spec fn trigger_held(l: Seq<Tested>, n: int) -> bool {
    exists|i: int| #![auto] 0 <= i < n && l[i].trigger && l[i].result > 0
}

/// `condition_test_list_impl()` on the results of the conditions, in the
/// order they are tested: positive if the list holds, zero if it does not,
/// negative for the `errno` of a condition that could not be tested.
///
/// The list holds if all plain conditions hold and, when there are
/// triggering ones, one of those does. The first plain condition that is
/// false ends the list; upstream does not test the ones after it, and
/// neither does the caller here.
// port: src/shared/condition.c condition_test_list_impl tested=condition_differential
pub fn combine(l: &[Tested]) -> (r: i32)
    ensures
        r > 0 ==> plain_all_true(l@, l.len() as int),
        r > 0 ==> has_trigger(l@, l.len() as int) ==> trigger_held(l@, l.len() as int),
        l.len() == 0 ==> r > 0,
{
    let mut non_trigger_error: i32 = 0;
    let mut trigger_error: i32 = 0;
    let mut any_trigger = false;
    let mut trigger_success = false;
    let mut i: usize = 0;
    while i < l.len()
        invariant
            i <= l.len(),
            non_trigger_error <= 0,
            trigger_error <= 0,
            i == 0 ==> non_trigger_error == 0 && !any_trigger,
            non_trigger_error == 0 ==> plain_all_true(l@, i as int),
            any_trigger == has_trigger(l@, i as int),
            trigger_success ==> trigger_held(l@, i as int),
        decreases l.len() - i,
    {
        let c = l[i];
        let r = c.result;
        proof {
            if c.trigger {
                assert(l@[i as int].trigger);
            } else {
                assert(has_trigger(l@, i + 1) ==> has_trigger(l@, i as int));
            }
        }
        if r < 0 {
            // RET_GATHER(): the first error is kept.
            if c.trigger {
                if trigger_error >= 0 {
                    trigger_error = r;
                }
            } else {
                if non_trigger_error >= 0 {
                    non_trigger_error = r;
                }
            }
        } else if !c.trigger && r == 0 {
            return 0;
        } else if c.trigger && r > 0 {
            trigger_success = true;
            assert(l@[i as int].trigger && l@[i as int].result > 0);
        }
        any_trigger = any_trigger || c.trigger;
        i = i + 1;
    }
    if !any_trigger || trigger_success {
        if non_trigger_error < 0 {
            non_trigger_error
        } else {
            1
        }
    } else {
        trigger_error
    }
}

/// `condition_test_impl()`: the result of a test (negative for an `errno`,
/// positive for true) with the `!` of the condition applied.
// port: src/shared/condition.c condition_test_impl tested=condition_differential
pub fn apply_negate(r: i32, negate: bool) -> (b: i32)
    ensures
        r < 0 ==> b == r,
        r >= 0 ==> (b == 1 <==> ((r > 0) != negate)),
        r >= 0 ==> b == 0 || b == 1,
{
    if r < 0 {
        r
    } else if (r > 0) != negate {
        1
    } else {
        0
    }
}

/// How `ConditionEnvironment=` and `ConditionKernelCommandLine=` compare a
/// word with the parameter: with a `=` in the parameter the whole word must
/// be it, without one the word must be the parameter or go on with `=`.
// port: src/shared/condition.c condition_test_environment tested=condition_differential
// port: src/shared/condition.c condition_test_kernel_command_line tested=condition_differential
pub fn assignment_matches(word: &[u8], parameter: &[u8]) -> bool {
    let mut equal = false;
    let mut i: usize = 0;
    while i < parameter.len()
        invariant
            i <= parameter.len(),
        decreases parameter.len() - i,
    {
        if parameter[i] == 61 {
            equal = true;
        }
        i = i + 1;
    }
    if equal {
        return bytes_eq(word, parameter);
    }
    if word.len() < parameter.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < parameter.len()
        invariant
            i <= parameter.len() <= word.len(),
        decreases parameter.len() - i,
    {
        if word[i] != parameter[i] {
            return false;
        }
        i = i + 1;
    }
    word.len() == parameter.len() || word[parameter.len()] == 61
}

/// `condition_fraction_value()`: where the machine `machine_id` falls for
/// the text `text`, evenly spread over the `u32` values: the first four
/// bytes, little endian, of HMAC-SHA256 with the machine ID as the key.
// port: src/shared/condition.c condition_fraction_value tested=condition_differential
pub fn condition_fraction_value(machine_id: &[u8; 16], text: &[u8]) -> u32 {
    let digest = hmac_sha256(machine_id.as_slice(), text);
    (digest[0] as u32) | ((digest[1] as u32) << 8) | ((digest[2] as u32) << 16) | ((digest[3] as u32) << 24)
}

} // verus!

// ---------------------------------------------------------------------------
// The tests that read the host. Not verified.
// ---------------------------------------------------------------------------

const EPERM: i32 = 1;
const ENOENT: i32 = 2;
const ESRCH: i32 = 3;
const EACCES: i32 = 13;
const ENOTDIR: i32 = 20;
const ELOOP: i32 = 40;
const EUNATCH: i32 = 49;
const ENODATA: i32 = 61;
const EBADMSG: i32 = 74;
const ERANGE: i32 = 34;

/// `STRINGIFY(PROJECT_VERSION)`: the version `ConditionVersion=systemd…`
/// compares with.
pub const PROJECT_VERSION: &[u8] = b"263";
/// `SYSTEM_UID_MAX`, a build option upstream; `ConditionUser=@system`.
const SYSTEM_UID_MAX: u32 = 999;
/// `UID_NOBODY`, `GID_NOBODY`
const NOBODY: u32 = 65534;
/// `NOBODY_USER_NAME`, `NOBODY_GROUP_NAME`: build options upstream.
const NOBODY_NAME: &[u8] = b"nobody";
/// `FALLBACK_HOSTNAME`, a build option upstream.
const FALLBACK_HOSTNAME: &[u8] = b"localhost";
/// `OBJECT_TAGS_MAX`
const OBJECT_TAGS_MAX: usize = 1024;
/// `COMPARE_OPERATOR_WITH_FNMATCH_CHARS`
const COMPARE_OPERATOR_WITH_FNMATCH_CHARS: &[u8] = b"!<=>$";

/// Why a condition has no answer.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TestError {
    /// The test failed with this `errno`, as upstream's does.
    Errno(i32),
    /// This type of condition, or this form of it, is not ported yet.
    NotPorted,
}

impl From<i32> for TestError {
    fn from(e: i32) -> TestError {
        TestError::Errno(e)
    }
}

/// What the tests need to know about who asks.
pub struct Host<'a> {
    /// The manager's scope.
    pub scope: Scope,
    /// How to read an environment variable of this process.
    pub getenv: Getenv<'a>,
    /// The environment `ConditionEnvironment=` looks at: the manager's,
    /// as `NAME=value`.
    pub environment: &'a [Vec<u8>],
}

fn errno(e: &io::Error) -> i32 {
    e.raw_os_error().unwrap_or(EINVAL)
}

fn to_path(bytes: &[u8]) -> &Path {
    Path::new(OsStr::from_bytes(bytes))
}

fn first_line(file: &str) -> Option<Vec<u8>> {
    let mut v = fs::read(file).ok()?;
    if let Some(i) = v.iter().position(|&c| c == b'\n') {
        v.truncate(i);
    }
    Some(v)
}

/// A field of `/proc/self/status`: the text after `Name:`.
fn status_field(name: &str) -> Option<String> {
    // The name of the process is in there, and need not be UTF-8.
    let status = fs::read("/proc/self/status").ok()?;
    String::from_utf8_lossy(&status).lines().find_map(|l| l.strip_prefix(name)?.strip_prefix(':').map(|v| v.trim().to_owned()))
}

/// The numbers of a field of `/proc/self/status`. An error where they
/// cannot be read: `getuid()` and its like do not fail, and nobody must be
/// taken for root because `/proc` is not there.
fn status_ids(name: &str) -> Result<Vec<u32>, TestError> {
    let field = status_field(name).ok_or(TestError::Errno(ENOENT))?;
    field.split_whitespace().map(|n| n.parse().map_err(|_| TestError::Errno(EINVAL))).collect()
}

/// The real and the effective ID in the field `Uid` or `Gid`.
fn status_real_and_effective(name: &str) -> Result<(u32, u32), TestError> {
    match status_ids(name)?.as_slice() {
        [first, second, ..] => Ok((*first, *second)),
        _ => Err(TestError::Errno(EINVAL)),
    }
}

/// `strstrip()`
fn strstrip(s: &[u8]) -> &[u8] {
    let start = s.iter().position(|c| !WHITESPACE.contains(c)).unwrap_or(s.len());
    let end = s.iter().rposition(|c| !WHITESPACE.contains(c)).map_or(start, |i| i + 1);
    s.get(start..end).unwrap_or_default()
}

/// `extract_first_word()` with every failure as `-EINVAL`, which is what
/// upstream's returns for the flags used here.
fn next_word(p: &mut Option<&[u8]>, separators: Option<&[u8]>, flags: ExtractFlags) -> Result<Option<Vec<u8>>, TestError> {
    words::extract_first_word(p, separators, flags).map_err(|_| TestError::Errno(EINVAL))
}

const FNMATCH_OR_STRING: CompareFlags = CompareFlags { allow_fnmatch: true, equal_by_string: true, allow_textual: false };
const ORDER_ONLY: CompareFlags = CompareFlags { allow_fnmatch: false, equal_by_string: false, allow_textual: false };

// -- The container, for the kernel command line and the product UUID --------

/// `detect_container() > 0`, without telling which container manager it
/// is: OpenVZ, WSL, proot, what the container manager or PID 1 left in
/// `/run`, `$container` of PID 1, the files of podman and docker, and at
/// last a PID namespace that is not the first.
// port: src/basic/virt.c detect_container partial
fn in_container(host: &Host) -> Result<bool, i32> {
    let exists = |p: &str| match fs::metadata(p) {
        Ok(_) => Ok(()),
        Err(e) => Err(errno(&e)),
    };
    if exists("/proc/vz").is_ok() && exists("/proc/bc") == Err(ENOENT) {
        return Ok(true);
    }
    if let Some(release) = first_line("/proc/sys/kernel/osrelease") {
        let has = |needle: &[u8]| release.windows(needle.len()).any(|w| w == needle);
        if has(b"Microsoft") || has(b"WSL") {
            return Ok(true);
        }
    }
    if let Some(tracer) = status_field("TracerPid") {
        if tracer != "0" {
            if let Ok(pid) = tracer.parse::<u32>() {
                if first_line(&format!("/proc/{pid}/comm")).is_some_and(|c| c.starts_with(b"proot")) {
                    return Ok(true);
                }
            }
        }
    }
    // read_one_line_file() > 0: the file is not empty.
    let left_by = |file: &str| match fs::read(file) {
        Ok(c) => Ok(!c.is_empty()),
        Err(e) if errno(&e) == ENOENT => Ok(false),
        Err(e) => Err(errno(&e)),
    };
    if left_by("/run/host/container-manager")? {
        return Ok(true);
    }
    let files = || exists("/run/.containerenv").is_ok() || exists("/.dockerenv").is_ok();
    let pid_namespace = || fs::metadata("/proc/self/ns/pid").is_ok_and(|m| m.ino() != 0xEFFF_FFFC);
    if std::process::id() == 1 {
        return Ok(match (host.getenv)("container") {
            None => files() || pid_namespace(),
            Some(e) => !e.is_empty(),
        });
    }
    if left_by("/run/systemd/container")? {
        return Ok(true);
    }
    if let Ok(environ) = fs::read("/proc/1/environ") {
        if environ.split(|&c| c == 0).any(|v| v.starts_with(b"container=")) {
            return Ok(true);
        }
    }
    Ok(files() || pid_namespace())
}

/// `proc_cmdline_strv()`: the words of the kernel command line;
/// `$SYSTEMD_PROC_CMDLINE` in its place if set, and in a container the
/// arguments of PID 1.
// port: src/basic/proc-cmdline.c proc_cmdline_strv tested=condition_differential
// port: src/basic/proc-cmdline.c proc_cmdline_strv_internal partial
fn proc_cmdline_strv(host: &Host) -> Result<Vec<Vec<u8>>, i32> {
    let split = |s: &[u8]| {
        // A C string: it ends at a NUL.
        let s = s.split(|&c| c == 0).next().unwrap_or_default();
        let flags = ExtractFlags::UNQUOTE | ExtractFlags::RELAX | ExtractFlags::RETAIN_ESCAPE;
        words::split_words(s, None, flags).map_err(|_| EINVAL)
    };
    if let Some(e) = (host.getenv)("SYSTEMD_PROC_CMDLINE") {
        return split(&e);
    }
    if in_container(host).unwrap_or(false) {
        // pid_get_cmdline_strv(1)
        let mut raw = match fs::read("/proc/1/cmdline") {
            Ok(c) => c,
            Err(e) if errno(&e) == ENOENT => return Err(ESRCH),
            Err(e) => return Err(errno(&e)),
        };
        if raw.is_empty() {
            return Err(ENOENT);
        }
        while raw.last() == Some(&0) {
            raw.pop();
        }
        if raw.is_empty() {
            return Ok(Vec::new());
        }
        return Ok(raw.split(|&c| c == 0).map(<[u8]>::to_vec).collect());
    }
    match fs::read("/proc/cmdline") {
        Ok(c) if c.contains(&0) => Err(EBADMSG),
        Ok(c) => split(&c),
        Err(e) => Err(errno(&e)),
    }
}

// -- The tests ----------------------------------------------------------------

fn test_kernel_command_line(parameter: &[u8], host: &Host) -> Result<bool, TestError> {
    let args = proc_cmdline_strv(host)?;
    Ok(args.iter().any(|word| assignment_matches(word, parameter)))
}

/// `condition_test_version_cmp()`: every expression of `condition` (an
/// operator and a version or pattern) holds for `ver`.
// port: src/shared/condition.c condition_test_version_cmp tested=condition_differential
fn test_version_cmp(condition: Option<&[u8]>, ver: &[u8]) -> Result<bool, TestError> {
    let mut p = condition;
    let mut first = true;
    loop {
        let Some(word) = next_word(&mut p, None, ExtractFlags::UNQUOTE)? else {
            return Ok(true);
        };
        let s = strstrip(&word);
        // No prefix? Then treat as glob string
        let (operator, at) = parse_compare_operator(s, 0, FNMATCH_OR_STRING).unwrap_or((CompareOperator::FnmatchEqual, 0));
        let s = s.get(at..).unwrap_or_default();
        let s = s.get(s.iter().position(|c| !WHITESPACE.contains(c)).unwrap_or(s.len())..).unwrap_or_default();
        let separate;
        let s = if s.is_empty() {
            if !first {
                return Err(TestError::Errno(EINVAL));
            }
            // For backwards compatibility, allow whitespace between the
            // operator and value, without quoting, but only in the first
            // expression.
            separate = next_word(&mut p, None, ExtractFlags::NONE)?.ok_or(TestError::Errno(EINVAL))?;
            separate.as_slice()
        } else {
            s
        };
        if !version_or_fnmatch_compare(operator, ver, s)? {
            return Ok(false);
        }
        first = false;
    }
}

// port: src/shared/condition.c condition_test_version partial
fn test_version(parameter: &[u8]) -> Result<bool, TestError> {
    // An empty condition is considered true.
    if parameter.is_empty() {
        return Ok(true);
    }
    let mut p = Some(parameter);
    let separators = [COMPARE_OPERATOR_WITH_FNMATCH_CHARS, WHITESPACE].concat();
    let flags = ExtractFlags::DONT_COALESCE_SEPARATORS | ExtractFlags::RETAIN_SEPARATORS;
    let word = next_word(&mut p, Some(&separators), flags)?.ok_or(TestError::Errno(EINVAL))?;
    if word == b"systemd" {
        return test_version_cmp(p, PROJECT_VERSION);
    }
    if word == b"glibc" {
        // gnu_get_libc_version() has no file to read it from.
        return Err(TestError::NotPorted);
    }
    // if no predicate has been set, default to "kernel" and use the whole
    // parameter as condition
    if word != b"kernel" {
        p = Some(parameter);
    }
    let release = first_line("/proc/sys/kernel/osrelease").unwrap_or_default();
    test_version_cmp(p, &release)
}

// port: src/shared/condition.c condition_test_osrelease tested=condition_differential
fn test_osrelease(parameter: &[u8], host: &Host) -> Result<bool, TestError> {
    let mut rest = Some(parameter);
    loop {
        let Some(condition) = next_word(&mut rest, None, ExtractFlags::UNQUOTE)? else {
            return Ok(true);
        };
        // parse_compare_operator() needs the string to start with the comparators
        let mut word = Some(condition.as_slice());
        let key = next_word(&mut word, Some(COMPARE_OPERATOR_WITH_FNMATCH_CHARS), ExtractFlags::RETAIN_SEPARATORS)?;
        // The os-release spec mandates env-var-like key names
        let (Some(key), Some(word)) = (key, word.filter(|w| !w.is_empty())) else {
            return Err(TestError::Errno(EINVAL));
        };
        if !env::name_is_valid(&key) {
            return Err(TestError::Errno(EINVAL));
        }
        // Do not allow whitespace after the separator, as that's not a valid os-release format
        let Some((operator, at)) = parse_compare_operator(word, 0, FNMATCH_OR_STRING) else {
            return Err(TestError::Errno(EINVAL));
        };
        let value = word.get(at..).unwrap_or_default();
        if value.first().is_none_or(|c| WHITESPACE.contains(c)) {
            return Err(TestError::Errno(EINVAL));
        }
        // parse_os_release(): a missing file is -ENOENT here.
        let file = facts::os_release(host.getenv, None).map_err(|e| if e == EUNATCH { ENOENT } else { e })?;
        // If not found, use "". This means that missing and empty
        // assignments in the file have the same result.
        let actual = env_file::last_value(&file, &key).map_err(|()| EINVAL)?.unwrap_or_default();
        if !version_or_fnmatch_compare(operator, &actual, value)? {
            return Ok(false);
        }
    }
}

/// `object_tag_is_valid()`
// port: src/shared/object-tags.c object_tag_is_valid tested=condition_differential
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

// port: src/shared/condition.c condition_test_machine_tag tested=condition_differential
fn test_machine_tag(parameter: &[u8], host: &Host) -> bool {
    let file = (host.getenv)("SYSTEMD_ETC_MACHINE_INFO").unwrap_or_else(|| b"/etc/machine-info".to_vec());
    let contents = match fs::read(to_path(&file)) {
        Ok(c) if c.contains(&0) => return false,
        Ok(c) => c,
        Err(e) if errno(&e) == ENOENT => return false,
        Err(_) => return false,
    };
    let Ok(Some(tags)) = env_file::last_value(&contents, b"TAGS") else {
        return false;
    };
    // machine_tags_from_string(graceful): invalid tags are dropped, and of
    // the tags with one key the last one stays.
    let Ok(list) = words::split_words(&tags, Some(b":"), ExtractFlags::RETAIN_ESCAPE) else {
        return false;
    };
    let mut by_key: BTreeMap<Vec<u8>, Vec<u8>> = BTreeMap::new();
    for tag in list {
        if !object_tag_is_valid(&tag) {
            continue;
        }
        // object_tag_key(): up to and including the first `=`, so that a
        // bare tag and an assignment of the same name are two tags.
        let key = tag.split_inclusive(|&c| c == b'=').next().unwrap_or_default().to_vec();
        by_key.insert(key, tag);
        if by_key.len() > OBJECT_TAGS_MAX {
            return false;
        }
    }
    by_key.values().any(|tag| fnmatch(parameter, tag, false))
}

/// The ID a name has in `/etc/passwd` or `/etc/group`.
fn database_id(file: &str, name: &[u8]) -> Option<u32> {
    fs::read(file).ok()?.split(|&c| c == b'\n').find_map(|line| {
        let mut fields = line.split(|&c| c == b':');
        (fields.next() == Some(name)).then(|| fields.nth(1).and_then(|id| parse::parse_uid(id).ok()))
    })?
}

// port: src/shared/condition.c condition_test_user partial
fn test_user(parameter: &[u8], host: &Host) -> Result<bool, TestError> {
    let (uid, euid) = status_real_and_effective("Uid")?;
    let either = |id: u32| uid == id || euid == id;
    // Do the quick&easy comparisons first, and only parse the UID later.
    if parameter == b"root" {
        return Ok(either(0));
    }
    if parameter == NOBODY_NAME {
        return Ok(either(NOBODY));
    }
    if parameter == b"@system" {
        return Ok(uid <= SYSTEM_UID_MAX || euid <= SYSTEM_UID_MAX);
    }
    if let Ok(id) = parse::parse_uid(parameter) {
        return Ok(either(id));
    }
    if std::process::id() == 1 {
        return Ok(false);
    }
    // getusername_malloc()
    let username = (host.getenv)("USER").unwrap_or_else(|| facts::id_to_name("/etc/passwd", uid));
    if username == parameter {
        return Ok(true);
    }
    // get_user_creds(): "root" and "nobody" were answered above, and a
    // number is not a name.
    Ok(database_id("/etc/passwd", parameter).is_some_and(either))
}

// port: src/shared/condition.c condition_test_group partial
fn test_group(parameter: &[u8]) -> Result<bool, TestError> {
    // in_gid()
    let in_gid = |id: u32| -> Result<bool, TestError> {
        let (gid, egid) = status_real_and_effective("Gid")?;
        Ok(gid == id || egid == id || status_ids("Groups")?.contains(&id))
    };
    if let Ok(id) = parse::parse_uid(parameter) {
        return in_gid(id);
    }
    // Avoid any NSS lookups if we are PID1
    if std::process::id() == 1 {
        return Ok(parameter == b"root");
    }
    // in_group(), get_group_creds()
    if parameter == b"root" {
        return in_gid(0);
    }
    if parameter == NOBODY_NAME && facts::synthesize_nobody() {
        return in_gid(NOBODY);
    }
    match database_id("/etc/group", parameter) {
        Some(id) => in_gid(id),
        None => Ok(false),
    }
}

/// `sd_id128_get_machine()`
fn machine_id() -> Result<[u8; 16], i32> {
    let contents = fs::read("/etc/machine-id").map_err(|e| errno(&e))?;
    let hex = facts::id128_read(&contents, false)?;
    facts::id128_from_string(&hex).ok_or(EINVAL)
}

// port: src/shared/condition.c condition_test_host partial
fn test_host(parameter: &[u8], host: &Host) -> bool {
    if let Some(x) = facts::id128_from_string(parameter) {
        // If this is a UUID, check if this matches the machine ID, boot ID
        // or product UUID
        let read = |file: &str, uuid: bool| {
            let contents = fs::read(file).map_err(|e| errno(&e))?;
            facts::id128_from_string(&facts::id128_read(&contents, uuid)?).ok_or(EINVAL)
        };
        if machine_id() == Ok(x) || read("/proc/sys/kernel/random/boot_id", true) == Ok(x) {
            return true;
        }
        // id128_get_product(): not in a container, where it is the host's.
        if in_container(host) == Ok(false) {
            let mut product = Err(ENOENT);
            for file in ["/sys/class/dmi/id/product_uuid", "/proc/device-tree/vm,uuid", "/sys/hypervisor/uuid"] {
                product = read(file, true);
                if product != Err(ENOENT) {
                    break;
                }
            }
            if product == Ok(x) && x != [0xff; 16] {
                return true;
            }
        }
        // Fall through, also allow setups where people set hostnames to
        // UUIDs.
    }
    // gethostname_malloc()
    let mut name = first_line("/proc/sys/kernel/hostname").unwrap_or_default();
    if name.is_empty() || name == b"(none)" {
        name = FALLBACK_HOSTNAME.to_vec();
    }
    fnmatch(parameter, &name, true)
}

// port: src/shared/condition.c condition_test_fraction tested=condition_differential
fn test_fraction(parameter: &[u8]) -> Result<bool, TestError> {
    // "[TAG ]PERCENT"
    let mut p = Some(parameter);
    let first = next_word(&mut p, None, ExtractFlags::NONE)?.ok_or(TestError::Errno(EINVAL))?;
    let second = next_word(&mut p, None, ExtractFlags::NONE)?;
    let (tag, percent) = match second {
        None => (Vec::new(), first),
        Some(second) if p.is_none_or(<[u8]>::is_empty) => (first, second),
        Some(_) => return Err(TestError::Errno(EINVAL)),
    };
    let permyriad = percent::parse_permyriad(&percent)?;
    if permyriad == 0 {
        return Ok(false);
    }
    if permyriad >= 10000 {
        return Ok(true);
    }
    let text = [b"systemd-fraction-".as_slice(), &tag].concat();
    let mid = machine_id()?;
    Ok(condition_fraction_value(&mid, &text) < percent::scale_from_permyriad(permyriad))
}

/// `in_first_boot() > 0`
// port: src/basic/initrd-util.c in_first_boot tested=condition_differential
fn in_first_boot(host: &Host) -> bool {
    if let Some(b) = (host.getenv)("SYSTEMD_FIRST_BOOT").and_then(|e| parse::parse_boolean(&e)) {
        return b;
    }
    fs::metadata("/run/systemd/first-boot").is_ok()
}

// port: src/shared/condition.c condition_test_first_boot tested=condition_differential
fn test_first_boot(parameter: &[u8], host: &Host) -> Result<bool, TestError> {
    let b = parse::parse_boolean(parameter).ok_or(TestError::Errno(EINVAL))?;
    Ok(in_first_boot(host) == b)
}

/// `cpus_in_affinity_mask()`: the bits of `Cpus_allowed` that stand for a
/// CPU that is online.
fn cpus_in_affinity_mask() -> Result<u32, i32> {
    let mask = status_field("Cpus_allowed").ok_or(EINVAL)?;
    // The mask in hex, most significant first, a comma every 32 bits.
    let mut allowed: Vec<bool> = Vec::new();
    for c in mask.bytes().rev().filter(|c| *c != b',') {
        let nibble = (c as char).to_digit(16).ok_or(EINVAL)?;
        allowed.extend((0..4).map(|bit| nibble & (1 << bit) != 0));
    }
    let online = fs::read_to_string("/sys/devices/system/cpu/online").map_err(|e| errno(&e))?;
    let mut n = 0;
    for range in online.trim().split(',').filter(|r| !r.is_empty()) {
        let (from, to) = range.split_once('-').unwrap_or((range, range));
        let from: usize = from.parse().map_err(|_| EINVAL)?;
        let to: usize = to.parse().map_err(|_| EINVAL)?;
        n += (from..=to).filter(|cpu| allowed.get(*cpu) == Some(&true)).count() as u32;
    }
    if n == 0 {
        return Err(EINVAL);
    }
    Ok(n)
}

// port: src/shared/condition.c condition_test_cpus partial
fn test_cpus(parameter: &[u8]) -> Result<bool, TestError> {
    let n = u64::from(cpus_in_affinity_mask()?);
    // default to >= check, if nothing is specified.
    let (operator, at) = parse_compare_operator(parameter, 0, ORDER_ONLY).unwrap_or((CompareOperator::GreaterOrEqual, 0));
    let flags = parse::AtoFlags { refuse_plus_minus: false, refuse_leading_zero: false, refuse_leading_whitespace: false };
    let k = parse::safe_atou(parameter.get(at..).unwrap_or_default(), 0, &flags, u64::from(u32::MAX))?;
    Ok(test_order(n.cmp(&k) as i32, operator)?)
}

// port: src/shared/condition.c condition_test_directory_not_empty tested=condition_differential
fn test_directory_not_empty(parameter: &[u8]) -> bool {
    // dir_is_empty(): true if it has an entry that counts, and if it cannot
    // be read for another reason than not being there or not being a
    // directory.
    let gone = |e: &io::Error| matches!(errno(e), ENOENT | ENOTDIR);
    let entries = match fs::read_dir(to_path(parameter)) {
        Ok(d) => d,
        Err(e) => return !gone(&e),
    };
    for entry in entries {
        match entry {
            Ok(e) if !path::hidden_or_backup_file(e.file_name().as_bytes()) => return true,
            Ok(_) => {}
            Err(e) => return !gone(&e),
        }
    }
    false
}

// port: src/shared/condition.c condition_test_kernel_module_loaded tested=condition_differential
fn test_kernel_module_loaded(parameter: &[u8]) -> Result<bool, TestError> {
    let normalized: Vec<u8> = parameter.iter().map(|&c| if c == b'-' { b'_' } else { c }).collect();
    if !crate::command::filename_is_valid(&normalized) {
        return Ok(false);
    }
    let dir = [b"/sys/module/".as_slice(), &normalized].concat();
    match fs::metadata(to_path(&dir)) {
        Ok(m) if m.is_dir() => {}
        Ok(_) => return Err(TestError::Errno(ENOTDIR)),
        Err(e) if errno(&e) == ENOENT => return Ok(false),
        Err(e) => return Err(TestError::Errno(errno(&e))),
    }
    let initstate = match fs::read(to_path(&[dir.as_slice(), b"/initstate"].concat())) {
        Ok(s) => s,
        // No initstate: the module is built in, hence loaded.
        Err(e) if errno(&e) == ENOENT => return Ok(true),
        Err(e) => return Err(TestError::Errno(errno(&e))),
    };
    let end = initstate.iter().rposition(|c| !WHITESPACE.contains(c)).map_or(0, |i| i + 1);
    Ok(initstate.get(..end) == Some(b"live"))
}

// -- PathExistsGlob: glob() with GLOB_NOSORT|GLOB_BRACE, GLOB_ALTDIRFUNC ------
//
// `glob_exists()` only asks whether any path matches; it uses glibc's
// `glob()` with a `readdir` that skips `.` and `..`, so we walk the tree
// component by component and match each with `fnmatch()` in the "C" locale,
// honouring the leading-period rule (`FNM_PERIOD`) that `glob()` applies.

/// The glob metacharacters `glob()` looks for to decide whether a path
/// component needs matching rather than a direct `stat()`:
/// `__glob_pattern_type()` with escaping on.
fn glob_component_has_meta(c: &[u8]) -> bool {
    c.iter().any(|&b| matches!(b, b'*' | b'?' | b'[' | b'\\'))
}

/// Whether a leading-period name may match this component: only when the
/// pattern itself begins with a literal period, escaped or not. A bracket
/// or a wildcard never matches a leading period under `FNM_PERIOD`.
fn glob_component_allows_period(c: &[u8]) -> bool {
    match c.first() {
        Some(b'.') => true,
        Some(b'\\') => c.get(1) == Some(&b'.'),
        _ => false,
    }
}

/// `next_brace_sub()`: scanning from `cp`, the index of the `,` or `}` at
/// brace depth zero, honouring backslash escapes; `None` for a string with
/// no such separator or a trailing backslash (an illegal expression).
fn next_brace_sub(s: &[u8], cp: usize) -> Option<usize> {
    let mut cp = cp;
    let mut depth: usize = 0;
    while let Some(&c) = s.get(cp) {
        if c == 0 {
            break;
        }
        if c == b'\\' {
            // A backslash escapes the next byte; a trailing one is illegal.
            cp += 1;
            match s.get(cp) {
                None | Some(0) => return None,
                Some(_) => cp += 1,
            }
            continue;
        }
        if c == b'}' {
            if depth == 0 {
                return Some(cp);
            }
            depth -= 1;
        } else if c == b',' && depth == 0 {
            return Some(cp);
        } else if c == b'{' {
            depth += 1;
        }
        cp += 1;
    }
    None
}

/// The index of the first `{` that is not escaped.
fn first_unescaped_brace(p: &[u8]) -> Option<usize> {
    let mut i = 0;
    while i < p.len() {
        if p[i] == b'\\' {
            i += 2;
            continue;
        }
        if p[i] == b'{' {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// `GLOB_BRACE`: the patterns `pattern` expands to, in order, pushed onto
/// `out`. An illegal brace expression keeps the pattern unchanged, as
/// `glob()` does. `cap` bounds the number produced, so a pathological
/// pattern cannot blow up memory.
fn brace_expand(pattern: &[u8], out: &mut Vec<Vec<u8>>, cap: usize) {
    if out.len() >= cap {
        return;
    }
    let Some(begin) = first_unescaped_brace(pattern) else {
        out.push(pattern.to_vec());
        return;
    };
    let Some(first) = next_brace_sub(pattern, begin + 1) else {
        out.push(pattern.to_vec());
        return;
    };
    // The end of the whole expression: the `}` that closes the group.
    let mut rest = first;
    while pattern.get(rest) != Some(&b'}') {
        match next_brace_sub(pattern, rest + 1) {
            Some(r) => rest = r,
            None => {
                out.push(pattern.to_vec());
                return;
            }
        }
    }
    let prefix = &pattern[..begin];
    let suffix = &pattern[rest + 1..];
    let mut p = begin + 1;
    let mut n = first;
    loop {
        if out.len() >= cap {
            return;
        }
        let alt = pattern.get(p..n).unwrap_or_default();
        let mut onealt = Vec::with_capacity(prefix.len() + alt.len() + suffix.len());
        onealt.extend_from_slice(prefix);
        onealt.extend_from_slice(alt);
        onealt.extend_from_slice(suffix);
        brace_expand(&onealt, out, cap);
        if pattern.get(n) == Some(&b'}') {
            break;
        }
        p = n + 1;
        match next_brace_sub(pattern, p) {
            Some(x) => n = x,
            None => break,
        }
    }
}

/// Whether any filesystem path matches `pattern` below `dir`, walking its
/// `/`-separated components. `glob_in_dir()` for existence.
fn glob_descend(dir: &Path, comps: &[&[u8]]) -> bool {
    let Some((head, tail)) = comps.split_first() else {
        // No components left: the directory itself is the match.
        return fs::symlink_metadata(dir).is_ok();
    };
    let head = *head;
    let is_dir = |p: &Path| fs::metadata(p).is_ok_and(|m| m.is_dir());
    if glob_component_has_meta(head) {
        let Ok(entries) = fs::read_dir(dir) else {
            return false;
        };
        let allow_period = glob_component_allows_period(head);
        for entry in entries.flatten() {
            let name = entry.file_name();
            let name = name.as_bytes();
            if name.first() == Some(&b'.') && !allow_period {
                continue;
            }
            if !fnmatch(head, name, false) {
                continue;
            }
            if tail.is_empty() {
                return true;
            }
            let child = dir.join(entry.file_name());
            if is_dir(&child) && glob_descend(&child, tail) {
                return true;
            }
        }
        false
    } else {
        // A literal component (no `* ? [ \`): a direct lookup.
        let child = dir.join(OsStr::from_bytes(head));
        if tail.is_empty() {
            fs::symlink_metadata(&child).is_ok()
        } else {
            is_dir(&child) && glob_descend(&child, tail)
        }
    }
}

/// Whether `pattern` (after brace expansion) matches at least one path.
fn glob_one(pattern: &[u8]) -> bool {
    if pattern.is_empty() {
        return false;
    }
    let start = if pattern[0] == b'/' { PathBuf::from("/") } else { PathBuf::from(".") };
    let comps: Vec<&[u8]> = pattern.split(|&c| c == b'/').filter(|s| !s.is_empty()).collect();
    glob_descend(&start, &comps)
}

/// `glob_exists()`: whether the glob `parameter` matches a path.
// port: src/shared/condition.c condition_test_path_exists_glob tested=condition_differential
// port: src/basic/glob-util.c glob_first tested=condition_differential
// port: src/basic/glob-util.c safe_glob_full partial
fn test_path_exists_glob(parameter: &[u8]) -> bool {
    let mut patterns = Vec::new();
    brace_expand(parameter, &mut patterns, 16384);
    patterns.iter().any(|p| glob_one(p))
}

// -- /proc/self/mountinfo: the mounts, for the mount and read-only tests -----

/// A byte string with mountinfo's octal escapes (`\ooo`) turned back into
/// the bytes they stand for.
fn unescape_mountinfo(s: &[u8]) -> Vec<u8> {
    let octal = |c: u8| (b'0'..=b'7').contains(&c);
    let mut out = Vec::with_capacity(s.len());
    let mut i = 0;
    while i < s.len() {
        if s[i] == b'\\' && i + 3 < s.len() && octal(s[i + 1]) && octal(s[i + 2]) && octal(s[i + 3]) {
            let v = u32::from(s[i + 1] - b'0') * 64 + u32::from(s[i + 2] - b'0') * 8 + u32::from(s[i + 3] - b'0');
            out.push(v as u8);
            i += 4;
        } else {
            out.push(s[i]);
            i += 1;
        }
    }
    out
}

/// The mount points of `/proc/self/mountinfo`, each with whether its
/// per-mount options mark it read-only (`ro`). In the file's order, which
/// puts a mount stacked on another after the one below it.
fn mountinfo() -> Vec<(Vec<u8>, bool)> {
    let Ok(data) = fs::read("/proc/self/mountinfo") else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for line in data.split(|&c| c == b'\n') {
        if line.is_empty() {
            continue;
        }
        // "ID PARENT MAJ:MIN ROOT MOUNTPOINT OPTIONS …": field 4 is the
        // mount point, field 5 the per-mount options.
        let mut fields = line.split(|&c| c == b' ');
        let point = fields.nth(4);
        let options = fields.next();
        if let (Some(point), Some(options)) = (point, options) {
            let ro = options.split(|&c| c == b',').any(|o| o == b"ro");
            out.push((unescape_mountinfo(point), ro));
        }
    }
    out
}

/// Whether the mount point `mp` is `path` or an ancestor directory of it;
/// both are canonical absolute paths.
fn is_mount_ancestor(mp: &[u8], path: &[u8]) -> bool {
    mp == b"/" || mp == path || (path.len() > mp.len() && path.starts_with(mp) && path[mp.len()] == b'/')
}

/// `(dev, ino)` of a path, or `None` if it cannot be read.
fn dev_ino(path: &Path) -> Option<(u64, u64)> {
    fs::metadata(path).ok().map(|m| (m.dev(), m.ino()))
}

/// `is_mount_point_at(AT_FDCWD, path, AT_SYMLINK_FOLLOW)`: whether the real
/// path of `parameter` is the root of a mount, or resolves to the root
/// directory's inode. Any failure to resolve it means no, as upstream's
/// `> 0` test treats a negative return.
// port: src/basic/mountpoint-util.c is_mount_point_at partial
// port: src/shared/condition.c condition_test_path_is_mount_point tested=condition_differential
fn test_path_is_mount_point(parameter: &[u8]) -> bool {
    // path_equal(path, "/")
    if parameter == b"/" {
        return true;
    }
    let Ok(canon) = fs::canonicalize(to_path(parameter)) else {
        return false;
    };
    let canon_bytes = canon.as_os_str().as_bytes();
    if canon_bytes == b"/" {
        return true;
    }
    if mountinfo().iter().any(|(mp, _)| mp.as_slice() == canon_bytes) {
        return true;
    }
    // The statx fallback: the same inode as the root directory.
    dev_ino(&canon).is_some_and(|c| dev_ino(Path::new("/")) == Some(c))
}

/// `path_is_read_only_fs()`: `Ok(true)` when the real path of `parameter`
/// lies on a read-only mount, `Ok(false)` when writable, and the `errno` of
/// resolving it on failure (`ENOENT` when it is not there).
// port: src/basic/stat-util.c path_is_read_only_fs partial
// port: src/basic/stat-util.c fd_is_read_only_fs partial
fn path_is_read_only_fs(parameter: &[u8]) -> Result<bool, i32> {
    // xopenat(O_PATH) follows symlinks; canonicalising does the same and
    // fails with the same errnos when the path is not reachable.
    let canon = fs::canonicalize(to_path(parameter)).map_err(|e| errno(&e))?;
    let canon_bytes = canon.as_os_str().as_bytes();
    // The innermost mount the path lies under, by the longest mount point;
    // of mounts stacked at one point the last listed is on top.
    let mut ro = false;
    let mut best = 0usize;
    let mut seen = false;
    for (mp, mount_ro) in mountinfo() {
        if is_mount_ancestor(&mp, canon_bytes) && (!seen || mp.len() >= best) {
            best = mp.len();
            ro = mount_ro;
            seen = true;
        }
    }
    Ok(ro)
}

// port: src/shared/condition.c condition_test_path_is_read_write tested=condition_differential
fn test_path_is_read_write(parameter: &[u8]) -> bool {
    // r <= 0 && r != -ENOENT
    match path_is_read_only_fs(parameter) {
        Ok(true) => false,
        Ok(false) => true,
        Err(e) if e == ENOENT => false,
        Err(_) => true,
    }
}

// -- PathIsEncrypted: the dm-crypt check through sysfs -------------------------

/// `major()`/`minor()` of a `dev_t`, as glibc's `sysmacros.h` splits them,
/// so that `/sys/dev/block/MAJOR:MINOR` names the device.
fn major(dev: u64) -> u64 {
    ((dev >> 8) & 0xfff) | ((dev >> 32) & !0xfffu64)
}
fn minor(dev: u64) -> u64 {
    (dev & 0xff) | ((dev >> 12) & !0xffu64)
}

/// `blockdev_data_is_protected(…, DATA_PROTECT_CRYPT)`: whether the block
/// device whose sysfs directory is `sysfs` is dm-crypt, or stacked only on
/// devices that are. `EINVAL` past the recursion limit.
// port: src/shared/blockdev-util.c blockdev_data_is_protected partial
fn blockdev_data_is_protected(sysfs: &Path, depth_left: u32) -> Result<bool, i32> {
    if depth_left == 0 {
        return Err(EINVAL);
    }
    match fs::read(sysfs.join("dm/uuid")) {
        Ok(uuid) => {
            // read_one_line_file(): the first line only.
            let line = uuid.split(|&c| c == b'\n').next().unwrap_or_default();
            if let Some(e) = line.strip_prefix(b"CRYPT-") {
                // dm-verity authenticates but does not encrypt; the
                // INTEGRITY- and SUBDEV- helpers encrypt nothing on their
                // own. Everything else under CRYPT- is dm-crypt.
                if !e.starts_with(b"VERITY-") && !e.starts_with(b"INTEGRITY-") && !e.starts_with(b"SUBDEV-") {
                    return Ok(true);
                }
            }
        }
        Err(e) if errno(&e) == ENOENT => {}
        Err(e) => return Err(errno(&e)),
    }
    let slaves = sysfs.join("slaves");
    let entries = match fs::read_dir(&slaves) {
        Ok(d) => d,
        Err(e) if errno(&e) == ENOENT => return Ok(false),
        Err(e) => return Err(errno(&e)),
    };
    let mut found_protected = false;
    for entry in entries {
        let entry = entry.map_err(|e| errno(&e))?;
        // A slave is reached through its symlink in the slaves directory.
        match blockdev_data_is_protected(&slaves.join(entry.file_name()), depth_left - 1)? {
            // One underlying device is not protected? Then neither is this.
            false => return Ok(false),
            true => found_protected = true,
        }
    }
    Ok(found_protected)
}

/// `path_data_is_protected(path, DATA_PROTECT_CRYPT)`: `Ok(true)` when the
/// file system backing `parameter` is dm-crypt. The path is opened
/// `O_NOFOLLOW`, so a symlink is `ELOOP`; a file system with no block
/// device (`major == 0`, e.g. tmpfs, or a `btrfs` whose device upstream
/// finds through an ioctl we do not make) is not protected.
// port: src/shared/blockdev-util.c path_data_is_protected partial
// port: src/shared/blockdev-util.c fd_data_is_protected partial
// port: src/shared/blockdev-util.c get_block_device_fd partial
fn path_data_is_protected(parameter: &[u8]) -> Result<bool, i32> {
    let meta = fs::symlink_metadata(to_path(parameter)).map_err(|e| errno(&e))?;
    if meta.file_type().is_symlink() {
        return Err(ELOOP);
    }
    let dev = meta.dev();
    if major(dev) == 0 {
        return Ok(false);
    }
    let sysfs = format!("/sys/dev/block/{}:{}", major(dev), minor(dev));
    blockdev_data_is_protected(Path::new(&sysfs), 10)
}

// port: src/shared/condition.c condition_test_path_is_encrypted partial
fn test_path_is_encrypted(parameter: &[u8]) -> bool {
    // condition returns `r > 0`: only a positive result is true, every
    // error (including ENOENT) is false.
    matches!(path_data_is_protected(parameter), Ok(true))
}

// -- NeedsUpdate --------------------------------------------------------------

fn path_is_absolute(p: &[u8]) -> bool {
    p.first() == Some(&b'/')
}

/// `in_initrd()`: `$SYSTEMD_IN_INITRD` when it is a boolean, else whether
/// `/etc/initrd-release` exists.
// port: src/basic/initrd-util.c in_initrd partial
fn in_initrd(host: &Host) -> bool {
    if let Some(v) = (host.getenv)("SYSTEMD_IN_INITRD") {
        if let Some(b) = parse::parse_boolean(&v) {
            return b;
        }
    }
    fs::metadata("/etc/initrd-release").is_ok()
}

/// `relaxed_equal_char()`: equal, with `-` and `_` the same.
fn relaxed_equal_char(a: u8, b: u8) -> bool {
    a == b || (a == b'-' && b == b'_') || (a == b'_' && b == b'-')
}

/// `proc_cmdline_key_startswith()`: the rest of `word` after `key`, with
/// `-` and `_` treated alike, or `None` if `word` does not start with it.
fn cmdline_key_startswith<'a>(word: &'a [u8], key: &[u8]) -> Option<&'a [u8]> {
    if word.len() < key.len() {
        return None;
    }
    for i in 0..key.len() {
        if !relaxed_equal_char(word[i], key[i]) {
            return None;
        }
    }
    word.get(key.len()..)
}

/// `mangle_word()` for the flags used here (none): an `rd.` argument is
/// dropped unless we are in the initrd; every other word is kept.
fn mangle_word<'a>(word: &'a [u8], host: &Host) -> Option<&'a [u8]> {
    if word.starts_with(b"rd.") && !in_initrd(host) {
        return None;
    }
    Some(word)
}

/// `proc_cmdline_get_bool(key)`: `Some(bool)` when `key` is on the kernel
/// command line with a valid value (or bare, which is `true`), and `None`
/// when it is missing or cannot be read, which upstream logs and ignores
/// before carrying on. Used for `systemd.condition_needs_update` (by
/// `NeedsUpdate`) and `systemd.tpm2_measured_os` (by `Security=measured-os`).
// port: src/basic/proc-cmdline.c proc_cmdline_get_bool partial
// port: src/basic/proc-cmdline.c cmdline_get_key_strv partial
fn cmdline_get_bool(key: &[u8], host: &Host) -> Option<bool> {
    let args = proc_cmdline_strv(host).ok()?;
    let mut value: Option<Vec<u8>> = None;
    let mut found = false;
    for word in &args {
        let Some(word) = mangle_word(word, host) else {
            continue;
        };
        if let Some(e) = cmdline_key_startswith(word, key) {
            match e.first() {
                Some(b'=') => {
                    value = Some(e.get(1..).unwrap_or_default().to_vec());
                    found = true;
                }
                None => found = true,
                _ => {}
            }
        }
    }
    if !found {
        return None;
    }
    match value {
        // An invalid value is a negative return upstream: logged and ignored.
        Some(v) => parse::parse_boolean(&v),
        None => Some(true),
    }
}

/// `timespec_load_nsec()` for an ordinary `mtime`: seconds and nanoseconds
/// as one count of nanoseconds, saturating rather than overflowing.
fn timespec_load_nsec(sec: i64, nsec: i64) -> u64 {
    (sec.max(0) as u64).saturating_mul(1_000_000_000).saturating_add(nsec.max(0) as u64)
}

// port: src/shared/condition.c condition_test_needs_update tested=condition_differential
fn test_needs_update(parameter: &[u8], host: &Host) -> bool {
    if let Some(b) = cmdline_get_bool(b"systemd.condition_needs_update", host) {
        return b;
    }
    if in_initrd(host) {
        return false;
    }
    if !path_is_absolute(parameter) {
        return true;
    }
    // A read-only file system should not suggest an update; any other
    // failure to tell is ignored so that we rather update too often.
    if path_is_read_only_fs(parameter) == Ok(true) {
        return false;
    }
    let p = [parameter, b"/.updated"].concat();
    let Ok(other) = fs::symlink_metadata(to_path(&p)) else {
        return true;
    };
    let Ok(usr) = fs::symlink_metadata("/usr/") else {
        return true;
    };
    // Seconds first, as they are always accurate.
    if usr.mtime() != other.mtime() {
        return usr.mtime() > other.mtime();
    }
    if usr.mtime_nsec() == 0 || other.mtime_nsec() > 0 {
        return usr.mtime_nsec() > other.mtime_nsec();
    }
    // /usr has sub-second precision and the target does not: fall back to a
    // TIMESTAMP_NSEC= stored in the target file.
    let Ok(contents) = fs::read(to_path(&p)) else {
        return true;
    };
    let timestamp = match env_file::last_value(&contents, b"TIMESTAMP_NSEC") {
        Ok(Some(v)) if !v.is_empty() => v,
        _ => return true,
    };
    let no_flags = parse::AtoFlags { refuse_plus_minus: false, refuse_leading_zero: false, refuse_leading_whitespace: false };
    match parse::safe_atou(&timestamp, 0, &no_flags, u64::MAX) {
        Ok(t) => timespec_load_nsec(usr.mtime(), usr.mtime_nsec()) > t,
        Err(_) => true,
    }
}

// -- Architecture -------------------------------------------------------------

/// The names `architecture_to_string()` gives, which `architecture_from_string()`
/// turns back into an architecture; anything else is unknown.
const ARCHITECTURE_NAMES: &[&[u8]] = &[
    b"arm64", b"arm64-be", b"arm", b"arm-be", b"alpha", b"arc", b"arc-be", b"cris", b"x86-64", b"x86", b"ia64",
    b"loongarch64", b"m68k", b"mips64-le", b"mips64", b"mips-le", b"mips", b"nios2", b"parisc64", b"parisc",
    b"ppc64-le", b"ppc64", b"ppc", b"ppc-le", b"riscv32", b"riscv64", b"s390x", b"s390", b"sh64", b"sh", b"sparc64",
    b"sparc", b"tilegx",
];

/// `native_architecture()`: the architecture this binary was built for, a
/// compile-time constant, in `architecture_to_string()` form. Upstream's
/// header `#error`s on an unknown arch; here an uncovered one yields an
/// empty name, which never equals a real architecture.
const fn native_architecture_name() -> &'static [u8] {
    #[cfg(target_arch = "x86_64")]
    {
        b"x86-64"
    }
    #[cfg(target_arch = "x86")]
    {
        b"x86"
    }
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    {
        b"arm64"
    }
    #[cfg(all(target_arch = "aarch64", target_endian = "big"))]
    {
        b"arm64-be"
    }
    #[cfg(all(target_arch = "arm", target_endian = "little"))]
    {
        b"arm"
    }
    #[cfg(all(target_arch = "arm", target_endian = "big"))]
    {
        b"arm-be"
    }
    #[cfg(target_arch = "riscv64")]
    {
        b"riscv64"
    }
    #[cfg(target_arch = "riscv32")]
    {
        b"riscv32"
    }
    #[cfg(all(target_arch = "powerpc64", target_endian = "little"))]
    {
        b"ppc64-le"
    }
    #[cfg(all(target_arch = "powerpc64", target_endian = "big"))]
    {
        b"ppc64"
    }
    #[cfg(target_arch = "powerpc")]
    {
        b"ppc"
    }
    #[cfg(target_arch = "s390x")]
    {
        b"s390x"
    }
    #[cfg(target_arch = "loongarch64")]
    {
        b"loongarch64"
    }
    #[cfg(not(any(
        target_arch = "x86_64",
        target_arch = "x86",
        target_arch = "aarch64",
        target_arch = "arm",
        target_arch = "riscv64",
        target_arch = "riscv32",
        target_arch = "powerpc64",
        target_arch = "powerpc",
        target_arch = "s390x",
        target_arch = "loongarch64"
    )))]
    {
        b""
    }
}

/// `condition_test_architecture_parameter()`: whether this host's
/// architecture (from `uname()`) equals the one `parameter` names. `native`
/// is the build architecture; an unknown name is never ours.
// port: src/shared/condition.c condition_test_architecture_parameter tested=condition_differential
fn test_architecture_parameter(parameter: &[u8]) -> bool {
    // uname_architecture(), as architecture_to_string() renders it.
    let a = facts::uname_architecture_name();
    if parameter == b"native" {
        return a == native_architecture_name();
    }
    // architecture_from_string(): an unknown architecture is not ours; a
    // known one equals this host only when it is this host's.
    if !ARCHITECTURE_NAMES.contains(&parameter) {
        return false;
    }
    a == parameter
}

// port: src/shared/condition.c condition_test_architecture tested=condition_differential
fn test_architecture(parameter: &[u8]) -> bool {
    test_architecture_parameter(parameter)
}

// -- Memory -------------------------------------------------------------------

// port: src/shared/condition.c condition_test_memory tested=condition_differential
fn test_memory(parameter: &[u8]) -> Result<bool, TestError> {
    // physical_memory(): shared with the memory-scale settings; reads
    // `MemTotal` and caps by the unified `/sys/fs/cgroup/memory.max`.
    let m = crate::settings::physical_memory();
    // default to >= check, if nothing is specified.
    let (operator, at) = parse_compare_operator(parameter, 0, ORDER_ONLY).unwrap_or((CompareOperator::GreaterOrEqual, 0));
    let k = parse::parse_size(parameter.get(at..).unwrap_or_default(), true)?;
    Ok(test_order(m.cmp(&k) as i32, operator)?)
}

// -- ACPower ------------------------------------------------------------------

/// `on_ac_power()`: true unless a battery is discharging and no non-battery
/// supply is online. Reads `/sys/class/power_supply/*`, as upstream's
/// `sd_device` enumerator does. The USB-C source-mode and discharging
/// battery branches cannot be exercised here (this environment has no power
/// supply), so this is `partial`.
// port: src/shared/battery-util.c on_ac_power partial
fn on_ac_power() -> bool {
    let read_attr = |dir: &Path, attr: &str| -> Option<Vec<u8>> {
        let v = fs::read(dir.join(attr)).ok()?;
        // device_get_sysattr_*: the value with its trailing newline removed.
        let end = v.iter().rposition(|c| !WHITESPACE.contains(c)).map_or(0, |i| i + 1);
        v.get(..end).map(<[u8]>::to_vec)
    };
    let entries = match fs::read_dir("/sys/class/power_supply") {
        Ok(d) => d,
        Err(_) => return true, // No supplies enumerated: assume AC.
    };
    let mut found_ac_online = false;
    let mut found_discharging_battery = false;
    for entry in entries.flatten() {
        let dir = entry.path();
        // Skipping a device whose `type` cannot be read matches upstream.
        let Some(kind) = read_attr(&dir, "type") else {
            continue;
        };
        if kind == b"USB" {
            // Ignore a USB-C supply in source mode. Not reachable here.
            if !usb_is_power_sink(&dir) {
                continue;
            }
        }
        if kind == b"Battery" {
            if battery_is_discharging(&dir, &read_attr) {
                found_discharging_battery = true;
            }
            continue;
        }
        // device_get_sysattr_unsigned("online"): a non-zero value is online.
        match read_attr(&dir, "online").and_then(|v| std::str::from_utf8(&v).ok()?.trim().parse::<i64>().ok()) {
            Some(n) if n > 0 => found_ac_online = true,
            Some(_) => {}
            None => continue,
        }
    }
    // On AC if any non-battery supply is online, or (failing that) if no
    // battery is discharging; only a discharging battery with nothing online
    // counts as running from battery.
    found_ac_online || !found_discharging_battery
}

/// `battery_is_discharging()`: a present battery whose `status` is
/// `Discharging`, ignoring a device-scoped battery.
// port: src/shared/battery-util.c battery_is_discharging partial
fn battery_is_discharging(dir: &Path, read_attr: &dyn Fn(&Path, &str) -> Option<Vec<u8>>) -> bool {
    if read_attr(dir, "scope").as_deref() == Some(b"Device") {
        return false;
    }
    // device_get_sysattr_bool("present"): absent means assume present; a
    // readable "0" means not present.
    if let Some(present) = read_attr(dir, "present") {
        if parse::parse_boolean(&present) == Some(false) {
            return false;
        }
    }
    match read_attr(dir, "status") {
        // An unreadable status is assumed discharging.
        None => true,
        Some(s) => s == b"Discharging",
    }
}

/// `device_is_power_sink()`: whether the USB-C port behind this supply is in
/// sink mode. This environment has no such device, so this best-effort
/// reading of the `power_role` of sibling `typec` ports is never exercised.
// port: src/shared/battery-util.c device_is_power_sink partial
fn usb_is_power_sink(dir: &Path) -> bool {
    // The typec ports sit beside the power supply, under its parent device.
    let Some(parent) = fs::canonicalize(dir).ok().and_then(|p| p.parent().map(Path::to_path_buf)) else {
        return false;
    };
    let mut found_source = false;
    let mut found_sink = false;
    if let Ok(entries) = fs::read_dir(&parent) {
        for entry in entries.flatten() {
            if let Ok(role) = fs::read(entry.path().join("power_role")) {
                if role.windows(8).any(|w| w == b"[source]") {
                    found_source = true;
                } else if role.windows(6).any(|w| w == b"[sink]") {
                    found_sink = true;
                }
            }
        }
    }
    // found_sink && !found_source: a port fixed in sink mode.
    found_sink && !found_source
}

// port: src/shared/condition.c condition_test_ac_power tested=condition_differential
fn test_ac_power(parameter: &[u8]) -> Result<bool, TestError> {
    let want = parse::parse_boolean(parameter).ok_or(TestError::Errno(EINVAL))?;
    Ok(on_ac_power() == want)
}

// -- Firmware -----------------------------------------------------------------

const DTCOMPAT_FILE: &str = "/proc/device-tree/compatible";

/// `delete_trailing_chars(s, WHITESPACE)`.
fn delete_trailing_whitespace(s: &[u8]) -> &[u8] {
    let end = s.iter().rposition(|c| !WHITESPACE.contains(c)).map_or(0, |i| i + 1);
    s.get(..end).unwrap_or_default()
}

/// `condition_test_firmware_devicetree_compatible()`: whether the device
/// tree's `compatible` list contains `dtcarg`. A missing or malformed file
/// means incompatible.
// port: src/shared/condition.c condition_test_firmware_devicetree_compatible partial
fn firmware_devicetree_compatible(dtcarg: &[u8]) -> bool {
    let data = match fs::read(DTCOMPAT_FILE) {
        Ok(d) => d,
        // Any error (including -ENOENT) is treated as incompatible.
        Err(_) => return false,
    };
    // The file is one or more NUL-terminated strings, so its last byte is a
    // NUL; anything else is an unknown format.
    if data.last() != Some(&0) {
        return false;
    }
    // strv_parse_nulstr(drop_trailing_nuls=false): split on NUL; the final
    // empty element after the trailing NUL is not stored, but embedded
    // empty strings are kept. strv_contains() then compares exactly.
    let mut segs: Vec<&[u8]> = data.split(|&c| c == 0).collect();
    segs.pop(); // the empty element from the trailing NUL
    segs.contains(&dtcarg)
}

/// `condition_test_firmware_smbios_field()`: `FIELD<op>VALUE`, comparing a
/// `/sys/class/dmi/id/FIELD` value with `VALUE`. `NotPorted` is never
/// returned; an `Err(Errno)` is upstream's negative return (a malformed
/// expression), and a missing field is `Ok(false)`.
// port: src/shared/condition.c condition_test_firmware_smbios_field partial
fn firmware_smbios_field(expression: &[u8]) -> Result<bool, TestError> {
    let mut rest = Some(expression);
    // extract_first_word(&field, COMPARE_OPERATOR_WITH_FNMATCH_CHARS, EXTRACT_RETAIN_SEPARATORS)
    let field = next_word(&mut rest, Some(COMPARE_OPERATOR_WITH_FNMATCH_CHARS), ExtractFlags::RETAIN_SEPARATORS)?;
    // r == 0 (no field) || isempty(expression): nothing left to compare.
    let (Some(field), Some(word)) = (field, rest.filter(|w| !w.is_empty())) else {
        return Err(TestError::Errno(EINVAL));
    };
    let field = delete_trailing_whitespace(&field);
    // parse_compare_operator(COMPARE_ALLOW_FNMATCH|COMPARE_EQUAL_BY_STRING)
    let Some((operator, at)) = parse_compare_operator(word, 0, FNMATCH_OR_STRING) else {
        return Err(TestError::Errno(EINVAL));
    };
    // extract_first_word(&expected_value, NULL, EXTRACT_UNQUOTE)
    let mut value_rest = Some(word.get(at..).unwrap_or_default());
    let expected = next_word(&mut value_rest, None, ExtractFlags::UNQUOTE)?;
    // r == 0 (no value) || !isempty(expression) (trailing junk).
    let (Some(expected), true) = (expected, value_rest.is_none_or(<[u8]>::is_empty)) else {
        return Err(TestError::Errno(EINVAL));
    };
    if !crate::command::filename_is_valid(field) {
        return Err(TestError::Errno(EINVAL));
    }
    let path = [b"/sys/class/dmi/id/".as_slice(), field].concat();
    let actual = match fs::read(to_path(&path)) {
        Ok(v) => v,
        Err(e) if errno(&e) == ENOENT => return Ok(false),
        Err(e) => return Err(TestError::Errno(errno(&e))),
    };
    let actual = delete_trailing_whitespace(&actual);
    Ok(version_or_fnmatch_compare(operator, actual, &expected)?)
}

/// The text between the outermost `(` already stripped and the final `)`,
/// requiring the `)` to be the very last byte, as `strrchr(arg, ')')` with
/// `*(end + 1) == '\0'` does. `None` is upstream's "malformed".
fn paren_arg(arg: &[u8]) -> Option<&[u8]> {
    match arg.iter().rposition(|&c| c == b')') {
        Some(end) if end == arg.len() - 1 => arg.get(..end),
        _ => None,
    }
}

// port: src/shared/condition.c condition_test_firmware tested=condition_differential
fn test_firmware(parameter: &[u8], host: &Host) -> Result<bool, TestError> {
    if parameter == b"device-tree" {
        return match fs::metadata("/sys/firmware/devicetree/") {
            Ok(_) => Ok(true),
            Err(_) => Ok(false),
        };
    }
    if let Some(arg) = parameter.strip_prefix(b"device-tree-compatible(") {
        // A malformed expression is incompatible, not an error.
        return match paren_arg(arg) {
            Some(dtc) => Ok(firmware_devicetree_compatible(dtc)),
            None => Ok(false),
        };
    }
    if parameter == b"uefi" {
        return Ok(is_efi_boot(host));
    }
    if let Some(arg) = parameter.strip_prefix(b"smbios-field(") {
        // Here a malformed expression is an error.
        let Some(smbios) = paren_arg(arg) else {
            return Err(TestError::Errno(EINVAL));
        };
        return firmware_smbios_field(smbios);
    }
    // An unsupported Firmware condition is false.
    Ok(false)
}

/// `is_efi_boot()`: false in a container, else whether `/sys/firmware/efi/`
/// exists.
// port: src/basic/efivars.c is_efi_boot partial
fn is_efi_boot(host: &Host) -> bool {
    if in_container(host).unwrap_or(false) {
        return false;
    }
    fs::metadata("/sys/firmware/efi/").is_ok()
}

// -- Capability ---------------------------------------------------------------

/// The `CapBnd` bounding-set mask from `/proc/self/status`, as
/// `pidref_get_capability()` reads it (upstream parses it with
/// `safe_atoux64`). An error where the field is missing or not a hex number.
// port: src/basic/capability-util.c pidref_get_capability partial
fn cap_bounding_set() -> Result<u64, i32> {
    let field = status_field("CapBnd").ok_or(ENOENT)?;
    u64::from_str_radix(field.trim(), 16).map_err(|_| EBADMSG)
}

// port: src/shared/condition.c condition_test_capability tested=condition_differential
fn test_capability(parameter: &[u8]) -> Result<bool, TestError> {
    // If it's an invalid capability, we don't have it. `capability_from_name`
    // lives in `settings.rs`, where `CapabilityBoundingSet=` also uses it.
    let Some(value) = crate::settings::capability_from_name(parameter) else {
        return Err(TestError::Errno(EINVAL));
    };
    let bounding = cap_bounding_set()?;
    // BIT_SET(q.bounding, value): value is 0..=62, so the shift is in range.
    Ok((bounding >> value) & 1 == 1)
}

// -- ControlGroupController ----------------------------------------------------

/// `CGROUP_MASK_V2`: the real controllers available on the unified hierarchy
/// (`cpu`, `cpuset`, `io`, `memory`, `pids`), as bits of `CGroupController`.
const CGROUP_MASK_V2: u32 = (1 << 0) | (1 << 2) | (1 << 3) | (1 << 5) | (1 << 7);

/// `cg_pid_get_path(1)`: the unified-hierarchy path of PID 1, from the `0::`
/// line of `/proc/1/cgroup`.
// port: src/basic/cgroup-util.c cg_pid_get_path partial
fn cg_pid1_path() -> Result<Vec<u8>, i32> {
    let data = fs::read("/proc/1/cgroup").map_err(|e| errno(&e))?;
    for line in data.split(|&c| c == b'\n') {
        // startswith(line, "0:") then strchr(e, ':').
        let Some(rest) = line.strip_prefix(b"0:") else {
            continue;
        };
        let Some(colon) = rest.iter().position(|&c| c == b':') else {
            continue;
        };
        let path = rest.get(colon + 1..).unwrap_or_default();
        // Refuse cgroup paths from outside our cgroup namespace.
        if path.starts_with(b"/../") {
            return Err(EUNATCH);
        }
        // Truncate a suffix indicating the process is a zombie.
        let path = path.strip_suffix(b" (deleted)").unwrap_or(path);
        return Ok(path.to_vec());
    }
    Err(ENODATA)
}

/// `cg_get_root_path()`: the path of PID 1 with a trailing `/init.scope`
/// removed.
// port: src/basic/cgroup-util.c cg_get_root_path tested=condition_differential
fn cg_get_root_path() -> Result<Vec<u8>, i32> {
    let mut p = cg_pid1_path()?;
    let suffix = b"/init.scope";
    if p.ends_with(suffix) {
        p.truncate(p.len() - suffix.len());
    }
    Ok(p)
}

/// `read_one_line_file()` with the first line's bytes, or the `errno` of
/// opening the file (`ENOENT` when it is not there).
fn read_one_line_file(p: &[u8]) -> Result<Vec<u8>, i32> {
    let mut v = fs::read(to_path(p)).map_err(|e| errno(&e))?;
    if let Some(i) = v.iter().position(|&c| c == b'\n') {
        v.truncate(i);
    }
    Ok(v)
}

/// `cg_mask_supported()`: the mask of controllers the unified hierarchy
/// offers, read from the root cgroup's `cgroup.controllers` and restricted to
/// the v2 controllers. On a host whose `/sys/fs/cgroup` is not the unified
/// hierarchy (e.g. a legacy or hybrid layout) the file is absent and this is
/// the `errno` of reading it, as upstream's is.
// port: src/basic/cgroup-util.c cg_mask_supported tested=condition_differential
// port: src/basic/cgroup-util.c cg_mask_supported_subtree partial
// port: src/basic/cgroup-util.c cg_get_path partial
fn cg_mask_supported() -> Result<u32, i32> {
    let root = cg_get_root_path()?;
    // cg_get_path(root, "cgroup.controllers") == path_join("/sys/fs/cgroup",
    // root, "cgroup.controllers"), simplified (an empty root joins the same).
    let under = path::join(b"/sys/fs/cgroup", &root);
    let file = path::simplify(&path::join(&under, b"cgroup.controllers"));
    let controllers = read_one_line_file(&file)?;
    let mask = crate::cgroup::mask_from_string(&controllers)?;
    Ok(mask & CGROUP_MASK_V2)
}

// port: src/shared/condition.c condition_test_control_group_controller tested=condition_differential
fn test_control_group_controller(parameter: &[u8]) -> Result<bool, TestError> {
    if parameter == b"v2" {
        return Ok(true);
    }
    if parameter == b"v1" {
        return Ok(false);
    }
    let system_mask = cg_mask_supported()?;
    // cg_mask_from_string(): an unparsable string or an empty mask (only
    // unknown controllers) makes the whole condition hold.
    let wanted_mask = match crate::cgroup::mask_from_string(parameter) {
        Ok(m) if m != 0 => m,
        _ => return Ok(true),
    };
    // FLAGS_SET(system_mask, wanted_mask)
    Ok(system_mask & wanted_mask == wanted_mask)
}

// -- Credential ----------------------------------------------------------------

/// `fdname_is_valid()`: printable ASCII except `:`, up to `FDNAME_MAX`.
// port: src/basic/fd-util.c fdname_is_valid tested=condition_differential
fn fdname_is_valid(s: &[u8]) -> bool {
    s.len() <= 255 && s.iter().all(|&c| (32..127).contains(&c) && c != b':')
}

/// `credential_name_valid()`: valid both as a filename and as an fdname.
// port: src/shared/creds-util.c credential_name_valid tested=condition_differential
fn credential_name_valid(s: &[u8]) -> bool {
    crate::command::filename_is_valid(s) && fdname_is_valid(s)
}

/// `get_credentials_dir_internal()`: the absolute, normalised path named by
/// `var`; `Ok(None)` where the variable is unset (upstream's `-ENXIO`).
// port: src/shared/creds-util.c get_credentials_dir_internal partial
fn get_credentials_dir(host: &Host, var: &str) -> Result<Option<Vec<u8>>, i32> {
    let Some(e) = (host.getenv)(var) else {
        return Ok(None);
    };
    if e.first() != Some(&b'/') || !path::is_normalized(&e) {
        return Err(EINVAL);
    }
    Ok(Some(e))
}

/// `SD_PATH_SYSTEM_SEARCH_CREDENTIAL_STORE`: the system credential stores
/// (`CONF_PATHS("credstore")`), searched when the manager runs the test.
const SYSTEM_CREDSTORE: &[&[u8]] =
    &[b"/etc/credstore", b"/run/credstore", b"/usr/local/lib/credstore", b"/usr/lib/credstore"];
/// `SD_PATH_SYSTEM_SEARCH_CREDENTIAL_STORE_ENCRYPTED`.
const SYSTEM_CREDSTORE_ENCRYPTED: &[&[u8]] = &[
    b"/etc/credstore.encrypted",
    b"/run/credstore.encrypted",
    b"/usr/local/lib/credstore.encrypted",
    b"/usr/lib/credstore.encrypted",
];

/// `get_home_dir()` restricted to `$HOME`: the variable when it names an
/// absolute path, simplified. `partial`: the `/root`, `nobody` and passwd
/// fallbacks upstream uses when `$HOME` is unset or relative are not ported
/// (the differential test always sets `$HOME`).
// port: src/basic/user-util.c get_home_dir partial
fn home_dir(host: &Host) -> Option<Vec<u8>> {
    (host.getenv)("HOME").filter(|e| e.first() == Some(&b'/')).map(|e| path::simplify(&e))
}

/// `credential_store_path()` and `credential_store_path_encrypted()` for the
/// user scope (`SD_PATH_USER_SEARCH_CREDENTIAL_STORE[_ENCRYPTED]`): the stores
/// called `suffix` under the user's configuration, runtime and private library
/// directories, in that order. The configuration directory is `$XDG_CONFIG_HOME`
/// or `$HOME/.config`, the runtime directory is `$XDG_RUNTIME_DIR` (dropped when
/// unset), and the private library directory is always `$HOME/.local/lib`.
/// `get_path_alloc()` joins the suffix and simplifies each result.
// port: src/libsystemd/sd-path/path-lookup.h credential_store_path partial
fn user_credstore_dirs(host: &Host, suffix: &[u8]) -> Vec<Vec<u8>> {
    let home = home_dir(host);
    let store = |base: &[u8]| path::simplify(&path::join(base, suffix));
    let mut dirs: Vec<Vec<u8>> = Vec::new();
    // SD_PATH_USER_CONFIGURATION: $XDG_CONFIG_HOME, else $HOME/.config.
    if let Some(base) = (host.getenv)("XDG_CONFIG_HOME").filter(|e| e.first() == Some(&b'/')) {
        dirs.push(store(&base));
    } else if let Some(h) = &home {
        dirs.push(store(&path::join(h, b".config")));
    }
    // SD_PATH_USER_RUNTIME: $XDG_RUNTIME_DIR, else dropped (upstream's -ENXIO).
    if let Some(base) = (host.getenv)("XDG_RUNTIME_DIR").filter(|e| e.first() == Some(&b'/')) {
        dirs.push(store(&base));
    }
    // SD_PATH_USER_LIBRARY_PRIVATE: always $HOME/.local/lib (no env override).
    if let Some(h) = &home {
        dirs.push(store(&path::join(h, b".local/lib")));
    }
    dirs
}

// port: src/shared/condition.c condition_test_credential tested=condition_differential
fn test_credential(parameter: &[u8], host: &Host) -> Result<bool, TestError> {
    // Credentials with invalid names do not exist.
    if !credential_name_valid(parameter) {
        return Ok(false);
    }
    let mut dirs: Vec<Vec<u8>> = Vec::new();
    for var in ["CREDENTIALS_DIRECTORY", "ENCRYPTED_CREDENTIALS_DIRECTORY"] {
        if let Some(d) = get_credentials_dir(host, var)? {
            dirs.push(d);
        }
    }
    let n_own_dirs = dirs.len();
    // Service managers also search the credential stores, the same as
    // ImportCredential= does: the system scope's fixed paths, or the user
    // scope's XDG-based ones (plain first, then encrypted, as upstream does).
    match host.scope {
        Scope::System => {
            dirs.extend(SYSTEM_CREDSTORE.iter().map(|d| d.to_vec()));
            dirs.extend(SYSTEM_CREDSTORE_ENCRYPTED.iter().map(|d| d.to_vec()));
        }
        Scope::User => {
            dirs.extend(user_credstore_dirs(host, b"credstore"));
            dirs.extend(user_credstore_dirs(host, b"credstore.encrypted"));
        }
        Scope::Global => {}
    }
    // A broken directory must not hide a match in a later one, so an error is
    // kept only if the credential is found nowhere (RET_GATHER keeps the
    // first).
    let mut first_err: Option<i32> = None;
    for (i, d) in dirs.iter().enumerate() {
        let j = path::join(d, parameter);
        // access_nofollow(j, F_OK): existence, without following the final
        // symlink, which lstat matches.
        match fs::symlink_metadata(to_path(&j)) {
            Ok(_) => return Ok(true),
            Err(e) => {
                let e = errno(&e);
                if e == ENOENT {
                    continue;
                }
                // System stores may be inaccessible to an unprivileged caller;
                // that is not an error for them.
                if i >= n_own_dirs && (e == EACCES || e == EPERM) {
                    continue;
                }
                first_err.get_or_insert(e);
            }
        }
    }
    match first_err {
        Some(e) => Err(TestError::Errno(e)),
        None => Ok(false),
    }
}

// -- Security ------------------------------------------------------------------
//
// Each sub-case has its own detector. Most read a file or sysfs attribute and
// are deterministic on the host; this environment has none of the security
// modules, no EFI firmware and no TPM, so all but `measured-os` are only ever
// observed to fail here. `apparmor` and `audit` follow the reference 263 build
// (`HAVE_APPARMOR=0`, `HAVE_AUDIT=0`), which compiles their detectors out to a
// constant false; auditing also needs an `AF_NETLINK` socket, which cannot be
// opened without a system call. `cvm` reads CPUID (or `getauxval`), which
// cannot be done without `unsafe`, so it is left not ported.

/// `mac_selinux_use()` with `HAVE_SELINUX` (the reference build): whether
/// SELinux is enabled, which upstream asks `libselinux`'s
/// `is_selinux_enabled()`. Approximated here by whether `selinuxfs` is
/// mounted, which is what that function reports; `partial` because the
/// library is not called.
// port: src/shared/selinux-util.c mac_selinux_use partial
fn mac_selinux_use() -> bool {
    // is_selinux_enabled() is true exactly when the selinuxfs is mounted.
    let Ok(data) = fs::read("/proc/self/mountinfo") else {
        return false;
    };
    data.split(|&c| c == b'\n').any(|line| {
        // "… - FSTYPE SOURCE OPTIONS": the field after " - " is the type.
        match line.windows(3).position(|w| w == b" - ") {
            Some(at) => line.get(at + 3..).unwrap_or_default().split(|&c| c == b' ').next() == Some(b"selinuxfs"),
            None => false,
        }
    })
}

/// `mac_smack_use()` with `ENABLE_SMACK` (the reference build).
// port: src/shared/smack-util.c mac_smack_use tested=condition_differential
fn mac_smack_use() -> bool {
    fs::metadata("/sys/fs/smackfs/").is_ok()
}

/// `use_ima()`.
// port: src/shared/ima-util.c use_ima tested=condition_differential
fn use_ima() -> bool {
    fs::metadata("/sys/kernel/security/ima/").is_ok()
}

/// `mac_tomoyo_use()`.
// port: src/shared/tomoyo-util.c mac_tomoyo_use tested=condition_differential
fn mac_tomoyo_use() -> bool {
    fs::metadata("/sys/kernel/security/tomoyo/version").is_ok()
}

/// `efi_get_variable()`: the value bytes of an EFI variable, without the
/// 4-byte attribute prefix the kernel prepends. Only reached on an EFI host.
// port: src/basic/efivars.c efi_get_variable partial
fn efi_get_variable(name: &str) -> Result<Vec<u8>, i32> {
    let path = format!("/sys/firmware/efi/efivars/{name}");
    let data = fs::read(&path).map_err(|e| errno(&e))?;
    // The first four bytes are the attribute mask; the rest is the value.
    match data.get(4..) {
        Some(v) if data.len() >= 4 => Ok(v.to_vec()),
        _ => Err(ENODATA),
    }
}

/// `efi_get_variable_string()`: an EFI variable decoded from UTF-16LE, with a
/// trailing NUL dropped. Only reached on an EFI host.
// port: src/basic/efivars.c efi_get_variable_string partial
fn efi_get_variable_string(name: &str) -> Result<String, i32> {
    let value = efi_get_variable(name)?;
    let units: Vec<u16> = value.chunks_exact(2).map(|p| u16::from_le_bytes([p[0], p[1]])).collect();
    let mut s = String::from_utf16_lossy(&units);
    while s.ends_with('\0') {
        s.pop();
    }
    Ok(s)
}

/// `read_flag()`: a one-byte boolean EFI variable (`!!b`); `0` when this is
/// not an EFI boot. Reaching the variable itself needs an EFI host.
// port: src/basic/efivars.c read_flag partial
fn read_flag(host: &Host, name: &str) -> Result<bool, i32> {
    if !is_efi_boot(host) {
        return Ok(false);
    }
    let v = efi_get_variable(name)?;
    if v.len() != 1 {
        return Err(EINVAL);
    }
    Ok(v[0] != 0)
}

/// `is_efi_secure_boot()`: the `SecureBoot` EFI global variable.
// port: src/basic/efivars.c is_efi_secure_boot partial
fn is_efi_secure_boot(host: &Host) -> bool {
    // read_flag() returns 0 (not in SecureBoot mode) for a missing variable
    // and for a non-EFI boot; is_efi_secure_boot() is `r > 0`.
    matches!(read_flag(host, "SecureBoot-8be4df61-93ca-11d2-aa0d-00e098032b8c"), Ok(true))
}

/// `loader_has_tpm2()`: whether the boot loader reported any active TPM2 PCR
/// bank in `LoaderTpm2ActivePcrBanks`. `None` where the variable is absent or
/// unparsable, which lets `efi_has_tpm2()` fall through. Only reached on an
/// EFI host.
// port: src/shared/efi-api.c loader_has_tpm2 partial
// port: src/shared/efi-api.c efi_get_active_pcr_banks partial
fn loader_has_tpm2() -> Option<bool> {
    let s = efi_get_variable_string("LoaderTpm2ActivePcrBanks-4a67b082-0a4c-41cf-b6c7-440b29bb8c4f").ok()?;
    let efi_bits = u32::from_str_radix(s.trim(), 16).ok()?;
    // UINT32_MAX means the firmware does not report banks; otherwise any of
    // the four known EFI hash-algorithm bits (SHA1|SHA256|SHA384|SHA512)
    // counts as an active bank.
    Some(efi_bits == u32::MAX || efi_bits & 0x0f != 0)
}

/// `efi_has_tpm2()`: whether the firmware knows a TPM2 chip. Only the
/// `is_efi_boot()` gate is reached off an EFI host (where it is false).
// port: src/shared/efi-api.c efi_has_tpm2 partial
fn efi_has_tpm2(host: &Host) -> bool {
    if !is_efi_boot(host) {
        return false;
    }
    if let Some(r) = loader_has_tpm2() {
        return r;
    }
    // The ACPI "TPM2" event-log table.
    if fs::metadata("/sys/firmware/acpi/tables/TPM2").is_ok() {
        return true;
    }
    // The EFI final-events table, present for TPM 1.2 too, so check the
    // version.
    if fs::metadata("/sys/kernel/security/tpm0/binary_bios_measurements").is_ok() {
        return first_line("/sys/class/tpm/tpm0/tpm_version_major").is_some_and(|v| strstrip(&v) == b"2");
    }
    false
}

/// `has_tpm2()`: the kernel TPM subsystem and the firmware both report TPM2.
// port: src/shared/condition.c has_tpm2 partial
// port: src/shared/tpm2-util.c tpm2_support_full partial
fn has_tpm2(host: &Host) -> bool {
    // TPM2_SUPPORT_SUBSYSTEM: a /sys/class/tpmrm that exists (containers are
    // assumed to have no TPM).
    let subsystem = !in_container(host).unwrap_or(false) && fs::read_dir("/sys/class/tpmrm").is_ok();
    // TPM2_SUPPORT_FIRMWARE
    subsystem && efi_has_tpm2(host)
}

/// `efi_measured_uki()`: whether a measured UKI booted (its stub measured the
/// kernel into PCR 11). False unless the firmware has TPM2, which it does not
/// here.
// port: src/shared/efi-loader.c efi_measured_uki partial
fn efi_measured_uki(host: &Host) -> bool {
    if !efi_has_tpm2(host) {
        return false;
    }
    // Reached only on an EFI host with TPM2: the stub reports the PCR it used.
    let Ok(s) = efi_get_variable_string("StubPcrKernelImage-4a67b082-0a4c-41cf-b6c7-440b29bb8c4f") else {
        return false;
    };
    let no_flags = parse::AtoFlags { refuse_plus_minus: false, refuse_leading_zero: false, refuse_leading_whitespace: false };
    // TPM2_PCR_KERNEL_BOOT == 11.
    parse::safe_atou(s.trim().as_bytes(), 0, &no_flags, u64::from(u32::MAX)) == Ok(11)
}

/// `efi_measured_os()`: whether to assume a measured OS. Overridable by
/// `$SYSTEMD_FORCE_MEASURE` and the `systemd.tpm2_measured_os` kernel command
/// line, else it follows `efi_measured_uki()`.
// port: src/shared/efi-loader.c efi_measured_os tested=condition_differential
fn efi_measured_os(host: &Host) -> bool {
    if let Some(b) = (host.getenv)("SYSTEMD_FORCE_MEASURE").and_then(|e| parse::parse_boolean(&e)) {
        return b;
    }
    if let Some(b) = cmdline_get_bool(b"systemd.tpm2_measured_os", host) {
        return b;
    }
    efi_measured_uki(host)
}

// port: src/shared/condition.c condition_test_security partial
fn test_security(parameter: &[u8], host: &Host) -> Result<bool, TestError> {
    Ok(match parameter {
        b"selinux" => mac_selinux_use(),
        b"smack" => mac_smack_use(),
        // The reference build compiles AppArmor and audit out to false.
        b"apparmor" => false,
        b"audit" => false,
        b"ima" => use_ima(),
        b"tomoyo" => mac_tomoyo_use(),
        b"uefi-secureboot" => is_efi_secure_boot(host),
        b"tpm2" => has_tpm2(host),
        // detect_confidential_virtualization() reads CPUID, which needs unsafe.
        b"cvm" => return Err(TestError::NotPorted),
        b"measured-uki" => efi_measured_uki(host),
        b"measured-os" => efi_measured_os(host),
        _ => false,
    })
}

// -- Pressure (MemoryPressure, CPUPressure, IOPressure) ------------------------

/// `CGROUP_MASK_CPU`, `CGROUP_MASK_IO` and `CGROUP_MASK_MEMORY`: the bits of
/// `CGroupController` that `condition_test_psi` asks `cg_mask_supported()`
/// for in the cgroup (slice) form.
const MASK_CPU: u32 = 1 << 0;
const MASK_IO: u32 = 1 << 3;
const MASK_MEMORY: u32 = 1 << 5;

/// `LOADAVG_PRECISION_BITS`: the fractional bits of a `loadavg_t`, the
/// fixed-point type PSI averages and the threshold are compared in.
const LOADAVG_PRECISION_BITS: u32 = 11;

/// Which average line the condition looks at.
#[derive(Clone, Copy)]
enum Avg {
    /// `avg10`, the 10-second window (`/10sec`).
    Ten,
    /// `avg60`, the 1-minute window (`/1min`).
    Sixty,
    /// `avg300`, the 5-minute window (`/5min`), and the default.
    ThreeHundred,
}

/// `store_loadavg_fixed_point()`: the `loadavg_t` for the integer part `i`
/// and the two-digit fraction `f`, or `ERANGE` when a part is out of range.
// port: src/basic/parse-util.c store_loadavg_fixed_point tested=condition_differential
fn store_loadavg_fixed_point(i: u64, f: u64) -> Result<u64, i32> {
    // Validate both parts before shifting, so the shifts cannot overflow.
    if i > (u64::MAX >> LOADAVG_PRECISION_BITS) {
        return Err(ERANGE);
    }
    if f >= 100 {
        return Err(ERANGE);
    }
    // (i << 11) | DIV_ROUND_UP(f << 11, 100); f < 100 keeps the sum in range.
    let frac = (f << LOADAVG_PRECISION_BITS).div_ceil(100);
    Ok((i << LOADAVG_PRECISION_BITS) | frac)
}

/// `safe_atolu_full()` for a run of decimal digits, refusing a sign and any
/// other character, as `parse_loadavg_fixed_point()` and the `total=` field
/// parse their inputs. Empty or non-digit is `EINVAL`, overflow `ERANGE`.
fn atolu(s: &[u8]) -> Result<u64, i32> {
    if s.is_empty() || !s.iter().all(u8::is_ascii_digit) {
        return Err(EINVAL);
    }
    let mut v: u64 = 0;
    for &c in s {
        v = v.checked_mul(10).and_then(|x| x.checked_add(u64::from(c - b'0'))).ok_or(ERANGE)?;
    }
    Ok(v)
}

/// `parse_loadavg_fixed_point()`: `I.F` (as the kernel writes each PSI
/// average, e.g. `3.47`) as a `loadavg_t`.
// port: src/basic/parse-util.c parse_loadavg_fixed_point tested=condition_differential
fn parse_loadavg_fixed_point(s: &[u8]) -> Result<u64, i32> {
    let dot = s.iter().position(|&c| c == b'.').ok_or(EINVAL)?;
    let (i_str, rest) = s.split_at(dot);
    let f_str = rest.get(1..).unwrap_or_default();
    store_loadavg_fixed_point(atolu(i_str)?, atolu(f_str)?)
}

/// `is_pressure_supported()`: `Ok(false)` when any of the three
/// `/proc/pressure` files is missing or the kernel reports PSI unsupported;
/// `Ok(true)` when all three read; the read `errno` otherwise.
// port: src/basic/psi-util.c is_pressure_supported partial
fn is_pressure_supported() -> Result<bool, i32> {
    // EOPNOTSUPP, as the kernel returns for a file present without PSI.
    const EOPNOTSUPP: i32 = 95;
    for p in ["/proc/pressure/cpu", "/proc/pressure/io", "/proc/pressure/memory"] {
        match fs::read(p) {
            Ok(_) => {}
            Err(e) => {
                let e = errno(&e);
                if e == ENOENT || e == EOPNOTSUPP {
                    return Ok(false);
                }
                return Err(e);
            }
        }
    }
    Ok(true)
}

/// `read_resource_pressure_file()`: the fixed-point value of `field` on the
/// `want` (`b"some"` or `b"full"`) line of a PSI file's `data`. `ENODATA`
/// when that line is absent; `EINVAL` when the line lacks one of the four
/// fields or one of them does not parse.
// port: src/basic/psi-util.c read_resource_pressure_file partial
fn pressure_line(data: &[u8], want: &[u8], field: Avg) -> Result<u64, i32> {
    for line in data.split(|&c| c == b'\n') {
        // first_word(line, want): the line's first whitespace-delimited word
        // is exactly `want`.
        let Some(after) = line.strip_prefix(want) else {
            continue;
        };
        let rest = match after.first() {
            None => after,
            Some(c) if WHITESPACE.contains(c) => {
                let i = after.iter().position(|c| !WHITESPACE.contains(c)).unwrap_or(after.len());
                after.get(i..).unwrap_or_default()
            }
            Some(_) => continue,
        };
        // Each of avg10, avg60, avg300 and total must appear exactly once;
        // a repeat or a parse failure is EINVAL, as upstream's is.
        let (mut a10, mut a60, mut a300, mut total): (Option<u64>, Option<u64>, Option<u64>, Option<u64>) =
            (None, None, None, None);
        for tok in rest.split(|c| WHITESPACE.contains(c)).filter(|t| !t.is_empty()) {
            if let Some(v) = tok.strip_prefix(b"avg10=") {
                if a10.is_some() {
                    return Err(EINVAL);
                }
                a10 = Some(parse_loadavg_fixed_point(v)?);
            } else if let Some(v) = tok.strip_prefix(b"avg60=") {
                if a60.is_some() {
                    return Err(EINVAL);
                }
                a60 = Some(parse_loadavg_fixed_point(v)?);
            } else if let Some(v) = tok.strip_prefix(b"avg300=") {
                if a300.is_some() {
                    return Err(EINVAL);
                }
                a300 = Some(parse_loadavg_fixed_point(v)?);
            } else if let Some(v) = tok.strip_prefix(b"total=") {
                if total.is_some() {
                    return Err(EINVAL);
                }
                total = Some(atolu(v)?);
            }
        }
        // field_filled != 15: not all four fields present.
        let (Some(a10), Some(a60), Some(a300), Some(_total)) = (a10, a60, a300, total) else {
            return Err(EINVAL);
        };
        return Ok(match field {
            Avg::Ten => a10,
            Avg::Sixty => a60,
            Avg::ThreeHundred => a300,
        });
    }
    Err(ENODATA)
}

/// `read_resource_pressure()` for `field`: read `path` and parse the
/// preferred line, falling back from `full` to `some` on `ENODATA`, as
/// `condition_test_psi` does.
// port: src/basic/psi-util.c read_resource_pressure partial
fn read_resource_pressure(path: &[u8], want_full: bool, field: Avg) -> Result<u64, i32> {
    let data = fs::read(to_path(path)).map_err(|e| errno(&e))?;
    match pressure_line(&data, if want_full { b"full" } else { b"some" }, field) {
        Err(ENODATA) if want_full => pressure_line(&data, b"some", field),
        other => other,
    }
}

/// `cg_pid_get_path(getpid_cached())`: the unified-hierarchy path of this
/// process, from the `0::` line of `/proc/self/cgroup`.
// port: src/basic/cgroup-util.c cg_pid_get_path partial
fn cg_self_path() -> Result<Vec<u8>, i32> {
    let data = fs::read("/proc/self/cgroup").map_err(|e| errno(&e))?;
    for line in data.split(|&c| c == b'\n') {
        let Some(rest) = line.strip_prefix(b"0:") else {
            continue;
        };
        let Some(colon) = rest.iter().position(|&c| c == b':') else {
            continue;
        };
        let path = rest.get(colon + 1..).unwrap_or_default();
        if path.starts_with(b"/../") {
            return Err(EUNATCH);
        }
        let path = path.strip_suffix(b" (deleted)").unwrap_or(path);
        return Ok(path.to_vec());
    }
    Err(ENODATA)
}

/// `condition_test_psi()`: whether the `memory`, `cpu` or `io` pressure
/// named by `kind` is at or below the threshold in `parameter`
/// (`[SLICE:]PERCENT[/TIMESPAN]`). A missing kernel (`/proc/pressure` or the
/// cgroup controller absent) makes the condition hold, as upstream's does.
// port: src/shared/condition.c condition_test_psi tested=condition_differential
fn test_psi(kind: &str, parameter: &[u8]) -> Result<bool, TestError> {
    // is_pressure_supported() == 0 (false) skips; an error, like upstream's
    // `!` on a negative return, falls through and reads the files below.
    if is_pressure_supported() == Ok(false) {
        return Ok(true);
    }
    let pressure_type: &[u8] = match kind {
        "MemoryPressure" => b"memory",
        "CPUPressure" => b"cpu",
        _ => b"io",
    };

    // extract_many_words(&p, ":", 0, &first, &second).
    let mut p = Some(parameter);
    let Some(first) = next_word(&mut p, Some(b":"), ExtractFlags::NONE)? else {
        return Err(TestError::Errno(EINVAL));
    };
    let second = next_word(&mut p, Some(b":"), ExtractFlags::NONE)?;

    // pressure_path, which line to prefer, and the percent/timespan text.
    let (pressure_path, want_full, value): (Vec<u8>, bool, Vec<u8>) = match second {
        // One word: the global system pressure. cpu reports no usable `full`
        // line at system level, so it prefers `some`.
        None => {
            let path = [b"/proc/pressure/".as_slice(), pressure_type].concat();
            (path, pressure_type != b"cpu", first)
        }
        // A slice: the controller's pressure file under the slice's cgroup.
        Some(second) => {
            let required = match kind {
                "MemoryPressure" => MASK_MEMORY,
                "CPUPressure" => MASK_CPU,
                _ => MASK_IO,
            };
            let slice = strstrip(&first);
            let mask = cg_mask_supported()?;
            if mask & required != required {
                return Ok(true);
            }
            let mut slice_path = crate::cgroup::slice_to_path(slice)?;
            // We might run under the user manager: prefix the slice with our
            // own cgroup, less a trailing init.scope.
            let root_scope = cg_self_path()?;
            let root = root_scope.strip_suffix(b"/init.scope").unwrap_or(&root_scope);
            if !(root.is_empty() || root == b"/") {
                slice_path = path::join(root, &slice_path);
            }
            let controller = [pressure_type, b".pressure"].concat();
            (crate::cgroup::get_path(&slice_path, &controller), true, second)
        }
    };

    // extract_many_words(&value, "/", 0, &third, &fourth).
    let mut v = Some(value.as_slice());
    let Some(third) = next_word(&mut v, Some(b"/"), ExtractFlags::NONE)? else {
        return Err(TestError::Errno(EINVAL));
    };
    let fourth = next_word(&mut v, Some(b"/"), ExtractFlags::NONE)?;
    let field = match fourth {
        None => Avg::ThreeHundred,
        Some(fourth) => {
            // skip_leading_chars(fourth, WHITESPACE).
            let i = fourth.iter().position(|c| !WHITESPACE.contains(c)).unwrap_or(fourth.len());
            let timespan = fourth.get(i..).unwrap_or_default();
            if timespan.starts_with(b"10sec") {
                Avg::Ten
            } else if timespan.starts_with(b"1min") {
                Avg::Sixty
            } else if timespan.starts_with(b"5min") {
                Avg::ThreeHundred
            } else {
                return Err(TestError::Errno(EINVAL));
            }
        }
    };

    let permyriad = percent::parse_permyriad(strstrip(&third))?;
    let limit = store_loadavg_fixed_point(permyriad / 100, permyriad % 100)?;

    let current = match read_resource_pressure(&pressure_path, want_full, field) {
        // The cgroup went away between the PSI check and here: skip.
        Err(ENOENT) => return Ok(true),
        other => other?,
    };
    Ok(current <= limit)
}

/// `condition_test()` before the `!` is applied: whether the condition of
/// type `kind` (`PathExists`, as `Condition::kind` has it) holds for
/// `parameter`.
// port: src/shared/condition.c condition_test partial
// port: src/shared/condition.c condition_test_path_exists partial
// port: src/shared/condition.c condition_test_path_is_directory tested=condition_differential
// port: src/shared/condition.c condition_test_path_is_symbolic_link tested=condition_differential
// port: src/shared/condition.c condition_test_path_is_socket tested=condition_differential
// port: src/shared/condition.c condition_test_file_not_empty tested=condition_differential
// port: src/shared/condition.c condition_test_file_is_executable tested=condition_differential
pub fn condition_test(kind: &str, parameter: &[u8], host: &Host) -> Result<bool, TestError> {
    let meta = || fs::metadata(to_path(parameter));
    match kind {
        "PathExists" => Ok(meta().is_ok()),
        "PathExistsGlob" => Ok(test_path_exists_glob(parameter)),
        "PathIsDirectory" => Ok(meta().is_ok_and(|m| m.is_dir())),
        "PathIsSymbolicLink" => Ok(fs::symlink_metadata(to_path(parameter)).is_ok_and(|m| m.file_type().is_symlink())),
        "PathIsSocket" => Ok(meta().is_ok_and(|m| m.file_type().is_socket())),
        "PathIsMountPoint" => Ok(test_path_is_mount_point(parameter)),
        "PathIsReadWrite" => Ok(test_path_is_read_write(parameter)),
        "PathIsEncrypted" => Ok(test_path_is_encrypted(parameter)),
        "NeedsUpdate" => Ok(test_needs_update(parameter, host)),
        "DirectoryNotEmpty" => Ok(test_directory_not_empty(parameter)),
        "FileNotEmpty" => Ok(meta().is_ok_and(|m| m.is_file() && m.len() > 0)),
        "FileIsExecutable" => Ok(meta().is_ok_and(|m| m.is_file() && m.permissions().mode() & 0o111 != 0)),
        "KernelModuleLoaded" => test_kernel_module_loaded(parameter),
        "KernelCommandLine" => test_kernel_command_line(parameter, host),
        "Version" => test_version(parameter),
        "OSRelease" => test_osrelease(parameter, host),
        "MachineTag" => Ok(test_machine_tag(parameter, host)),
        "Environment" => Ok(host.environment.iter().any(|e| assignment_matches(e, parameter))),
        "User" => test_user(parameter, host),
        "Group" => test_group(parameter),
        "Host" => Ok(test_host(parameter, host)),
        "Fraction" => test_fraction(parameter),
        "FirstBoot" => test_first_boot(parameter, host),
        "CPUs" => test_cpus(parameter),
        "Architecture" => Ok(test_architecture(parameter)),
        "Memory" => test_memory(parameter),
        "ACPower" => test_ac_power(parameter),
        "Firmware" => test_firmware(parameter, host),
        "Security" => test_security(parameter, host),
        "Capability" => test_capability(parameter),
        "Credential" => test_credential(parameter, host),
        "ControlGroupController" => test_control_group_controller(parameter),
        "MemoryPressure" | "CPUPressure" | "IOPressure" => test_psi(kind, parameter),
        _ => Err(TestError::NotPorted),
    }
}

/// What testing a list gave.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ListResult {
    /// `condition_test_list()`: positive if the list holds, zero if not,
    /// negative for the `errno` of a condition that could not be tested.
    pub result: i32,
    /// What upstream logs for each condition it tests, in that order,
    /// without the unit in front: `ConditionPathExists=/etc succeeded.`
    pub log: Vec<Vec<u8>>,
}

/// A condition of a type that is not ported: the list has no result.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NotPorted {
    /// `ConditionVirtualization`, `AssertMemory`
    pub name: String,
}

/// `strerror()` as glibc words it.
fn strerror(e: i32) -> String {
    let s = io::Error::from_raw_os_error(e).to_string();
    match s.rfind(" (os error ") {
        Some(i) => s.get(..i).unwrap_or(&s).to_owned(),
        None => s,
    }
}

/// `condition_test_list()` for `Unit::conditions` (`prefix` is
/// `Condition`) or `Unit::asserts` (`Assert`), which are in the order of
/// the unit file. Upstream puts each new condition in front of its list,
/// so the last one of the file is tested first.
// port: src/shared/condition.c condition_test_list tested=condition_differential
pub fn condition_test_list(list: &[Condition], prefix: &str, host: &Host) -> Result<ListResult, NotPorted> {
    let mut results: Vec<Tested> = Vec::new();
    let mut log = Vec::new();
    for c in list.iter().rev() {
        let name = format!("{prefix}{}", c.kind);
        let r = match condition_test(c.kind, &c.parameter, host) {
            Ok(b) => i32::from(b),
            Err(TestError::Errno(e)) => -e.abs().max(1),
            Err(TestError::NotPorted) => return Err(NotPorted { name }),
        };
        let r = apply_negate(r, c.negate);
        let marks = format!("{}{}", if c.trigger { "|" } else { "" }, if c.negate { "!" } else { "" });
        let mut line = Vec::new();
        if r < 0 {
            line.extend_from_slice(format!("Couldn't determine result for {name}={marks}").as_bytes());
            line.extend_from_slice(&c.parameter);
            line.extend_from_slice(format!(": {}", strerror(-r)).as_bytes());
        } else {
            line.extend_from_slice(format!("{name}={marks}").as_bytes());
            line.extend_from_slice(&c.parameter);
            line.extend_from_slice(if r > 0 { b" succeeded." } else { b" failed." });
        }
        log.push(line);
        results.push(Tested { trigger: c.trigger, result: r });
        if !c.trigger && r == 0 {
            // The list is false; upstream tests no further.
            break;
        }
    }
    Ok(ListResult { result: combine(&results), log })
}

#[cfg(test)]
mod tests {
    use super::*;

    const ALL: CompareFlags = CompareFlags { allow_fnmatch: true, equal_by_string: true, allow_textual: true };

    #[test]
    fn operators() {
        use CompareOperator::*;
        assert_eq!(parse_compare_operator(b"$=x", 0, ALL), Some((FnmatchEqual, 2)));
        assert_eq!(parse_compare_operator(b"!$=x", 0, ALL), Some((FnmatchUnequal, 3)));
        assert_eq!(parse_compare_operator(b"$=x", 0, ORDER_ONLY), None);
        assert_eq!(parse_compare_operator(b"<>x", 0, ALL), Some((Unequal, 2)));
        assert_eq!(parse_compare_operator(b"<=x", 0, ALL), Some((LowerOrEqual, 2)));
        assert_eq!(parse_compare_operator(b"<x", 0, ALL), Some((Lower, 1)));
        assert_eq!(parse_compare_operator(b"==x", 0, ALL), Some((Equal, 2)));
        assert_eq!(parse_compare_operator(b"=x", 0, ALL), Some((StringEqual, 1)));
        assert_eq!(parse_compare_operator(b"=x", 0, ORDER_ONLY), Some((Equal, 1)));
        assert_eq!(parse_compare_operator(b"!=x", 0, ALL), Some((StringUnequal, 2)));
        assert_eq!(parse_compare_operator(b"!=x", 0, ORDER_ONLY), Some((Unequal, 2)));
        assert_eq!(parse_compare_operator(b"gex", 0, ALL), Some((GreaterOrEqual, 2)));
        assert_eq!(parse_compare_operator(b"gex", 0, ORDER_ONLY), None);
        assert_eq!(parse_compare_operator(b"x", 0, ALL), None);
        assert_eq!(parse_compare_operator(b"", 0, ALL), None);
        assert_eq!(parse_compare_operator(b"!", 0, ALL), None);
    }

    fn t(trigger: bool, result: i32) -> Tested {
        Tested { trigger, result }
    }

    #[test]
    fn lists() {
        assert_eq!(combine(&[]), 1);
        assert_eq!(combine(&[t(false, 1), t(false, 1)]), 1);
        assert_eq!(combine(&[t(false, 1), t(false, 0)]), 0);
        assert_eq!(combine(&[t(true, 0), t(true, 1)]), 1);
        assert_eq!(combine(&[t(true, 0), t(true, 0)]), 0);
        assert_eq!(combine(&[t(true, 0), t(false, 1)]), 0);
        // An error only counts if nothing decides before it.
        assert_eq!(combine(&[t(false, -22), t(false, 1)]), -22);
        assert_eq!(combine(&[t(false, -22), t(false, 0)]), 0);
        assert_eq!(combine(&[t(true, -22), t(true, 1)]), 1);
        assert_eq!(combine(&[t(true, -22), t(true, 0)]), -22);
        assert_eq!(combine(&[t(true, -22), t(true, -2)]), -22);
        assert_eq!(combine(&[t(false, -2), t(true, 0)]), 0);
    }

    #[test]
    fn words() {
        assert!(assignment_matches(b"quiet", b"quiet"));
        assert!(assignment_matches(b"root=/dev/sda", b"root"));
        assert!(!assignment_matches(b"rootfs=/dev/sda", b"root"));
        assert!(assignment_matches(b"root=/dev/sda", b"root=/dev/sda"));
        assert!(!assignment_matches(b"root=/dev/sdb", b"root=/dev/sda"));
    }

    #[test]
    fn tags() {
        assert!(object_tag_is_valid(b"prod"));
        assert!(object_tag_is_valid(b"role=db"));
        assert!(!object_tag_is_valid(b"-x"));
        assert!(!object_tag_is_valid(b"x-"));
        assert!(!object_tag_is_valid(b"x.=y"));
        assert!(!object_tag_is_valid(b"=y"));
        assert!(!object_tag_is_valid(b"a b"));
    }
}
