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
//! line answers a parameter ([`assignment_matches`]), which directory
//! entries do not count ([`hidden_or_backup_file`]), and the arithmetic of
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
//! Nineteen of the thirty-seven types: `PathExists`, `PathIsDirectory`,
//! `PathIsSymbolicLink`, `PathIsSocket`, `DirectoryNotEmpty`,
//! `FileNotEmpty`, `FileIsExecutable`, `KernelModuleLoaded`,
//! `KernelCommandLine`, `Version` (`systemd` and the kernel), `OSRelease`,
//! `MachineTag`, `Environment`, `User`, `Group`, `Host`, `Fraction`,
//! `FirstBoot` and `CPUs`.
//!
//! The others answer [`TestError::NotPorted`], and a list with one of them
//! has no result: `PathExistsGlob`, `PathIsMountPoint`, `PathIsReadWrite`,
//! `PathIsEncrypted`, `NeedsUpdate`, `Virtualization`, `Security`,
//! `Capability`, `ACPower`, `Architecture`, `Firmware`, `Credential`,
//! `ControlGroupController`, `Memory`, `CPUFeature`, the three
//! `…Pressure`, and `Version` for `glibc`.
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
//! - patterns are matched as glibc 2.39 does in the "C" locale
//!   (`sd_verified::fnmatch`). Upstream's manager runs in the locale of
//!   its environment, where `?` can stand for one character of UTF-8.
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
use crate::{env_file, parse};
use sd_verified::bytes::{bytes_eq, ends_with};
use sd_verified::fnmatch::fnmatch;
use sd_verified::hmac::hmac_sha256;
use sd_verified::vercmp::strverscmp_improved;
use std::collections::BTreeMap;
use std::ffi::OsStr;
use std::fs;
use std::io;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::{FileTypeExt, MetadataExt, PermissionsExt};
use std::path::Path;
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

/// `hidden_or_backup_file()`: the names `ConditionDirectoryNotEmpty=` does
/// not count.
// port: src/basic/path-util.c hidden_or_backup_file tested=condition_differential
#[allow(clippy::len_zero)] // `is_empty()` of a slice has no Verus specification
pub fn hidden_or_backup_file(name: &[u8]) -> bool {
    if name.len() == 0 {
        return false;
    }
    if name[0] == 46 || name[name.len() - 1] == 126 {
        return true;
    }
    let lost_found = [b'l', b'o', b's', b't', b'+', b'f', b'o', b'u', b'n', b'd'];
    let aquota_user = [b'a', b'q', b'u', b'o', b't', b'a', b'.', b'u', b's', b'e', b'r'];
    let aquota_group = [b'a', b'q', b'u', b'o', b't', b'a', b'.', b'g', b'r', b'o', b'u', b'p'];
    if bytes_eq(name, &lost_found) || bytes_eq(name, &aquota_user) || bytes_eq(name, &aquota_group) {
        return true;
    }
    // The suffixes, each with its dot: the name must end in one of them
    // from its last dot on, which is the case when it ends in one, as none
    // of them has a second dot.
    let s1 = [b'.', b'i', b'g', b'n', b'o', b'r', b'e'];
    let s2 = [b'.', b'r', b'p', b'm', b'n', b'e', b'w'];
    let s3 = [b'.', b'r', b'p', b'm', b's', b'a', b'v', b'e'];
    let s4 = [b'.', b'r', b'p', b'm', b'o', b'r', b'i', b'g'];
    let s5 = [b'.', b'd', b'p', b'k', b'g', b'-', b'o', b'l', b'd'];
    let s6 = [b'.', b'd', b'p', b'k', b'g', b'-', b'n', b'e', b'w'];
    let s7 = [b'.', b'd', b'p', b'k', b'g', b'-', b't', b'm', b'p'];
    let s8 = [b'.', b'd', b'p', b'k', b'g', b'-', b'd', b'i', b's', b't'];
    let s9 = [b'.', b'd', b'p', b'k', b'g', b'-', b'b', b'a', b'k'];
    let s10 = [b'.', b'd', b'p', b'k', b'g', b'-', b'b', b'a', b'c', b'k', b'u', b'p'];
    let s11 = [b'.', b'd', b'p', b'k', b'g', b'-', b'r', b'e', b'm', b'o', b'v', b'e'];
    let s12 = [b'.', b'u', b'c', b'f', b'-', b'n', b'e', b'w'];
    let s13 = [b'.', b'u', b'c', b'f', b'-', b'o', b'l', b'd'];
    let s14 = [b'.', b'u', b'c', b'f', b'-', b'd', b'i', b's', b't'];
    let s15 = [b'.', b's', b'w', b'p'];
    let s16 = [b'.', b'b', b'a', b'k'];
    let s17 = [b'.', b'o', b'l', b'd'];
    let s18 = [b'.', b'n', b'e', b'w'];
    ends_with(name, &s1) || ends_with(name, &s2) || ends_with(name, &s3) || ends_with(name, &s4)
        || ends_with(name, &s5) || ends_with(name, &s6) || ends_with(name, &s7) || ends_with(name, &s8)
        || ends_with(name, &s9) || ends_with(name, &s10) || ends_with(name, &s11) || ends_with(name, &s12)
        || ends_with(name, &s13) || ends_with(name, &s14) || ends_with(name, &s15) || ends_with(name, &s16)
        || ends_with(name, &s17) || ends_with(name, &s18)
}

/// `UINT32_SCALE_FROM_PERMYRIAD()`: parts of ten thousand as parts of
/// `UINT32_MAX`.
pub fn scale_from_permyriad(permyriad: u64) -> (r: u32)
    requires
        permyriad <= 10000,
{
    let scaled = (permyriad * 0xffff_ffffu64 + 5000) / 10000;
    assert(scaled <= 0xffff_ffff) by (nonlinear_arith)
        requires
            scaled == (permyriad * 0xffff_ffffu64 + 5000) / 10000,
            permyriad <= 10000,
    ;
    scaled as u32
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

const ENOENT: i32 = 2;
const ESRCH: i32 = 3;
const ENOTDIR: i32 = 20;
const EBADMSG: i32 = 74;
const EUNATCH: i32 = 49;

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

/// `env_name_is_valid()`, without the limit of `ARG_MAX`.
fn env_name_is_valid(e: &[u8]) -> bool {
    !e.is_empty()
        && !e.first().is_some_and(u8::is_ascii_digit)
        && e.iter().all(|c| c.is_ascii_alphanumeric() || *c == b'_')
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
        if !env_name_is_valid(&key) {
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

/// `parse_uid()`: a number that looks like a UID and is one.
// port: src/basic/user-util.c parse_uid tested=condition_differential
fn parse_uid(s: &[u8]) -> Option<u32> {
    let flags = parse::AtoFlags { refuse_plus_minus: true, refuse_leading_zero: true, refuse_leading_whitespace: true };
    let uid = parse::safe_atou(s, 10, &flags, u64::from(u32::MAX)).ok()? as u32;
    // uid_is_valid()
    (uid != u32::MAX && uid != 0xFFFF).then_some(uid)
}

/// The ID a name has in `/etc/passwd` or `/etc/group`.
fn database_id(file: &str, name: &[u8]) -> Option<u32> {
    fs::read(file).ok()?.split(|&c| c == b'\n').find_map(|line| {
        let mut fields = line.split(|&c| c == b':');
        (fields.next() == Some(name)).then(|| fields.nth(1).and_then(parse_uid))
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
    if let Some(id) = parse_uid(parameter) {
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
    if let Some(id) = parse_uid(parameter) {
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
    let permyriad = crate::settings::parse_permyriad(&percent)?;
    if permyriad == 0 {
        return Ok(false);
    }
    if permyriad >= 10000 {
        return Ok(true);
    }
    let text = [b"systemd-fraction-".as_slice(), &tag].concat();
    let mid = machine_id()?;
    Ok(condition_fraction_value(&mid, &text) < scale_from_permyriad(permyriad))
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
            Ok(e) if !hidden_or_backup_file(e.file_name().as_bytes()) => return true,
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
        "PathIsDirectory" => Ok(meta().is_ok_and(|m| m.is_dir())),
        "PathIsSymbolicLink" => Ok(fs::symlink_metadata(to_path(parameter)).is_ok_and(|m| m.file_type().is_symlink())),
        "PathIsSocket" => Ok(meta().is_ok_and(|m| m.file_type().is_socket())),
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
    fn words_and_names() {
        assert!(assignment_matches(b"quiet", b"quiet"));
        assert!(assignment_matches(b"root=/dev/sda", b"root"));
        assert!(!assignment_matches(b"rootfs=/dev/sda", b"root"));
        assert!(assignment_matches(b"root=/dev/sda", b"root=/dev/sda"));
        assert!(!assignment_matches(b"root=/dev/sdb", b"root=/dev/sda"));
        assert!(hidden_or_backup_file(b".hidden"));
        assert!(hidden_or_backup_file(b"file~"));
        assert!(hidden_or_backup_file(b"lost+found"));
        assert!(hidden_or_backup_file(b"a.b.dpkg-old"));
        assert!(!hidden_or_backup_file(b"dpkg-old"));
        assert!(!hidden_or_backup_file(b"a.dpkg-old.x"));
        assert!(!hidden_or_backup_file(b"file"));
    }

    #[test]
    fn fraction_scale() {
        assert_eq!(scale_from_permyriad(0), 0);
        assert_eq!(scale_from_permyriad(10000), u32::MAX);
        assert_eq!(scale_from_permyriad(5000), 0x8000_0000);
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
