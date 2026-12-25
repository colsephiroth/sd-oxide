// SPDX-License-Identifier: LGPL-2.1-or-later
//! Specifier expansion (`%n`, `%i`, `%h`, ...), ported from systemd v263 and
//! kept free of any file system, environment or user database access:
//! `facts.rs` gathers what the host, the user and the manager look like and
//! hands it to the functions here as [`Facts`].
//!
//! What is ported, and from where:
//!
//! - `specifier_printf()` in `src/shared/specifier.c` ([`printf`]), with its
//!   three kinds of failure ([`PrintfError`]): an unknown specifier
//!   (`-EBADSLT`), a result longer than the limit (`-ENAMETOOLONG`), and a
//!   specifier whose value cannot be worked out (the callback's error);
//! - the four specifier tables ([`Table`]): `unit_full_printf_full()` and
//!   `unit_name_printf()` in `src/core/unit-printf.c`,
//!   `install_name_printf()` in `src/shared/install-printf.c`, and
//!   `system_and_tmp_specifier_table` in `src/shared/specifier.c`, with
//!   `COMMON_SYSTEM_SPECIFIERS`, `COMMON_CREDS_SPECIFIERS` and
//!   `COMMON_TMP_SPECIFIERS` from `src/shared/specifier.h` ([`lookup`]);
//! - the callbacks whose result follows from the unit name
//!   (`specifier_prefix()`, `specifier_last_component()`,
//!   `specifier_filename()`, ... in `unit-printf.c`: [`unit_names`]; their
//!   `install-printf.c` counterparts, which fill in `DefaultInstance=`:
//!   [`install_names`]);
//! - the callbacks that differ between the system and the user manager:
//!   `specifier_user_name()` and friends in `specifier.c`, and the
//!   directories of `manager_setup_prefix()` in `src/core/manager.c`;
//! - what `gethostname_full()` in `src/shared/hostname-setup.c` does with
//!   the kernel's host name for `%H`, `%l` and `%q`;
//! - `specifier_escape()` ([`escape`]).
//!
//! The code sits in `verus!` and is checked by [Verus]. A plain build erases
//! the specifications and proofs. Verus proves, for all inputs:
//!
//! - nothing here panics: every index is in bounds, no arithmetic
//!   overflows, every loop and every recursion ends;
//! - [`printf`] returns exactly `printf_spec()`: the text is read left to
//!   right, `%%` is a percent sign, `%` and a byte of a table is that
//!   specifier's value, `%` and another letter or digit is an error, `%`
//!   and anything else stays as written, a `%` at the end stays, and the
//!   length limit is checked after every step that adds bytes, so the first
//!   failure from the left is the one reported;
//! - [`lookup`] returns exactly `lookup_spec()`: which specifiers each table
//!   has, and the value of each as a function of the facts and the scope.
//!   That covers the scope differences (`%u %U %g %G` are root's in the
//!   system manager, the facts' in a user manager and `-EUNATCH` for
//!   `--global`; `%t %S %C %L %E %D %d` are fixed directories in the system
//!   manager and the facts' otherwise), the host name rules, and the
//!   decimal form of the user and group ID;
//! - [`unit_names`] returns exactly what the specification says about the
//!   name specifiers of a unit: `%n %N %p %i %j` as pieces of the name
//!   located by `resolve::parse_spec()`, `%P %I %J` as
//!   `name_escape::unescape_spec()` of the pieces, and for `%f` that a result is
//!   `name_escape::path_unescape_spec()` of the instance, or of the prefix when
//!   there is no instance, and that the error is `-ENAMETOOLONG` exactly
//!   for a hashed name without instance. [`install_names`] likewise for
//!   `%n %N %p %i %j` in `[Install]`;
//! - `lemma_escape_roundtrip`: expanding an escaped string gives the string
//!   back, whatever the table and the facts, when it fits the limit;
//! - `lemma_printf_len`: a successful expansion is never longer than the
//!   limit.
//!
//! Not proved:
//!
//! - whether `%f` fails with `-EINVAL` when the unescaped path is not
//!   normalized: that is `path::is_normalized()`, which has no
//!   specification (the same gap as in `escape.rs`);
//! - anything about the facts themselves. The values of `%H %m %b %v %a %o
//!   %w ... %h %s %T %V %y %Y %c %r %R`, the user and group names, and the
//!   user manager's directories are inputs here; `facts.rs`, which reads
//!   them from the system, is not verified;
//! - that the specifications say what upstream does. They are a reading of
//!   the C code; the differential test (`tests/specifier_differential.rs`)
//!   compares the results with v263 for both managers.
//!
//! Strings are byte strings without NUL, as upstream's are C strings. A NUL
//! in the text is treated like any other byte that is no specifier.
//!
//! To check: `tools/verus.sh`.
//!
//! [Verus]: https://github.com/verus-lang/verus
// Verus proves the indexing in bounds, has no specification for
// `RangeInclusive::contains`, and knows the bytes of an array literal but
// not those of a byte string.
#![allow(clippy::indexing_slicing, clippy::manual_range_contains, clippy::byte_char_slices)]
// The rest ask for another spelling of the same code. It is spelled the way
// the proofs follow it.
#![allow(
    clippy::collapsible_else_if,
    clippy::collapsible_if,
    clippy::collapsible_match,
    clippy::len_zero,
    clippy::match_like_matches_macro,
    clippy::needless_return,
    clippy::question_mark,
    clippy::single_match
)]

use crate::escape as name_escape;
use crate::resolve::{self, Parts, Scope};
#[cfg(verus_keep_ghost)]
use sd_verified::json::has_no_nul;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

// ---------------------------------------------------------------------------
// Types.
// ---------------------------------------------------------------------------

pub const ENOENT: i32 = 2;

pub const ENOMEM: i32 = 12;

pub const EINVAL: i32 = 22;

pub const ENAMETOOLONG: i32 = 36;

pub const EUNATCH: i32 = 49;

pub const EBADSLT: i32 = 57;

/// `UNIT_NAME_MAX`: the limit `unit_name_printf()` and
/// `install_name_printf()` pass.
pub const UNIT_NAME_MAX: usize = 256;

/// `LONG_LINE_MAX`: the limit `unit_full_printf()` passes.
pub const LONG_LINE_MAX: usize = 1024 * 1024;

/// `PATH_MAX - 1`: the limit `unit_path_printf()` passes.
pub const PATH_PRINTF_MAX: usize = 4095;

/// `FDNAME_MAX`: the limit `unit_fd_printf()` and `unit_cred_printf()`
/// (as `CREDENTIAL_NAME_MAX`) pass.
pub const FDNAME_MAX: usize = 255;

/// The value of a specifier, or the `errno` its callback fails with.
pub type Fact = Result<Vec<u8>, i32>;

/// Which specifiers there are.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Table {
    /// `unit_name_printf()`: `%i %j %n %N %p`, the host's and the user's.
    UnitName,
    /// `unit_full_printf_full()`: everything a unit file setting may use.
    UnitFull,
    /// `install_name_printf()`: as `UnitName`, for `[Install]`.
    InstallName,
    /// `system_and_tmp_specifier_table`: the host's, `%T` and `%V`.
    SystemAndTmp,
}

/// Why a string could not be expanded.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PrintfError {
    /// `-EBADSLT`: `%` followed by a letter or digit that the table lacks.
    Unknown { specifier: u8 },
    /// `-ENAMETOOLONG`: the result is longer than the limit.
    TooLong,
    /// The value of this specifier cannot be worked out.
    Lookup { specifier: u8, errno: i32 },
}

/// What the name specifiers stand for. [`unit_names`] and
/// [`install_names`] fill this in.
pub struct Names {
    /// `%n`
    pub full: Fact,
    /// `%N`
    pub prefix_and_instance: Fact,
    /// `%p`
    pub prefix: Fact,
    /// `%i`
    pub instance: Fact,
    /// `%j`
    pub last_component: Fact,
    /// `%P`
    pub prefix_unescaped: Fact,
    /// `%I`
    pub instance_unescaped: Fact,
    /// `%J`
    pub last_component_unescaped: Fact,
    /// `%f`
    pub filename: Fact,
}

/// Everything expansion depends on besides the text.
pub struct Facts {
    pub names: Names,
    /// `%y`: the unit file with symlinks resolved, `-ENOENT` without one.
    pub real_path: Fact,
    /// `%Y`: its directory.
    pub real_directory: Fact,
    /// `%c`, deprecated: the unit's control group.
    pub cgroup: Fact,
    /// `%r`, deprecated: its slice's control group.
    pub cgroup_slice: Fact,
    /// `%R`, deprecated: the manager's control group.
    pub cgroup_root: Fact,
    /// `%t` in a user manager: `$XDG_RUNTIME_DIR`.
    pub runtime_dir: Vec<u8>,
    /// `%S` in a user manager.
    pub state_dir: Vec<u8>,
    /// `%C` in a user manager.
    pub cache_dir: Vec<u8>,
    /// `%L` in a user manager.
    pub logs_dir: Vec<u8>,
    /// `%E` in a user manager.
    pub config_dir: Vec<u8>,
    /// `%D` in a user manager.
    pub shared_dir: Fact,
    /// `getuid()`
    pub uid: u32,
    /// `getgid()`
    pub gid: u32,
    /// `uid_to_name(getuid())`
    pub user_name: Vec<u8>,
    /// `gid_to_name(getgid())`
    pub group_name: Vec<u8>,
    /// `%h`: `get_home_dir()`
    pub home: Fact,
    /// `%s`: `get_shell()`
    pub shell: Fact,
    /// `%T`
    pub tmp_dir: Fact,
    /// `%V`
    pub var_tmp_dir: Fact,
    /// The kernel's host name, `uname()`'s `nodename`.
    pub nodename: Vec<u8>,
    /// `get_default_hostname_or_fallback()`, used when the kernel has none.
    pub default_hostname: Vec<u8>,
    /// `PRETTY_HOSTNAME=` of `/etc/machine-info`, if set and not empty.
    pub pretty_hostname: Option<Vec<u8>>,
    /// `%a`
    pub architecture: Fact,
    /// `%b`
    pub boot_id: Fact,
    /// `%m`
    pub machine_id: Fact,
    /// `%v`
    pub kernel_release: Fact,
    /// `%o`
    pub os_id: Fact,
    /// `%w`
    pub os_version_id: Fact,
    /// `%B`
    pub os_build_id: Fact,
    /// `%W`
    pub os_variant_id: Fact,
    /// `%M`
    pub os_image_id: Fact,
    /// `%A`
    pub os_image_version: Fact,
}

// ---------------------------------------------------------------------------
// Specification: byte strings.
// ---------------------------------------------------------------------------

/// A fact as the specification sees it.
pub open spec fn fv(f: Fact) -> Result<Seq<u8>, i32> {
    match f {
        Ok(v) => Ok(v@),
        Err(e) => Err(e),
    }
}

/// The result of [`printf`] as the specification sees it.
pub open spec fn rv(r: Result<Vec<u8>, PrintfError>) -> Result<Seq<u8>, PrintfError> {
    match r {
        Ok(v) => Ok(v@),
        Err(e) => Err(e),
    }
}

/// `s` up to its first `c`, all of it when there is none: `strdupcspn()`.
pub open spec fn until(s: Seq<u8>, c: u8) -> Seq<u8>
    decreases s.len(),
{
    if s.len() == 0 || s[0] == c {
        Seq::empty()
    } else {
        seq![s[0]] + until(s.skip(1), c)
    }
}

/// What follows the last `c` in `s`, all of it when there is none.
pub open spec fn after_last(s: Seq<u8>, c: u8) -> Seq<u8> {
    let r = sd_verified::bytes::rindex(s, c);
    if r < 0 {
        s
    } else {
        s.subrange(r + 1, s.len() as int)
    }
}

/// A number in decimal, as `printf("%u")` writes it.
pub open spec fn dec_spec(n: nat) -> Seq<u8>
    decreases n,
{
    if n < 10 {
        seq![(b'0' + n) as u8]
    } else {
        dec_spec(n / 10).push((b'0' + n % 10) as u8)
    }
}

pub open spec fn s_root() -> Seq<u8> {
    seq![b'r', b'o', b'o', b't']
}

pub open spec fn s_none() -> Seq<u8> {
    seq![b'(', b'n', b'o', b'n', b'e', b')']
}

pub open spec fn s_run() -> Seq<u8> {
    seq![b'/', b'r', b'u', b'n']
}

pub open spec fn s_var_lib() -> Seq<u8> {
    seq![b'/', b'v', b'a', b'r', b'/', b'l', b'i', b'b']
}

pub open spec fn s_var_cache() -> Seq<u8> {
    seq![b'/', b'v', b'a', b'r', b'/', b'c', b'a', b'c', b'h', b'e']
}

pub open spec fn s_var_log() -> Seq<u8> {
    seq![b'/', b'v', b'a', b'r', b'/', b'l', b'o', b'g']
}

pub open spec fn s_etc() -> Seq<u8> {
    seq![b'/', b'e', b't', b'c']
}

pub open spec fn s_usr_share() -> Seq<u8> {
    seq![b'/', b'u', b's', b'r', b'/', b's', b'h', b'a', b'r', b'e']
}

pub open spec fn s_credentials() -> Seq<u8> {
    seq![b'/', b'c', b'r', b'e', b'd', b'e', b'n', b't', b'i', b'a', b'l', b's', b'/']
}

// ---------------------------------------------------------------------------
// Specification: the name specifiers.
// ---------------------------------------------------------------------------

/// `unit_name_to_prefix()`: the name up to the `@`, or up to the type.
pub open spec fn prefix_spec(n: Seq<u8>, p: Parts) -> Seq<u8> {
    match p.at {
        Some(a) => n.subrange(0, a as int),
        None => n.subrange(0, p.dot as int),
    }
}

/// `Unit.instance`: what is between the `@` and the type, empty for a name
/// that is no instance.
pub open spec fn instance_spec(n: Seq<u8>, p: Parts) -> Seq<u8> {
    match p.at {
        Some(a) => n.subrange(a + 1, p.dot as int),
        None => Seq::empty(),
    }
}

/// `unit_name_unescape()` as a fact.
pub open spec fn unescape_fact(s: Seq<u8>) -> Result<Seq<u8>, i32> {
    match name_escape::unescape_spec(s) {
        Some(v) => Ok(v),
        None => Err(EINVAL),
    }
}

pub open spec fn lower_hex(c: u8) -> bool {
    (b'0' <= c <= b'9') || (b'a' <= c <= b'f')
}

/// `unit_name_is_hashed()`: a plain name whose prefix ends in `_` and
/// sixteen lowercase hex digits.
pub open spec fn hashed_spec(n: Seq<u8>, p: Parts) -> bool {
    &&& p.at is None
    &&& p.dot >= 17
    &&& n[p.dot - 17] == b'_'
    &&& forall|j: int| p.dot - 16 <= j < p.dot ==> lower_hex(#[trigger] n[j])
}

/// The string `%f` unescapes as a path: the instance, else the prefix.
pub open spec fn filename_source(n: Seq<u8>, p: Parts) -> Seq<u8> {
    if p.is_instance_spec() {
        instance_spec(n, p)
    } else {
        prefix_spec(n, p)
    }
}

/// What [`unit_names`] promises about the unit called `n`.
pub open spec fn unit_names_ok(n: Seq<u8>, p: Parts, v: Names) -> bool {
    let prefix = prefix_spec(n, p);
    let instance = instance_spec(n, p);
    let last = after_last(prefix, b'-');
    &&& fv(v.full) == Ok::<Seq<u8>, i32>(n)
    &&& fv(v.prefix_and_instance) == Ok::<Seq<u8>, i32>(n.subrange(0, p.dot as int))
    &&& fv(v.prefix) == Ok::<Seq<u8>, i32>(prefix)
    &&& fv(v.instance) == Ok::<Seq<u8>, i32>(instance)
    &&& fv(v.last_component) == Ok::<Seq<u8>, i32>(last)
    &&& fv(v.prefix_unescaped) == unescape_fact(prefix)
    &&& fv(v.instance_unescaped) == unescape_fact(instance)
    &&& fv(v.last_component_unescaped) == unescape_fact(last)
    &&& match v.filename {
        Ok(q) => name_escape::path_unescape_spec(filename_source(n, p)) == Some(q@) && !(!p.is_instance_spec()
            && hashed_spec(n, p)),
        Err(e) => if !p.is_instance_spec() && hashed_spec(n, p) {
            e == ENAMETOOLONG
        } else {
            e == EINVAL
        },
    }
}

/// `unit_name_replace_instance()` of a template `n` as a fact: the instance
/// must be valid and the new name short enough.
pub open spec fn replace_instance_fact(n: Seq<u8>, p: Parts, d: Seq<u8>) -> Result<Seq<u8>, i32> {
    let a = p.at->0 as int;
    if d.len() > 0 && resolve::all_valid_spec(d) && a + 1 + d.len() + (n.len() - p.dot) < 256 {
        Ok(n.subrange(0, a + 1) + d + n.subrange(p.dot as int, n.len() as int))
    } else {
        Err(EINVAL)
    }
}

/// What [`install_names`] promises: `%n %N %p %i %j` of
/// `install_name_printf()` for a unit file called `n` with the
/// `DefaultInstance=` `d`.
pub open spec fn install_names_ok(n: Seq<u8>, d: Option<Seq<u8>>, v: Names) -> bool {
    match resolve::parse_spec(n) {
        None => {
            &&& fv(v.full) == Ok::<Seq<u8>, i32>(n)
            &&& fv(v.prefix_and_instance) == Err::<Seq<u8>, i32>(EINVAL)
            &&& fv(v.prefix) == Err::<Seq<u8>, i32>(EINVAL)
            &&& fv(v.instance) == Err::<Seq<u8>, i32>(EINVAL)
            &&& fv(v.last_component) == Err::<Seq<u8>, i32>(EINVAL)
        },
        Some(p) => {
            let prefix = prefix_spec(n, p);
            let instance = instance_spec(n, p);
            let pi = n.subrange(0, p.dot as int);
            &&& fv(v.full) == (if p.is_template_spec() && d is Some {
                replace_instance_fact(n, p, d->0)
            } else {
                Ok(n)
            })
            &&& fv(v.prefix_and_instance) == Ok::<Seq<u8>, i32>(
                if p.is_template_spec() && d is Some {
                    pi + d->0
                } else {
                    pi
                },
            )
            &&& fv(v.prefix) == Ok::<Seq<u8>, i32>(prefix)
            &&& fv(v.instance) == Ok::<Seq<u8>, i32>(
                if instance.len() > 0 {
                    instance
                } else if d is Some {
                    d->0
                } else {
                    Seq::empty()
                },
            )
            &&& fv(v.last_component) == Ok::<Seq<u8>, i32>(after_last(prefix, b'-'))
        },
    }
}

// ---------------------------------------------------------------------------
// Specification: the tables.
// ---------------------------------------------------------------------------

/// The string `gethostname_full()` starts from: the kernel's host name, or
/// the default when that is unset, or when it starts with a dot and the
/// short name is asked for.
pub open spec fn hostname_fallback(f: Facts, short: bool) -> bool {
    f.nodename@.len() == 0 || f.nodename@ == s_none() || (short && f.nodename@[0] == b'.')
}

/// `gethostname_malloc()`, `%H`.
pub open spec fn hostname_spec(f: Facts) -> Seq<u8> {
    if hostname_fallback(f, false) {
        f.default_hostname@
    } else {
        f.nodename@
    }
}

/// `gethostname_short_malloc()`, `%l`: the host name up to its first dot.
/// It returns `NULL` when even the default starts with a dot, which
/// `specifier_short_hostname()` reports as `-ENOMEM`.
pub open spec fn short_hostname_spec(f: Facts) -> Result<Seq<u8>, i32> {
    if hostname_fallback(f, true) {
        if f.default_hostname@.len() > 0 && f.default_hostname@[0] == b'.' {
            Err(ENOMEM)
        } else {
            Ok(until(f.default_hostname@, b'.'))
        }
    } else {
        Ok(until(f.nodename@, b'.'))
    }
}

/// `specifier_pretty_hostname()`, `%q`.
pub open spec fn pretty_hostname_spec(f: Facts) -> Result<Seq<u8>, i32> {
    match f.pretty_hostname {
        Some(p) => if p@.len() > 0 {
            Ok(p@)
        } else {
            short_hostname_spec(f)
        },
        None => short_hostname_spec(f),
    }
}

/// `COMMON_SYSTEM_SPECIFIERS`.
pub open spec fn system_spec(f: Facts, c: u8) -> Option<Result<Seq<u8>, i32>> {
    if c == b'a' {
        Some(fv(f.architecture))
    } else if c == b'A' {
        Some(fv(f.os_image_version))
    } else if c == b'b' {
        Some(fv(f.boot_id))
    } else if c == b'B' {
        Some(fv(f.os_build_id))
    } else if c == b'H' {
        Some(Ok(hostname_spec(f)))
    } else if c == b'l' {
        Some(short_hostname_spec(f))
    } else if c == b'q' {
        Some(pretty_hostname_spec(f))
    } else if c == b'm' {
        Some(fv(f.machine_id))
    } else if c == b'M' {
        Some(fv(f.os_image_id))
    } else if c == b'o' {
        Some(fv(f.os_id))
    } else if c == b'v' {
        Some(fv(f.kernel_release))
    } else if c == b'w' {
        Some(fv(f.os_version_id))
    } else if c == b'W' {
        Some(fv(f.os_variant_id))
    } else {
        None
    }
}

/// `COMMON_CREDS_SPECIFIERS`: root in the system manager, the calling user
/// in a user manager, and nobody yet for `--global`.
pub open spec fn creds_spec(scope: Scope, f: Facts, c: u8) -> Option<Result<Seq<u8>, i32>> {
    if c == b'g' || c == b'G' || c == b'u' || c == b'U' {
        Some(
            match scope {
                Scope::Global => Err(EUNATCH),
                Scope::System => if c == b'g' || c == b'u' {
                    Ok(s_root())
                } else {
                    Ok(dec_spec(0))
                },
                Scope::User => if c == b'g' {
                    Ok(f.group_name@)
                } else if c == b'G' {
                    Ok(dec_spec(f.gid as nat))
                } else if c == b'u' {
                    Ok(f.user_name@)
                } else {
                    Ok(dec_spec(f.uid as nat))
                },
            },
        )
    } else {
        None
    }
}

/// `COMMON_TMP_SPECIFIERS`.
pub open spec fn tmp_spec(f: Facts, c: u8) -> Option<Result<Seq<u8>, i32>> {
    if c == b'T' {
        Some(fv(f.tmp_dir))
    } else if c == b'V' {
        Some(fv(f.var_tmp_dir))
    } else {
        None
    }
}

/// The five name specifiers every unit and install table has.
pub open spec fn names_spec(f: Facts, c: u8) -> Option<Result<Seq<u8>, i32>> {
    if c == b'i' {
        Some(fv(f.names.instance))
    } else if c == b'j' {
        Some(fv(f.names.last_component))
    } else if c == b'n' {
        Some(fv(f.names.full))
    } else if c == b'N' {
        Some(fv(f.names.prefix_and_instance))
    } else if c == b'p' {
        Some(fv(f.names.prefix))
    } else {
        None
    }
}

/// `Manager.prefix[EXEC_DIRECTORY_RUNTIME]`.
pub open spec fn runtime_spec(scope: Scope, f: Facts) -> Seq<u8> {
    if scope is System {
        s_run()
    } else {
        f.runtime_dir@
    }
}

/// What only `unit_full_printf_full()` has.
pub open spec fn full_spec(scope: Scope, f: Facts, c: u8) -> Option<Result<Seq<u8>, i32>> {
    let system = scope is System;
    if c == b'I' {
        Some(fv(f.names.instance_unescaped))
    } else if c == b'J' {
        Some(fv(f.names.last_component_unescaped))
    } else if c == b'P' {
        Some(fv(f.names.prefix_unescaped))
    } else if c == b'f' {
        Some(fv(f.names.filename))
    } else if c == b'y' {
        Some(fv(f.real_path))
    } else if c == b'Y' {
        Some(fv(f.real_directory))
    } else if c == b'c' {
        Some(fv(f.cgroup))
    } else if c == b'r' {
        Some(fv(f.cgroup_slice))
    } else if c == b'R' {
        Some(fv(f.cgroup_root))
    } else if c == b'C' {
        Some(Ok(if system { s_var_cache() } else { f.cache_dir@ }))
    } else if c == b'd' {
        Some(
            match fv(f.names.full) {
                Ok(id) => Ok(runtime_spec(scope, f) + s_credentials() + id),
                Err(e) => Err(e),
            },
        )
    } else if c == b'D' {
        Some(if system { Ok(s_usr_share()) } else { fv(f.shared_dir) })
    } else if c == b'E' {
        Some(Ok(if system { s_etc() } else { f.config_dir@ }))
    } else if c == b'L' {
        Some(Ok(if system { s_var_log() } else { f.logs_dir@ }))
    } else if c == b'S' {
        Some(Ok(if system { s_var_lib() } else { f.state_dir@ }))
    } else if c == b't' {
        Some(Ok(runtime_spec(scope, f)))
    } else if c == b'h' {
        Some(fv(f.home))
    } else if c == b's' {
        Some(fv(f.shell))
    } else {
        None
    }
}

/// `a`, or `b` when `a` has nothing.
pub open spec fn or_else(a: Option<Result<Seq<u8>, i32>>, b: Option<Result<Seq<u8>, i32>>) -> Option<
    Result<Seq<u8>, i32>,
> {
    if a is Some {
        a
    } else {
        b
    }
}

/// The value of specifier `c` in a table, `None` when the table has no
/// such specifier.
pub open spec fn lookup_spec(table: Table, scope: Scope, f: Facts, c: u8) -> Option<Result<Seq<u8>, i32>> {
    match table {
        Table::UnitName | Table::InstallName => or_else(
            names_spec(f, c),
            or_else(system_spec(f, c), creds_spec(scope, f, c)),
        ),
        Table::UnitFull => or_else(
            names_spec(f, c),
            or_else(
                full_spec(scope, f, c),
                or_else(system_spec(f, c), or_else(creds_spec(scope, f, c), tmp_spec(f, c))),
            ),
        ),
        Table::SystemAndTmp => or_else(system_spec(f, c), tmp_spec(f, c)),
    }
}

// ---------------------------------------------------------------------------
// Specification: expansion.
// ---------------------------------------------------------------------------

/// `POSSIBLE_SPECIFIERS` without the percent sign: a letter or a digit.
pub open spec fn possible_spec(c: u8) -> bool {
    (b'a' <= c <= b'z') || (b'A' <= c <= b'Z') || (b'0' <= c <= b'9')
}

/// One round of `specifier_printf()`'s loop, for the byte `c`: the result
/// so far, whether an unpaired `%` is pending, and whether the round ends
/// with the length check (a specifier with an empty value skips it).
pub open spec fn round_spec(c: u8, acc: Seq<u8>, percent: bool, table: Table, scope: Scope, f: Facts) -> Result<
    (Seq<u8>, bool, bool),
    PrintfError,
> {
    if percent {
        if c == b'%' {
            Ok((acc.push(b'%'), false, true))
        } else {
            match lookup_spec(table, scope, f, c) {
                Some(Err(e)) => Err(PrintfError::Lookup { specifier: c, errno: e }),
                Some(Ok(w)) => if w.len() == 0 {
                    Ok((acc, false, false))
                } else {
                    Ok((acc + w, false, true))
                },
                None => if possible_spec(c) {
                    // Oops, an unknown specifier.
                    Err(PrintfError::Unknown { specifier: c })
                } else {
                    Ok((acc.push(b'%').push(c), false, true))
                },
            }
        }
    } else if c == b'%' {
        Ok((acc, true, true))
    } else {
        Ok((acc.push(c), false, true))
    }
}

/// `specifier_printf()` from the middle: `text` is what is left to read,
/// `acc` the result so far, and `percent` says the byte before was an
/// unpaired `%`. The whole function is this with an empty `acc` and no
/// `percent`.
pub open spec fn printf_spec(
    text: Seq<u8>,
    acc: Seq<u8>,
    percent: bool,
    max: int,
    table: Table,
    scope: Scope,
    f: Facts,
) -> Result<Seq<u8>, PrintfError>
    decreases text.len(),
{
    if text.len() == 0 {
        // If string ended with a stray %, also end with %
        if percent {
            if acc.len() + 1 > max {
                Err(PrintfError::TooLong)
            } else {
                Ok(acc.push(b'%'))
            }
        } else {
            Ok(acc)
        }
    } else {
        match round_spec(text[0], acc, percent, table, scope, f) {
            Err(e) => Err(e),
            Ok((acc2, percent2, check)) => if check && acc2.len() > max {
                Err(PrintfError::TooLong)
            } else {
                printf_spec(text.skip(1), acc2, percent2, max, table, scope, f)
            },
        }
    }
}

/// `specifier_escape()`: every `%` doubled.
pub open spec fn escape_spec(s: Seq<u8>) -> Seq<u8>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else if s[0] == b'%' {
        seq![b'%', b'%'] + escape_spec(s.skip(1))
    } else {
        seq![s[0]] + escape_spec(s.skip(1))
    }
}


// ---------------------------------------------------------------------------
// Theorems about the specification.
// ---------------------------------------------------------------------------

/// A successful expansion is never longer than the limit, whatever the
/// specifiers stand for.
pub proof fn lemma_printf_len(
    text: Seq<u8>,
    acc: Seq<u8>,
    percent: bool,
    max: int,
    table: Table,
    scope: Scope,
    f: Facts,
)
    requires
        acc.len() <= max,
    ensures
        printf_spec(text, acc, percent, max, table, scope, f) matches Ok(v) ==> v.len() <= max,
    decreases text.len(),
{
    if text.len() > 0 {
        match round_spec(text[0], acc, percent, table, scope, f) {
            Err(_) => {},
            Ok((acc2, percent2, check)) => {
                // A round without the length check leaves the result as it is.
                if !(check && acc2.len() > max) {
                    lemma_printf_len(text.skip(1), acc2, percent2, max, table, scope, f);
                }
            },
        }
    }
}

/// Every specifier of `table` that has a value has a NUL-free one. The
/// values come from [`Facts`], which `facts.rs` reads from the system as C
/// strings; the model here does not constrain them, so this is a hypothesis
/// about the input, not a fact the code enforces.
pub open spec fn facts_no_nul(table: Table, scope: Scope, f: Facts) -> bool {
    forall|c: u8| #[trigger] lookup_spec(table, scope, f, c) matches Some(Ok(w)) ==> has_no_nul(w)
}

/// Appending a nonzero byte to a NUL-free sequence keeps it NUL-free.
proof fn lemma_push_byte_no_nul(acc: Seq<u8>, c: u8)
    requires
        has_no_nul(acc),
        c != 0,
    ensures
        has_no_nul(acc.push(c)),
{
    assert forall|k: int| 0 <= k < acc.push(c).len() implies #[trigger] acc.push(c)[k] != 0 by {
        if k < acc.len() {
            assert(acc.push(c)[k] == acc[k]);
        } else {
            assert(acc.push(c)[k] == c);
        }
    }
}

/// A round adds only nonzero bytes to a NUL-free result: a copied byte of a
/// NUL-free text, a `%`, or a specifier value that `facts_no_nul` keeps
/// NUL-free.
proof fn lemma_round_no_nul(c: u8, acc: Seq<u8>, percent: bool, table: Table, scope: Scope, f: Facts)
    requires
        c != 0,
        has_no_nul(acc),
        facts_no_nul(table, scope, f),
    ensures
        round_spec(c, acc, percent, table, scope, f) matches Ok((acc2, _, _)) ==> has_no_nul(acc2),
{
    if percent {
        if c != b'%' {
            match lookup_spec(table, scope, f, c) {
                Some(Ok(w)) => {
                    assert(has_no_nul(w));
                    assert(has_no_nul(acc + w)) by {
                        assert forall|k: int| 0 <= k < (acc + w).len() implies #[trigger] (acc + w)[k] != 0 by {
                            if k < acc.len() {
                                assert((acc + w)[k] == acc[k]);
                            } else {
                                assert((acc + w)[k] == w[k - acc.len()]);
                            }
                        }
                    }
                },
                Some(Err(_)) => {},
                None => {
                    if !possible_spec(c) {
                        lemma_push_byte_no_nul(acc, b'%');
                        lemma_push_byte_no_nul(acc.push(b'%'), c);
                    }
                },
            }
        }
    } else if c != b'%' {
        lemma_push_byte_no_nul(acc, c);
    }
}

/// A successful expansion of a NUL-free text, with NUL-free specifier values
/// (`facts_no_nul`), holds no NUL byte. Only a specifier value can bring a
/// NUL into the result, and the model leaves `Facts` unconstrained: so
/// without `facts_no_nul` the result may hold one (e.g. `%m` with a
/// machine-id value that contains `\0`).
pub proof fn lemma_printf_no_nul(
    text: Seq<u8>,
    acc: Seq<u8>,
    percent: bool,
    max: int,
    table: Table,
    scope: Scope,
    f: Facts,
)
    requires
        has_no_nul(text),
        has_no_nul(acc),
        facts_no_nul(table, scope, f),
    ensures
        printf_spec(text, acc, percent, max, table, scope, f) matches Ok(v) ==> has_no_nul(v),
    decreases text.len(),
{
    if text.len() == 0 {
        if percent {
            lemma_push_byte_no_nul(acc, b'%');
        }
    } else {
        assert(text[0] != 0);
        assert(has_no_nul(text.skip(1))) by {
            assert forall|k: int| 0 <= k < text.skip(1).len() implies #[trigger] text.skip(1)[k] != 0 by {
                assert(text.skip(1)[k] == text[k + 1]);
            }
        }
        lemma_round_no_nul(text[0], acc, percent, table, scope, f);
        match round_spec(text[0], acc, percent, table, scope, f) {
            Err(_) => {},
            Ok((acc2, percent2, check)) => {
                if !(check && acc2.len() > max) {
                    lemma_printf_no_nul(text.skip(1), acc2, percent2, max, table, scope, f);
                }
            },
        }
    }
}

/// Expanding an escaped string gives the string back, whatever the table
/// and the facts say, as long as it fits the limit.
pub proof fn lemma_escape_roundtrip(s: Seq<u8>, acc: Seq<u8>, max: int, table: Table, scope: Scope, f: Facts)
    requires
        acc.len() + s.len() <= max,
    ensures
        printf_spec(escape_spec(s), acc, false, max, table, scope, f) == Ok::<Seq<u8>, PrintfError>(acc + s),
    decreases s.len(),
{
    if s.len() == 0 {
        assert(acc + s =~= acc);
    } else {
        let c = s[0];
        let e = escape_spec(s);
        let rest = escape_spec(s.skip(1));
        lemma_escape_roundtrip(s.skip(1), acc.push(c), max, table, scope, f);
        assert(acc.push(c) + s.skip(1) =~= acc + s);
        if c == b'%' {
            assert(e[0] == b'%' && e[1] == b'%');
            assert(e.skip(1)[0] == b'%');
            assert(e.skip(1).skip(1) =~= rest);
            // The first % only sets the flag, the second one prints.
            assert(round_spec(b'%', acc, false, table, scope, f) == Ok::<(Seq<u8>, bool, bool), PrintfError>(
                (acc, true, true),
            ));
            assert(round_spec(b'%', acc, true, table, scope, f) == Ok::<(Seq<u8>, bool, bool), PrintfError>(
                (acc.push(b'%'), false, true),
            ));
            assert(printf_spec(e, acc, false, max, table, scope, f) == printf_spec(
                e.skip(1),
                acc,
                true,
                max,
                table,
                scope,
                f,
            ));
        } else {
            assert(e[0] == c);
            assert(e.skip(1) =~= rest);
        }
    }
}

// ---------------------------------------------------------------------------
// The code: byte strings.
// ---------------------------------------------------------------------------

fn append(out: &mut Vec<u8>, s: &[u8])
    ensures
        final(out)@ == old(out)@ + s@,
{
    let mut i = 0;
    assert(s@.subrange(0, 0) =~= Seq::<u8>::empty());
    assert(out@ + Seq::<u8>::empty() =~= out@);
    while i < s.len()
        invariant
            i <= s.len(),
            out@ == old(out)@ + s@.subrange(0, i as int),
        decreases s.len() - i,
    {
        out.push(s[i]);
        i += 1;
        assert(out@ =~= old(out)@ + s@.subrange(0, i as int));
    }
    assert(s@.subrange(0, i as int) =~= s@);
}

fn copy(s: &[u8]) -> (v: Vec<u8>)
    ensures
        v@ == s@,
{
    let mut v = Vec::new();
    append(&mut v, s);
    assert(Seq::<u8>::empty() + s@ =~= s@);
    v
}

fn ok(s: &[u8]) -> (r: Fact)
    ensures
        fv(r) == Ok::<Seq<u8>, i32>(s@),
{
    Ok(copy(s))
}

fn fact(f: &Fact) -> (r: Fact)
    ensures
        fv(r) == fv(*f),
{
    match f {
        Ok(v) => Ok(copy(v.as_slice())),
        Err(e) => Err(*e),
    }
}

/// `s` up to its first `c`.
fn take_until(s: &[u8], c: u8) -> (v: Vec<u8>)
    ensures
        v@ == until(s@, c),
{
    let mut v = Vec::new();
    let mut i = 0;
    assert(s@.skip(0) =~= s@);
    assert(v@ + until(s@, c) =~= until(s@, c));
    while i < s.len() && s[i] != c
        invariant
            i <= s.len(),
            v@ + until(s@.skip(i as int), c) == until(s@, c),
        decreases s.len() - i,
    {
        proof {
            let t = s@.skip(i as int);
            assert(t[0] == s[i as int]);
            assert(t.skip(1) =~= s@.skip(i + 1));
            assert(v@.push(s[i as int]) + until(t.skip(1), c) =~= v@ + (seq![t[0]] + until(t.skip(1), c)));
        }
        v.push(s[i]);
        i += 1;
    }
    proof {
        let t = s@.skip(i as int);
        if i < s.len() {
            assert(t[0] == s[i as int]);
        }
        assert(until(t, c) =~= Seq::<u8>::empty());
        assert(v@ + Seq::<u8>::empty() =~= v@);
    }
    v
}

/// A number in decimal.
fn dec(n: u32) -> (v: Vec<u8>)
    ensures
        v@ == dec_spec(n as nat),
    decreases n,
{
    if n < 10 {
        let v = vec![b'0' + n as u8];
        assert(v@ =~= seq![(b'0' + n) as u8]);
        v
    } else {
        let mut v = dec(n / 10);
        v.push(b'0' + (n % 10) as u8);
        v
    }
}

fn root_name() -> (v: Vec<u8>)
    ensures
        v@ == s_root(),
{
    let v = vec![b'r', b'o', b'o', b't'];
    assert(v@ =~= s_root());
    v
}

fn is_none_name(s: &[u8]) -> (r: bool)
    ensures
        r == (s@ == s_none()),
{
    let none: [u8; 6] = [b'(', b'n', b'o', b'n', b'e', b')'];
    assert(none@ =~= s_none());
    sd_verified::bytes::bytes_eq(s, none.as_slice())
}

fn run_dir() -> (v: Vec<u8>)
    ensures
        v@ == s_run(),
{
    let v = vec![b'/', b'r', b'u', b'n'];
    assert(v@ =~= s_run());
    v
}

fn var_lib_dir() -> (v: Vec<u8>)
    ensures
        v@ == s_var_lib(),
{
    let v = vec![b'/', b'v', b'a', b'r', b'/', b'l', b'i', b'b'];
    assert(v@ =~= s_var_lib());
    v
}

fn var_cache_dir() -> (v: Vec<u8>)
    ensures
        v@ == s_var_cache(),
{
    let v = vec![b'/', b'v', b'a', b'r', b'/', b'c', b'a', b'c', b'h', b'e'];
    assert(v@ =~= s_var_cache());
    v
}

fn var_log_dir() -> (v: Vec<u8>)
    ensures
        v@ == s_var_log(),
{
    let v = vec![b'/', b'v', b'a', b'r', b'/', b'l', b'o', b'g'];
    assert(v@ =~= s_var_log());
    v
}

fn etc_dir() -> (v: Vec<u8>)
    ensures
        v@ == s_etc(),
{
    let v = vec![b'/', b'e', b't', b'c'];
    assert(v@ =~= s_etc());
    v
}

fn usr_share_dir() -> (v: Vec<u8>)
    ensures
        v@ == s_usr_share(),
{
    let v = vec![b'/', b'u', b's', b'r', b'/', b's', b'h', b'a', b'r', b'e'];
    assert(v@ =~= s_usr_share());
    v
}

fn credentials_infix() -> (v: Vec<u8>)
    ensures
        v@ == s_credentials(),
{
    let v = vec![b'/', b'c', b'r', b'e', b'd', b'e', b'n', b't', b'i', b'a', b'l', b's', b'/'];
    assert(v@ =~= s_credentials());
    v
}

// ---------------------------------------------------------------------------
// The code: the name specifiers.
// ---------------------------------------------------------------------------

/// `unit_name_unescape()` with its error as an `errno`.
fn unescape_fact_of(s: &[u8]) -> (r: Fact)
    ensures
        fv(r) == unescape_fact(s@),
{
    match name_escape::unescape(s) {
        Ok(v) => Ok(v),
        Err(_) => Err(EINVAL),
    }
}

/// What follows the last `c`.
fn take_after_last(s: &[u8], c: u8) -> (v: Vec<u8>)
    ensures
        v@ == after_last(s@, c),
{
    assert(s@.subrange(0, s.len() as int) =~= s@);
    match find_last(s, c) {
        Some(r) => copy(slice_subrange(s, r + 1, s.len())),
        None => copy(s),
    }
}

/// The last `c` in `s`.
fn find_last(s: &[u8], c: u8) -> (r: Option<usize>)
    ensures
        sd_verified::bytes::opt_int(r) == sd_verified::bytes::rindex(s@, c),
        r matches Some(i) ==> i < s.len(),
{
    let mut r = None;
    let mut i = 0;
    assert(s@.subrange(0, 0) =~= Seq::<u8>::empty());
    while i < s.len()
        invariant
            i <= s.len(),
            sd_verified::bytes::opt_int(r) == sd_verified::bytes::rindex(s@.subrange(0, i as int), c),
            r matches Some(j) ==> j < i,
        decreases s.len() - i,
    {
        assert(s@.subrange(0, i + 1).drop_last() =~= s@.subrange(0, i as int));
        if s[i] == c {
            r = Some(i);
        }
        i += 1;
    }
    assert(s@.subrange(0, i as int) =~= s@);
    r
}

fn is_lower_hex(c: u8) -> (r: bool)
    ensures
        r == lower_hex(c),
{
    (b'0' <= c && c <= b'9') || (b'a' <= c && c <= b'f')
}

/// `unit_name_is_hashed()` for a valid name.
fn is_hashed(n: &[u8], p: &Parts) -> (r: bool)
    requires
        p.wf(n@),
    ensures
        r == hashed_spec(n@, *p),
{
    if p.at.is_some() || p.dot < 17 {
        return false;
    }
    if n[p.dot - 17] != b'_' {
        return false;
    }
    let mut j = p.dot - 16;
    while j < p.dot
        invariant
            p.dot - 16 <= j <= p.dot < n.len(),
            forall|k: int| p.dot - 16 <= k < j ==> lower_hex(#[trigger] n[k]),
        decreases p.dot - j,
    {
        if !is_lower_hex(n[j]) {
            return false;
        }
        j += 1;
    }
    true
}

/// What the name specifiers of `unit_full_printf_full()` and
/// `unit_name_printf()` stand for in the unit called `id`. `None` when
/// that is no valid unit name; upstream's units always have one.
// port: src/core/unit-printf.c specifier_prefix_and_instance tested=specifier_differential
// port: src/core/unit-printf.c specifier_prefix tested=specifier_differential
// port: src/core/unit-printf.c specifier_prefix_unescaped tested=specifier_differential
// port: src/core/unit-printf.c specifier_instance_unescaped tested=specifier_differential
// port: src/core/unit-printf.c specifier_last_component tested=specifier_differential
// port: src/core/unit-printf.c specifier_last_component_unescaped tested=specifier_differential
// port: src/core/unit-printf.c specifier_filename tested=specifier_differential
pub fn unit_names(id: &[u8]) -> (r: Option<Names>)
    ensures
        match r {
            Some(v) => resolve::parse_spec(id@) matches Some(p) && unit_names_ok(id@, p, v),
            None => resolve::parse_spec(id@) is None,
        },
{
    let p = match resolve::parse(id) {
        Some(p) => p,
        None => return None,
    };
    let prefix = slice_subrange(id, 0, p.prefix_len());
    let instance = match p.at {
        Some(a) => slice_subrange(id, a + 1, p.dot),
        None => slice_subrange(id, 0, 0),
    };
    assert(prefix@ == prefix_spec(id@, p));
    assert(instance@ =~= instance_spec(id@, p));
    let last = take_after_last(prefix, b'-');
    let filename = if p.is_instance() {
        match name_escape::path_unescape(instance) {
            Ok(q) => Ok(q),
            Err(_) => Err(EINVAL),
        }
    } else if is_hashed(id, &p) {
        Err(ENAMETOOLONG)
    } else {
        match name_escape::path_unescape(prefix) {
            Ok(q) => Ok(q),
            Err(_) => Err(EINVAL),
        }
    };
    Some(
        Names {
            full: ok(id),
            prefix_and_instance: ok(slice_subrange(id, 0, p.dot)),
            prefix: ok(prefix),
            instance: ok(instance),
            last_component_unescaped: unescape_fact_of(last.as_slice()),
            last_component: Ok(last),
            prefix_unescaped: unescape_fact_of(prefix),
            instance_unescaped: unescape_fact_of(instance),
            filename,
        },
    )
}

/// What `%n %N %p %i %j` stand for in `install_name_printf()`, for a unit
/// file called `name` with the `DefaultInstance=` `default_instance`. The
/// other fields are `-EINVAL`; no install table has their specifiers.
// port: src/shared/install-printf.c specifier_name tested=specifier_differential
// port: src/shared/install-printf.c specifier_prefix tested=specifier_differential
// port: src/shared/install-printf.c specifier_prefix_and_instance tested=specifier_differential
// port: src/shared/install-printf.c specifier_instance tested=specifier_differential
// port: src/shared/install-printf.c specifier_last_component tested=specifier_differential
pub fn install_names(name: &[u8], default_instance: Option<&[u8]>) -> (v: Names)
    ensures
        install_names_ok(
            name@,
            match default_instance {
                Some(d) => Some(d@),
                None => None,
            },
            v,
        ),
{
    let p = match resolve::parse(name) {
        Some(p) => p,
        None => return Names {
            full: ok(name),
            prefix_and_instance: Err(EINVAL),
            prefix: Err(EINVAL),
            instance: Err(EINVAL),
            last_component: Err(EINVAL),
            prefix_unescaped: Err(EINVAL),
            instance_unescaped: Err(EINVAL),
            last_component_unescaped: Err(EINVAL),
            filename: Err(EINVAL),
        },
    };
    let prefix = slice_subrange(name, 0, p.prefix_len());
    let instance = match p.at {
        Some(a) => slice_subrange(name, a + 1, p.dot),
        None => slice_subrange(name, 0, 0),
    };
    assert(prefix@ == prefix_spec(name@, p));
    assert(instance@ =~= instance_spec(name@, p));
    let template = p.is_template();

    let full = match default_instance {
        Some(d) => if template {
            match p.at {
                Some(a) => if d.len() > 0 && all_valid(d) && d.len() < 256 && a + 1 + d.len() + (name.len()
                    - p.dot) < 256 {
                    let mut out = copy(slice_subrange(name, 0, a + 1));
                    append(&mut out, d);
                    append(&mut out, slice_subrange(name, p.dot, name.len()));
                    Ok(out)
                } else {
                    Err(EINVAL)
                },
                None => ok(name),
            }
        } else {
            ok(name)
        },
        None => ok(name),
    };

    let mut pi = copy(slice_subrange(name, 0, p.dot));
    match default_instance {
        Some(d) => if template {
            append(&mut pi, d);
        },
        None => {},
    }

    let i = if instance.len() > 0 {
        ok(instance)
    } else {
        match default_instance {
            Some(d) => ok(d),
            None => {
                let e: Vec<u8> = Vec::new();
                assert(e@ =~= Seq::<u8>::empty());
                Ok(e)
            },
        }
    };

    Names {
        full,
        prefix_and_instance: Ok(pi),
        prefix: ok(prefix),
        instance: i,
        last_component: Ok(take_after_last(prefix, b'-')),
        prefix_unescaped: Err(EINVAL),
        instance_unescaped: Err(EINVAL),
        last_component_unescaped: Err(EINVAL),
        filename: Err(EINVAL),
    }
}

/// `in_charset(s, "@" VALID_CHARS)`.
fn all_valid(s: &[u8]) -> (r: bool)
    ensures
        r == resolve::all_valid_spec(s@),
{
    let mut i = 0;
    while i < s.len()
        invariant
            i <= s.len(),
            forall|j: int| 0 <= j < i ==> resolve::valid_char_spec(#[trigger] s[j]),
        decreases s.len() - i,
    {
        if !valid_char(s[i]) {
            return false;
        }
        i += 1;
    }
    true
}

fn valid_char(c: u8) -> (r: bool)
    ensures
        r == resolve::valid_char_spec(c),
{
    (b'a' <= c && c <= b'z') || (b'A' <= c && c <= b'Z') || (b'0' <= c && c <= b'9') || c == b':'
        || c == b'-' || c == b'_' || c == b'.' || c == b'\\' || c == b'@'
}

// ---------------------------------------------------------------------------
// The code: the tables.
// ---------------------------------------------------------------------------

fn hostname(f: &Facts) -> (v: Vec<u8>)
    ensures
        v@ == hostname_spec(*f),
{
    if f.nodename.len() == 0 || is_none_name(f.nodename.as_slice()) {
        copy(f.default_hostname.as_slice())
    } else {
        copy(f.nodename.as_slice())
    }
}

fn short_hostname(f: &Facts) -> (r: Fact)
    ensures
        fv(r) == short_hostname_spec(*f),
{
    if f.nodename.len() == 0 || is_none_name(f.nodename.as_slice()) || f.nodename[0] == b'.' {
        if f.default_hostname.len() > 0 && f.default_hostname[0] == b'.' {
            Err(ENOMEM)
        } else {
            Ok(take_until(f.default_hostname.as_slice(), b'.'))
        }
    } else {
        Ok(take_until(f.nodename.as_slice(), b'.'))
    }
}

fn pretty_hostname(f: &Facts) -> (r: Fact)
    ensures
        fv(r) == pretty_hostname_spec(*f),
{
    match &f.pretty_hostname {
        Some(p) => if p.len() > 0 {
            ok(p.as_slice())
        } else {
            short_hostname(f)
        },
        None => short_hostname(f),
    }
}

/// The view of an optional fact.
pub open spec fn ofv(r: Option<Fact>) -> Option<Result<Seq<u8>, i32>> {
    match r {
        Some(f) => Some(fv(f)),
        None => None,
    }
}

// port: src/shared/specifier.c specifier_machine_id tested=specifier_differential
// port: src/shared/specifier.c specifier_boot_id tested=specifier_differential
// port: src/shared/specifier.c specifier_hostname tested=specifier_differential
// port: src/shared/specifier.c specifier_short_hostname tested=specifier_differential
// port: src/shared/specifier.c specifier_pretty_hostname tested=specifier_differential
// port: src/shared/specifier.c specifier_kernel_release tested=specifier_differential
// port: src/shared/specifier.c specifier_architecture tested=specifier_differential
// port: src/shared/specifier.c specifier_os_id tested=specifier_differential
// port: src/shared/specifier.c specifier_os_version_id tested=specifier_differential
// port: src/shared/specifier.c specifier_os_build_id tested=specifier_differential
// port: src/shared/specifier.c specifier_os_variant_id tested=specifier_differential
// port: src/shared/specifier.c specifier_os_image_id tested=specifier_differential
// port: src/shared/specifier.c specifier_os_image_version tested=specifier_differential
fn system(f: &Facts, c: u8) -> (r: Option<Fact>)
    ensures
        ofv(r) == system_spec(*f, c),
{
    if c == b'a' {
        Some(fact(&f.architecture))
    } else if c == b'A' {
        Some(fact(&f.os_image_version))
    } else if c == b'b' {
        Some(fact(&f.boot_id))
    } else if c == b'B' {
        Some(fact(&f.os_build_id))
    } else if c == b'H' {
        Some(Ok(hostname(f)))
    } else if c == b'l' {
        Some(short_hostname(f))
    } else if c == b'q' {
        Some(pretty_hostname(f))
    } else if c == b'm' {
        Some(fact(&f.machine_id))
    } else if c == b'M' {
        Some(fact(&f.os_image_id))
    } else if c == b'o' {
        Some(fact(&f.os_id))
    } else if c == b'v' {
        Some(fact(&f.kernel_release))
    } else if c == b'w' {
        Some(fact(&f.os_version_id))
    } else if c == b'W' {
        Some(fact(&f.os_variant_id))
    } else {
        None
    }
}

// port: src/shared/specifier.c specifier_group_name tested=specifier_differential
// port: src/shared/specifier.c specifier_group_id tested=specifier_differential
// port: src/shared/specifier.c specifier_user_name tested=specifier_differential
// port: src/shared/specifier.c specifier_user_id tested=specifier_differential
// port: src/shared/specifier.c specifier_user_home tested=specifier_differential
// port: src/shared/specifier.c specifier_user_shell tested=specifier_differential
fn creds(scope: Scope, f: &Facts, c: u8) -> (r: Option<Fact>)
    ensures
        ofv(r) == creds_spec(scope, *f, c),
{
    if c == b'g' || c == b'G' || c == b'u' || c == b'U' {
        Some(
            match scope {
                Scope::Global => Err(EUNATCH),
                Scope::System => if c == b'g' || c == b'u' {
                    Ok(root_name())
                } else {
                    Ok(dec(0))
                },
                Scope::User => if c == b'g' {
                    ok(f.group_name.as_slice())
                } else if c == b'G' {
                    Ok(dec(f.gid))
                } else if c == b'u' {
                    ok(f.user_name.as_slice())
                } else {
                    Ok(dec(f.uid))
                },
            },
        )
    } else {
        None
    }
}

// port: src/shared/specifier.c specifier_tmp_dir tested=specifier_differential
// port: src/shared/specifier.c specifier_var_tmp_dir tested=specifier_differential
fn tmp(f: &Facts, c: u8) -> (r: Option<Fact>)
    ensures
        ofv(r) == tmp_spec(*f, c),
{
    if c == b'T' {
        Some(fact(&f.tmp_dir))
    } else if c == b'V' {
        Some(fact(&f.var_tmp_dir))
    } else {
        None
    }
}

fn names(f: &Facts, c: u8) -> (r: Option<Fact>)
    ensures
        ofv(r) == names_spec(*f, c),
{
    if c == b'i' {
        Some(fact(&f.names.instance))
    } else if c == b'j' {
        Some(fact(&f.names.last_component))
    } else if c == b'n' {
        Some(fact(&f.names.full))
    } else if c == b'N' {
        Some(fact(&f.names.prefix_and_instance))
    } else if c == b'p' {
        Some(fact(&f.names.prefix))
    } else {
        None
    }
}

fn is_system(scope: Scope) -> (r: bool)
    ensures
        r == (scope is System),
{
    match scope {
        Scope::System => true,
        _ => false,
    }
}

fn runtime(scope: Scope, f: &Facts) -> (v: Vec<u8>)
    ensures
        v@ == runtime_spec(scope, *f),
{
    if is_system(scope) {
        run_dir()
    } else {
        copy(f.runtime_dir.as_slice())
    }
}

// port: src/core/unit-printf.c specifier_special_directory tested=specifier_differential
// port: src/core/unit-printf.c specifier_credentials_dir tested=specifier_differential
// port: src/core/unit-printf.c specifier_shared_data_dir tested=specifier_differential
// port: src/core/unit-printf.c bad_specifier tested=specifier_differential
fn full(scope: Scope, f: &Facts, c: u8) -> (r: Option<Fact>)
    ensures
        ofv(r) == full_spec(scope, *f, c),
{
    let sys = is_system(scope);
    if c == b'I' {
        Some(fact(&f.names.instance_unescaped))
    } else if c == b'J' {
        Some(fact(&f.names.last_component_unescaped))
    } else if c == b'P' {
        Some(fact(&f.names.prefix_unescaped))
    } else if c == b'f' {
        Some(fact(&f.names.filename))
    } else if c == b'y' {
        Some(fact(&f.real_path))
    } else if c == b'Y' {
        Some(fact(&f.real_directory))
    } else if c == b'c' {
        Some(fact(&f.cgroup))
    } else if c == b'r' {
        Some(fact(&f.cgroup_slice))
    } else if c == b'R' {
        Some(fact(&f.cgroup_root))
    } else if c == b'C' {
        Some(Ok(if sys { var_cache_dir() } else { copy(f.cache_dir.as_slice()) }))
    } else if c == b'd' {
        Some(
            match &f.names.full {
                Ok(id) => {
                    let mut d = runtime(scope, f);
                    let infix = credentials_infix();
                    append(&mut d, infix.as_slice());
                    append(&mut d, id.as_slice());
                    Ok(d)
                },
                Err(e) => Err(*e),
            },
        )
    } else if c == b'D' {
        Some(if sys { Ok(usr_share_dir()) } else { fact(&f.shared_dir) })
    } else if c == b'E' {
        Some(Ok(if sys { etc_dir() } else { copy(f.config_dir.as_slice()) }))
    } else if c == b'L' {
        Some(Ok(if sys { var_log_dir() } else { copy(f.logs_dir.as_slice()) }))
    } else if c == b'S' {
        Some(Ok(if sys { var_lib_dir() } else { copy(f.state_dir.as_slice()) }))
    } else if c == b't' {
        Some(Ok(runtime(scope, f)))
    } else if c == b'h' {
        Some(fact(&f.home))
    } else if c == b's' {
        Some(fact(&f.shell))
    } else {
        None
    }
}

/// The value of specifier `c`: the search through the table in
/// `specifier_printf()` and the call of the callback found. `None` when the
/// table has no such specifier.
// port: src/core/unit-printf.c unit_full_printf_full tested=specifier_differential
// port: src/core/unit-printf.c unit_full_printf tested=specifier_differential
// port: src/core/unit-printf.c unit_name_printf tested=specifier_differential
// port: src/shared/install-printf.c install_name_printf tested=specifier_differential
pub fn lookup(table: Table, scope: Scope, f: &Facts, c: u8) -> (r: Option<Fact>)
    ensures
        ofv(r) == lookup_spec(table, scope, *f, c),
{
    match table {
        Table::UnitName | Table::InstallName => {
            let r = names(f, c);
            if r.is_some() {
                return r;
            }
            let r = system(f, c);
            if r.is_some() {
                return r;
            }
            creds(scope, f, c)
        },
        Table::UnitFull => {
            let r = names(f, c);
            if r.is_some() {
                return r;
            }
            let r = full(scope, f, c);
            if r.is_some() {
                return r;
            }
            let r = system(f, c);
            if r.is_some() {
                return r;
            }
            let r = creds(scope, f, c);
            if r.is_some() {
                return r;
            }
            tmp(f, c)
        },
        Table::SystemAndTmp => {
            let r = system(f, c);
            if r.is_some() {
                return r;
            }
            tmp(f, c)
        },
    }
}

// ---------------------------------------------------------------------------
// The code: expansion.
// ---------------------------------------------------------------------------

fn possible(c: u8) -> (r: bool)
    ensures
        r == possible_spec(c),
{
    (b'a' <= c && c <= b'z') || (b'A' <= c && c <= b'Z') || (b'0' <= c && c <= b'9')
}

/// `specifier_printf()`: `text` with its specifiers replaced, at most
/// `max_length` bytes long.
// port: src/shared/specifier.c specifier_printf tested=specifier_differential
pub fn printf(text: &[u8], max_length: usize, table: Table, scope: Scope, facts: &Facts) -> (r: Result<
    Vec<u8>,
    PrintfError,
>)
    ensures
        rv(r) == printf_spec(text@, Seq::empty(), false, max_length as int, table, scope, *facts),
{
    let mut out: Vec<u8> = Vec::new();
    let mut percent = false;
    let mut i = 0;
    let ghost whole = printf_spec(text@, Seq::empty(), false, max_length as int, table, scope, *facts);
    assert(text@.skip(0) =~= text@);
    while i < text.len()
        invariant
            i <= text.len(),
            whole == printf_spec(text@, Seq::empty(), false, max_length as int, table, scope, *facts),
            whole == printf_spec(text@.skip(i as int), out@, percent, max_length as int, table, scope, *facts),
        decreases text.len() - i,
    {
        let c = text[i];
        let ghost before = out@;
        let ghost round = round_spec(c, before, percent, table, scope, *facts);
        proof {
            let s = text@.skip(i as int);
            assert(s[0] == c);
            assert(s.skip(1) =~= text@.skip(i + 1));
            assert(whole == match round {
                Err(e) => Err(e),
                Ok((acc2, percent2, check)) => if check && acc2.len() > max_length as int {
                    Err(PrintfError::TooLong)
                } else {
                    printf_spec(text@.skip(i + 1), acc2, percent2, max_length as int, table, scope, *facts)
                },
            });
        }
        if percent {
            percent = false;
            if c == b'%' {
                out.push(b'%');
            } else {
                match lookup(table, scope, facts, c) {
                    Some(Err(e)) => {
                        return Err(PrintfError::Lookup { specifier: c, errno: e });
                    },
                    Some(Ok(w)) => {
                        if w.len() == 0 {
                            i += 1;
                            continue;
                        }
                        append(&mut out, w.as_slice());
                    },
                    None => {
                        if possible(c) {
                            // Oops, an unknown specifier.
                            return Err(PrintfError::Unknown { specifier: c });
                        }
                        out.push(b'%');
                        out.push(c);
                    },
                }
            }
        } else if c == b'%' {
            percent = true;
        } else {
            out.push(c);
        }
        assert(round matches Ok((acc2, percent2, check)) && acc2 == out@ && percent2 == percent && check);
        if out.len() > max_length {
            return Err(PrintfError::TooLong);
        }
        i += 1;
    }
    // If string ended with a stray %, also end with %
    if percent {
        if out.len() >= max_length {
            return Err(PrintfError::TooLong);
        }
        out.push(b'%');
    }
    Ok(out)
}

/// `specifier_escape()`: every `%` doubled, so that expansion gives the
/// string back.
// port: src/shared/specifier.c specifier_escape
pub fn escape(s: &[u8]) -> (v: Vec<u8>)
    ensures
        v@ == escape_spec(s@),
{
    let mut v = Vec::new();
    let mut i = 0;
    assert(s@.skip(0) =~= s@);
    assert(v@ + escape_spec(s@) =~= escape_spec(s@));
    while i < s.len()
        invariant
            i <= s.len(),
            v@ + escape_spec(s@.skip(i as int)) == escape_spec(s@),
        decreases s.len() - i,
    {
        let c = s[i];
        proof {
            let t = s@.skip(i as int);
            assert(t[0] == c);
            assert(t.skip(1) =~= s@.skip(i + 1));
            let rest = escape_spec(t.skip(1));
            assert(v@.push(b'%').push(b'%') + rest =~= v@ + (seq![b'%', b'%'] + rest));
            assert(v@.push(c) + rest =~= v@ + (seq![c] + rest));
        }
        if c == b'%' {
            v.push(b'%');
        }
        v.push(c);
        i += 1;
    }
    assert(v@ + Seq::<u8>::empty() =~= v@);
    v
}

} // verus!

impl PrintfError {
    /// The positive `errno` value upstream's `specifier_printf()` returns
    /// the negative of.
    pub fn errno(&self) -> i32 {
        match self {
            PrintfError::Unknown { .. } => EBADSLT,
            PrintfError::TooLong => ENAMETOOLONG,
            PrintfError::Lookup { errno, .. } => *errno,
        }
    }
}

impl std::fmt::Display for PrintfError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            PrintfError::Unknown { specifier } => write!(f, "unknown specifier %{}", char::from(*specifier)),
            PrintfError::TooLong => f.write_str("the expanded string is too long"),
            PrintfError::Lookup { specifier, errno } => write!(
                f,
                "cannot resolve specifier %{}: {}",
                char::from(*specifier),
                std::io::Error::from_raw_os_error(*errno)
            ),
        }
    }
}

impl std::error::Error for PrintfError {}
