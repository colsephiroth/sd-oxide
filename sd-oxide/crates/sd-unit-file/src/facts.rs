// SPDX-License-Identifier: LGPL-2.1-or-later
//! What specifier expansion needs to know about the host, the user and the
//! manager, read from the system the way systemd v263 reads it.
//!
//! This is the thin layer around `specifier.rs`: it reads files below
//! `/proc` and `/etc`, the environment and the user database, and hands the
//! result to the verified functions there as [`Facts`]. Nothing here is
//! verified. Each function names the upstream function it follows; the
//! differential test (`tests/specifier_differential.rs`) compares the
//! expansion built on these facts with v263.
//!
//! Upstream looks a value up when a specifier asks for it. Here everything
//! is gathered once, before expansion; a value that cannot be had is kept
//! as its `errno` and only matters when its specifier is used.
//!
//! Where this differs from upstream on purpose:
//!
//! - user and group names, home directory and shell come from `/etc/passwd`
//!   and `/etc/group`, not through NSS;
//! - the host name, kernel release and architecture come from
//!   `/proc/sys/kernel/`, where upstream calls `uname()`. A `personality()`
//!   that changes `uname()`'s machine is not seen;
//! - `$SYSTEMD_DEFAULT_HOSTNAME` and `DEFAULT_HOSTNAME=` in os-release are
//!   not read: the default host name, which only matters while the kernel
//!   has none, is always upstream's fallback `localhost`;
//! - the control group specifiers `%c %r %R` (deprecated upstream) are
//!   what `unit_default_cgroup_path()` gives for the slice and control
//!   group root the caller names, not a path the manager has realized.

use crate::cgroup;
use crate::lookup::{chase, ChaseFlags};
use crate::path;
use crate::resolve::{self, Scope};
use crate::specifier::{self, Fact, Facts, Names, EINVAL, ENOENT, EUNATCH};
use crate::env_file;
use std::ffi::{OsStr, OsString};
use std::fs;
use std::io;
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::path::Path;

const ESRCH: i32 = 3;
const ENXIO: i32 = 6;
const EPERM: i32 = 1;
const ENOTDIR: i32 = 20;
const ENOPKG: i32 = 65;
const EBADMSG: i32 = 74;
const EADDRNOTAVAIL: i32 = 99;
const EUCLEAN: i32 = 117;
const ENOMEDIUM: i32 = 123;

/// `UID_NOBODY`, `GID_NOBODY`
const NOBODY: u32 = 65534;
/// `NOBODY_USER_NAME`, `NOBODY_GROUP_NAME`: build options upstream.
const NOBODY_NAME: &[u8] = b"nobody";
/// `NOLOGIN`, a build option upstream.
const NOLOGIN: &[u8] = b"/usr/bin/nologin";
/// `DEFAULT_USER_SHELL`, a build option upstream.
const DEFAULT_USER_SHELL: &[u8] = b"/bin/bash";
/// `FALLBACK_HOSTNAME`, a build option upstream.
const FALLBACK_HOSTNAME: &[u8] = b"localhost";

/// How to read an environment variable. The differential test passes the
/// environment it gave the oracle.
pub type Getenv<'a> = &'a dyn Fn(&str) -> Option<Vec<u8>>;

/// This process's environment.
pub fn process_env(name: &str) -> Option<Vec<u8>> {
    std::env::var_os(name).map(OsString::into_vec)
}

/// Why the facts of a unit cannot be gathered.
#[derive(Debug, PartialEq, Eq)]
pub enum FactsError {
    /// Not a valid unit name.
    InvalidName,
    /// A user manager cannot work out its directories: upstream's
    /// `manager_setup_prefix()` fails with this `errno` and the manager
    /// does not start.
    Prefix(i32),
}

impl std::fmt::Display for FactsError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            FactsError::InvalidName => f.write_str("not a valid unit name"),
            FactsError::Prefix(e) => {
                write!(f, "cannot find the manager's directories: {}", io::Error::from_raw_os_error(*e))
            }
        }
    }
}

impl std::error::Error for FactsError {}

/// The unit a string is expanded for.
#[derive(Debug, Clone, Copy)]
pub struct UnitInput<'a> {
    /// `Unit.id`
    pub id: &'a [u8],
    /// `Unit.fragment_path`: the unit file, if the unit has one.
    pub fragment_path: Option<&'a [u8]>,
    /// The unit's slice, for the deprecated `%c` and `%r`.
    pub slice: Option<&'a [u8]>,
    /// `Manager.cgroup_root`, for the deprecated `%c`, `%r` and `%R`.
    pub cgroup_root: &'a [u8],
}

impl<'a> UnitInput<'a> {
    /// A unit without a unit file or slice, below the root control group.
    pub fn named(id: &'a [u8]) -> UnitInput<'a> {
        UnitInput { id, fragment_path: None, slice: None, cgroup_root: b"" }
    }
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

/// `empty_or_root()` turned around: the root directory to work below, if it
/// is not `/` itself.
fn real_root(root: Option<&[u8]>) -> Option<&[u8]> {
    root.filter(|r| !r.is_empty() && r.iter().any(|&c| c != b'/'))
}

// ---------------------------------------------------------------------------
// The user.
// ---------------------------------------------------------------------------

/// `/proc/self/status`, or nothing where it cannot be read. The name of the
/// process is in there, and need not be UTF-8.
fn process_status() -> String {
    String::from_utf8_lossy(&fs::read("/proc/self/status").unwrap_or_default()).into_owned()
}

/// The first word of the line of `status` that starts with `key`.
fn status_field<'a>(status: &'a str, key: &str) -> Option<&'a str> {
    status.lines().find_map(|l| l.strip_prefix(key))?.split_whitespace().next()
}

/// `getuid()` and `getgid()`, asked of the kernel. These never fail, so
/// `%u`, `%U` and `%h` answer for the real user even where `/proc` cannot be
/// read; reading the real IDs from `/proc/self/status` instead fell back to
/// 0, and so to root, when it was missing.
#[cfg(not(verus_keep_ghost))]
fn real_ids() -> (u32, u32) {
    (rustix::process::getuid().as_raw(), rustix::process::getgid().as_raw())
}

/// Verus checks the crate with a hand-built command that does not link
/// `rustix`; it never runs this unverified function, so a placeholder stands
/// in for its compile pass.
#[cfg(verus_keep_ghost)]
fn real_ids() -> (u32, u32) {
    (0, 0)
}

/// The umask of this process, from `/proc/self/status`: `umask()` cannot
/// tell it without setting another one. None without `/proc`, and before
/// Linux 4.7, which has no such line.
pub(crate) fn umask() -> Option<u32> {
    u32::from_str_radix(status_field(&process_status(), "Umask:")?, 8).ok()
}

/// A line of `/etc/passwd` or `/etc/group` whose third field is `id`.
fn database_entry(file: &str, id: u32) -> Option<Vec<Vec<u8>>> {
    let wanted = id.to_string();
    fs::read(file).ok()?.split(|&c| c == b'\n').find_map(|line| {
        let fields: Vec<Vec<u8>> = line.split(|&c| c == b':').map(<[u8]>::to_vec).collect();
        (fields.get(2).map(Vec::as_slice) == Some(wanted.as_bytes())).then_some(fields)
    })
}

/// `synthesize_nobody()`
// port: src/basic/user-util.c synthesize_nobody
pub fn synthesize_nobody() -> bool {
    !Path::new("/etc/systemd/dont-synthesize-nobody").exists()
}

/// `uid_to_name()` and `gid_to_name()`: the name, or the number when there
/// is no entry.
pub(crate) fn id_to_name(file: &str, id: u32) -> Vec<u8> {
    if id == 0 {
        return b"root".to_vec();
    }
    if id == NOBODY && synthesize_nobody() {
        return NOBODY_NAME.to_vec();
    }
    database_entry(file, id)
        .and_then(|f| f.into_iter().next())
        .unwrap_or_else(|| id.to_string().into_bytes())
}

fn usable_path(p: &[u8]) -> bool {
    path::is_valid(p) && p.first() == Some(&b'/')
}

/// `default_root_shell()`
// port: src/basic/user-util.c default_root_shell partial
fn default_root_shell() -> &'static [u8] {
    if to_path(DEFAULT_USER_SHELL).exists() {
        DEFAULT_USER_SHELL
    } else {
        b"/bin/sh"
    }
}

/// `get_home_dir()` (`field` 5 of the passwd entry, `$HOME`) and
/// `get_shell()` (`field` 6, `$SHELL`).
fn passwd_path(getenv: Getenv, uid: u32, var: &str, field: usize) -> Fact {
    // Take the user specified one
    if let Some(e) = getenv(var).filter(|e| usable_path(e)) {
        return Ok(path::simplify(&e));
    }
    // Hardcode home directory and shell for root and nobody to avoid NSS
    if uid == 0 {
        return Ok(if field == 5 { b"/root".to_vec() } else { default_root_shell().to_vec() });
    }
    if uid == NOBODY && synthesize_nobody() {
        return Ok(if field == 5 { b"/".to_vec() } else { NOLOGIN.to_vec() });
    }
    // Check the database...
    let entry = database_entry("/etc/passwd", uid).ok_or(ESRCH)?;
    match entry.get(field) {
        Some(p) if usable_path(p) => Ok(path::simplify(p)),
        _ => Err(EINVAL),
    }
}

/// `from_home_dir()` in `sd-path.c`: an absolute `$var`, else `suffix`
/// below the home directory.
// port: src/libsystemd/sd-path/sd-path.c from_home_dir tested=specifier_differential
fn from_home_dir(getenv: Getenv, home: &Fact, var: &str, suffix: &[u8]) -> Fact {
    if let Some(e) = getenv(var).filter(|e| e.first() == Some(&b'/')) {
        return Ok(e);
    }
    Ok(path::join(home.as_ref().map_err(|e| *e)?, suffix))
}

// ---------------------------------------------------------------------------
// The host.
// ---------------------------------------------------------------------------

/// `getenv_tmp_dir()` and `tmp_dir_internal()`: the first of `$TMPDIR`,
/// `$TEMP` and `$TMP` that is an absolute, normalized path to a directory,
/// else `def` if that is one.
// port: src/basic/fs-util.c getenv_tmp_dir tested=specifier_differential
// port: src/basic/fs-util.c tmp_dir_internal tested=specifier_differential
pub fn tmp_dir(getenv: Getenv, def: &[u8]) -> Result<Vec<u8>, i32> {
    fn is_dir(p: &[u8]) -> Result<(), i32> {
        match fs::metadata(to_path(p)) {
            Ok(m) if m.is_dir() => Ok(()),
            Ok(_) => Err(ENOTDIR),
            Err(e) => Err(errno(&e)),
        }
    }
    // Remember first error, to make this more debuggable
    let mut first = None;
    for var in ["TMPDIR", "TEMP", "TMP"] {
        let Some(e) = getenv(var) else {
            continue;
        };
        let r = if e.first() != Some(&b'/') {
            Err(ENOTDIR)
        } else if !path::is_normalized(&e) {
            Err(EPERM)
        } else {
            is_dir(&e)
        };
        match r {
            Ok(()) => return Ok(e),
            Err(err) => {
                first.get_or_insert(err);
            }
        }
    }
    match is_dir(def) {
        Ok(()) => Ok(def.to_vec()),
        Err(e) => Err(first.unwrap_or(e)),
    }
}

/// `sd_id128_from_string()`: 32 hex digits, or the same with the dashes of
/// a UUID.
// port: src/libsystemd/sd-id128/sd-id128.c sd_id128_from_string tested=specifier_differential
pub(crate) fn id128_from_string(s: &[u8]) -> Option<[u8; 16]> {
    let (mut s, mut is_guid) = (s, false);
    if s.len() >= 9 && s.get(..9).is_some_and(|p| p.eq_ignore_ascii_case(b"urn:uuid:")) {
        s = s.get(9..)?;
        is_guid = true;
    }
    let hex = |c: u8| (c as char).to_digit(16).map(|d| d as u8);
    let mut out = [0u8; 16];
    let (mut n, mut i) = (0, 0);
    while n < 16 {
        let c = *s.get(i)?;
        if c == b'-' {
            // Is this a GUID? Then be nice, and skip over the dashes
            if i == 8 {
                is_guid = true;
            } else if !(matches!(i, 13 | 18 | 23) && is_guid) {
                return None;
            }
            i += 1;
            continue;
        }
        let a = hex(c)?;
        let b = hex(*s.get(i + 1)?)?;
        *out.get_mut(n)? = (a << 4) | b;
        n += 1;
        i += 2;
    }
    (i == if is_guid { 36 } else { 32 } && s.len() == i).then_some(out)
}

/// `id128_read_fd()` with `ID128_REFUSE_NULL`, then the ID as 32 hex
/// digits. `uuid` chooses between `ID128_FORMAT_UUID` and
/// `ID128_FORMAT_PLAIN`.
// port: src/libsystemd/sd-id128/id128-util.c id128_read_fd partial
pub(crate) fn id128_read(contents: &[u8], uuid: bool) -> Fact {
    // we expect a short read of either 32/33 or 36/37 chars
    let buffer = contents.get(..38).unwrap_or(contents);
    let body = match buffer.len() {
        0 => return Err(ENOMEDIUM),
        13 | 14 => {
            return Err(if b"uninitialized\n".starts_with(buffer) { ENOPKG } else { EINVAL });
        }
        l @ (32 | 33 | 36 | 37) => {
            let plain = l < 36;
            let body_len = if plain { 32 } else { 36 };
            if l > body_len && buffer.last() != Some(&b'\n') {
                return Err(EUCLEAN);
            }
            if plain == uuid {
                return Err(EUCLEAN);
            }
            buffer.get(..body_len).unwrap_or(buffer)
        }
        _ => return Err(EUCLEAN),
    };
    // The buffer is a C string upstream: it ends at a NUL.
    let body = body.split(|&c| c == 0).next().unwrap_or(body);
    let id = id128_from_string(body).ok_or(EUCLEAN)?;
    if id == [0; 16] {
        return Err(ENOMEDIUM);
    }
    Ok(id.iter().flat_map(|b| format!("{b:02x}").into_bytes()).collect())
}

/// Reads `file` below `root`, following symlinks inside it.
fn read_below(root: Option<&[u8]>, file: &[u8]) -> io::Result<Vec<u8>> {
    let follow = ChaseFlags { nofollow: false, nonexistent: false };
    let resolved = match root {
        Some(r) => chase(&path::join(r, file), Some(r), follow)?,
        None => file.to_vec(),
    };
    fs::read(to_path(&resolved))
}

/// `specifier_machine_id()`: `id128_get_machine()`, with a missing
/// `/etc/machine-id` as `-EUNATCH`.
fn machine_id(root: Option<&[u8]>) -> Fact {
    match read_below(root, b"/etc/machine-id") {
        Ok(contents) => id128_read(&contents, false),
        Err(e) if errno(&e) == ENOENT => Err(EUNATCH),
        Err(e) => Err(errno(&e)),
    }
}

/// `sd_id128_get_boot()`
fn boot_id() -> Fact {
    match fs::read("/proc/sys/kernel/random/boot_id") {
        Ok(contents) => id128_read(&contents, true),
        Err(e) => Err(errno(&e)),
    }
}

/// `open_os_release()` and reading the file: `$SYSTEMD_OS_RELEASE`, else
/// `/etc/os-release`, else `/usr/lib/os-release`. A file with a NUL byte is
/// refused, as `read_full_file()` does when the caller wants a string.
pub(crate) fn os_release(getenv: Getenv, root: Option<&[u8]>) -> Result<Vec<u8>, i32> {
    let contents = match getenv("SYSTEMD_OS_RELEASE") {
        Some(e) => read_below(root, &e),
        None => match read_below(root, b"/etc/os-release") {
            Err(e) if errno(&e) == ENOENT => read_below(root, b"/usr/lib/os-release"),
            r => r,
        },
    };
    match contents {
        Ok(c) if c.contains(&0) => Err(EBADMSG),
        Ok(c) => Ok(c),
        // Translate error for missing os-release file to EUNATCH.
        Err(e) if errno(&e) == ENOENT => Err(EUNATCH),
        Err(e) => Err(errno(&e)),
    }
}

/// `parse_os_release_specifier()`: one field of os-release, empty when the
/// file lacks it.
// port: src/shared/specifier.c parse_os_release_specifier tested=specifier_differential
fn os_release_field(file: &Result<Vec<u8>, i32>, key: &[u8]) -> Fact {
    let contents = file.as_ref().map_err(|e| *e)?;
    env_file::last_value(contents, key).map(Option::unwrap_or_default).map_err(|()| EINVAL)
}

/// `get_pretty_hostname()`: `PRETTY_HOSTNAME=` of `/etc/machine-info`, or
/// of the file `$SYSTEMD_ETC_MACHINE_INFO` names.
fn pretty_hostname(getenv: Getenv) -> Option<Vec<u8>> {
    let file = getenv("SYSTEMD_ETC_MACHINE_INFO").unwrap_or_else(|| b"/etc/machine-info".to_vec());
    let contents = fs::read(to_path(&file)).ok().filter(|c| !c.contains(&0))?;
    env_file::last_value(&contents, b"PRETTY_HOSTNAME").ok().flatten().filter(|v| !v.is_empty())
}

/// `architecture_to_string(uname_architecture())`. Upstream's table only
/// has the machines of the architecture family it was built for; this one
/// has them all.
fn architecture() -> Fact {
    let machine = first_line("/proc/sys/kernel/arch").unwrap_or_else(|| std::env::consts::ARCH.as_bytes().to_vec());
    let le = cfg!(target_endian = "little");
    let name: &[u8] = match machine.as_slice() {
        b"x86_64" => b"x86-64",
        b"i686" | b"i586" | b"i486" | b"i386" | b"x86" => b"x86",
        b"aarch64" => b"arm64",
        b"aarch64_be" => b"arm64-be",
        b"armv8l" | b"armv7ml" | b"armv7l" | b"armv6l" | b"armv5tl" | b"armv5tel" | b"armv5tejl" | b"armv4tl"
        | b"armv4l" | b"arm" => b"arm",
        b"armv8b" | b"armv7mb" | b"armv7b" | b"armv6b" | b"armv5tejb" | b"armv5teb" | b"armv5tb" | b"armv4tb"
        | b"armv4b" => b"arm-be",
        b"arceb" => b"arc-be",
        b"crisv32" => b"cris",
        b"mips64" if le => b"mips64-le",
        b"mips" if le => b"mips-le",
        b"ppc64le" | b"powerpc64" if le => b"ppc64-le",
        b"powerpc64" => b"ppc64",
        b"ppcle" => b"ppc-le",
        b"powerpc" => b"ppc",
        b"riscv" => {
            if cfg!(target_pointer_width = "32") {
                b"riscv32"
            } else {
                b"riscv64"
            }
        }
        b"sh5" => b"sh64",
        b"sh4a" | b"sh4" | b"sh3" | b"sh2a" | b"sh2" => b"sh",
        other => other,
    };
    Ok(name.to_vec())
}

// ---------------------------------------------------------------------------
// Control groups, for the deprecated %c and %r.
// ---------------------------------------------------------------------------

/// `unit_default_cgroup_path()` of the unit (`%c`) and of its slice (`%r`).
// port: src/core/cgroup.c unit_default_cgroup_path partial
// port: src/core/unit-printf.c specifier_cgroup partial
// port: src/core/unit-printf.c specifier_cgroup_slice partial
// port: src/core/unit-printf.c specifier_cgroup_root partial
fn cgroup_paths(unit: &UnitInput) -> (Fact, Fact) {
    let root: &[u8] = if unit.cgroup_root.is_empty() { b"/" } else { unit.cgroup_root };
    let slice_path = match unit.slice {
        Some(s) if s != b"-.slice" => Some(cgroup::slice_to_path(s)),
        _ => None,
    };
    let slice = match &slice_path {
        Some(p) => p.clone().map(|p| path::join(root, &p)),
        None => Ok(unit.cgroup_root.to_vec()),
    };
    let own = if unit.id == b"-.slice" {
        Ok(unit.cgroup_root.to_vec())
    } else {
        slice_path.unwrap_or(Ok(Vec::new())).and_then(|sp| Ok(path::join(&path::join(root, &sp), &cgroup::escape(unit.id)?)))
    };
    (own, slice)
}

// ---------------------------------------------------------------------------
// Putting it together.
// ---------------------------------------------------------------------------

/// The facts no unit is needed for. `root` is the directory the machine ID
/// and os-release are read below, and with one, even an empty one or `/`,
/// the temporary directories are fixed. The name specifiers and the unit's
/// are left failing.
pub fn generic(root: Option<&[u8]>, getenv: Getenv) -> Facts {
    let any_root = root.is_some();
    let root = real_root(root);
    let (uid, gid) = real_ids();
    let home = passwd_path(getenv, uid, "HOME", 5);
    let os = os_release(getenv, root);
    let invalid = || Err(EINVAL);
    let fixed_tmp = |def: &[u8]| {
        // If root dir is set, don't honour $TMP or similar
        if any_root {
            Ok(def.to_vec())
        } else {
            tmp_dir(getenv, def)
        }
    };
    Facts {
        names: Names {
            full: invalid(),
            prefix_and_instance: invalid(),
            prefix: invalid(),
            instance: invalid(),
            last_component: invalid(),
            prefix_unescaped: invalid(),
            instance_unescaped: invalid(),
            last_component_unescaped: invalid(),
            filename: invalid(),
        },
        real_path: Err(ENOENT),
        real_directory: Err(ENOENT),
        cgroup: invalid(),
        cgroup_slice: invalid(),
        cgroup_root: invalid(),
        runtime_dir: Vec::new(),
        state_dir: Vec::new(),
        cache_dir: Vec::new(),
        logs_dir: Vec::new(),
        config_dir: Vec::new(),
        shared_dir: from_home_dir(getenv, &home, "XDG_DATA_HOME", b".local/share"),
        uid,
        gid,
        user_name: id_to_name("/etc/passwd", uid),
        group_name: id_to_name("/etc/group", gid),
        shell: passwd_path(getenv, uid, "SHELL", 6),
        home,
        tmp_dir: fixed_tmp(b"/tmp"),
        var_tmp_dir: fixed_tmp(b"/var/tmp"),
        nodename: first_line("/proc/sys/kernel/hostname").unwrap_or_default(),
        default_hostname: FALLBACK_HOSTNAME.to_vec(),
        pretty_hostname: pretty_hostname(getenv),
        architecture: architecture(),
        boot_id: boot_id(),
        machine_id: machine_id(root),
        kernel_release: first_line("/proc/sys/kernel/osrelease").ok_or(ENOENT),
        os_id: os_release_field(&os, b"ID"),
        os_version_id: os_release_field(&os, b"VERSION_ID"),
        os_build_id: os_release_field(&os, b"BUILD_ID"),
        os_variant_id: os_release_field(&os, b"VARIANT_ID"),
        os_image_id: os_release_field(&os, b"IMAGE_ID"),
        os_image_version: os_release_field(&os, b"IMAGE_VERSION"),
    }
}

/// The facts for `unit_full_printf()` and `unit_name_printf()` on a unit of
/// the system or of a user manager.
pub fn unit(scope: Scope, unit: &UnitInput, getenv: Getenv) -> Result<Facts, FactsError> {
    // What `unit_add_name()` in `src/core/unit.c` asks of a unit's name: no
    // template, and an instance only of a type that has templates.
    let parts = resolve::parse(unit.id).ok_or(FactsError::InvalidName)?;
    if parts.is_template() || (parts.is_instance() && !resolve::may_template(parts.ty)) {
        return Err(FactsError::InvalidName);
    }
    let mut f = generic(None, getenv);
    f.names = specifier::unit_names(unit.id).ok_or(FactsError::InvalidName)?;

    // `specifier_real_path()` and `specifier_real_directory()`
    f.real_path = match unit.fragment_path {
        Some(p) => chase(p, None, ChaseFlags { nofollow: false, nonexistent: false }).map_err(|e| errno(&e)),
        None => Err(ENOENT),
    };
    f.real_directory = f.real_path.clone().and_then(|p| match p.iter().rposition(|&c| c == b'/') {
        // The root directory has no directory above it.
        _ if p == b"/" => Err(EADDRNOTAVAIL),
        Some(0) => Ok(b"/".to_vec()),
        Some(i) => Ok(p.get(..i).unwrap_or(&p).to_vec()),
        None => Err(EINVAL),
    });

    (f.cgroup, f.cgroup_slice) = cgroup_paths(unit);
    f.cgroup_root = Ok(unit.cgroup_root.to_vec());

    // `manager_setup_prefix()` for a user manager, with the parts of
    // `sd_path_lookup()` it uses.
    if scope != Scope::System {
        let prefix = |r: Fact| r.map_err(FactsError::Prefix);
        f.runtime_dir = getenv("XDG_RUNTIME_DIR")
            .filter(|e| e.first() == Some(&b'/'))
            .ok_or(FactsError::Prefix(ENXIO))?;
        f.state_dir = prefix(from_home_dir(getenv, &f.home, "XDG_STATE_HOME", b".local/state"))?;
        f.cache_dir = prefix(from_home_dir(getenv, &f.home, "XDG_CACHE_HOME", b".cache"))?;
        f.config_dir = prefix(from_home_dir(getenv, &f.home, "XDG_CONFIG_HOME", b".config"))?;
        // The one directory looked up with a suffix, which simplifies it.
        f.logs_dir = path::simplify(&path::join(&f.state_dir, b"log"));
    }
    Ok(f)
}

/// The facts for `install_name_printf()` on a unit file called `name` with
/// the `DefaultInstance=` `default_instance`, read below `root`.
pub fn install(name: &[u8], default_instance: Option<&[u8]>, root: Option<&[u8]>, getenv: Getenv) -> Facts {
    let mut f = generic(root, getenv);
    f.names = specifier::install_names(name, default_instance);
    f
}

#[cfg(test)]
mod tests {
    #![allow(clippy::unwrap_used)]
    use super::*;
    use crate::specifier::{printf, PrintfError, Table, LONG_LINE_MAX};

    fn no_env(_: &str) -> Option<Vec<u8>> {
        None
    }

    fn user_env(name: &str) -> Option<Vec<u8>> {
        match name {
            "XDG_RUNTIME_DIR" => Some(b"/run/user/1000".to_vec()),
            "HOME" => Some(b"/home/someone".to_vec()),
            _ => None,
        }
    }

    fn expand(f: &Facts, scope: Scope, text: &str) -> Result<String, PrintfError> {
        printf(text.as_bytes(), LONG_LINE_MAX, Table::UnitFull, scope, f)
            .map(|v| String::from_utf8_lossy(&v).into_owned())
    }

    /// The expectations of `test_unit_printf()` in upstream's
    /// `src/test/test-unit-name.c` that do not depend on the host.
    #[test]
    fn upstream_unit_printf_examples() {
        let unit = |id: &'static [u8], slice: &'static [u8]| {
            let input = UnitInput { id, fragment_path: None, slice: Some(slice), cgroup_root: b"/cgroup-root" };
            super::unit(Scope::User, &input, &user_env).unwrap()
        };
        let check = |f: &Facts, cases: &[(&str, &str)]| {
            for (text, want) in cases {
                assert_eq!(expand(f, Scope::User, text).as_deref(), Ok(*want), "{text}");
            }
        };

        let f = unit(b"blah.service", b"app.slice");
        check(
            &f,
            &[
                ("%%", "%"),
                ("%%s", "%s"),
                ("%,", "%,"),
                ("%", "%"),
                ("%i", ""),
                ("%I", ""),
                ("%j", "blah"),
                ("%J", "blah"),
                ("%n", "blah.service"),
                ("%N", "blah"),
                ("%p", "blah"),
                ("%P", "blah"),
                ("%f", "/blah"),
                ("%d", "/run/user/1000/credentials/blah.service"),
                ("%t", "/run/user/1000"),
                ("%S", "/home/someone/.local/state"),
                ("%L", "/home/someone/.local/state/log"),
                ("%C", "/home/someone/.cache"),
                ("%E", "/home/someone/.config"),
                ("%D", "/home/someone/.local/share"),
                ("%h", "/home/someone"),
                ("%c", "/cgroup-root/app.slice/blah.service"),
                ("%r", "/cgroup-root/app.slice"),
                ("%R", "/cgroup-root"),
            ],
        );
        assert_eq!(expand(&f, Scope::User, "%y"), Err(PrintfError::Lookup { specifier: b'y', errno: ENOENT }));
        assert_eq!(expand(&f, Scope::User, "%x"), Err(PrintfError::Unknown { specifier: b'x' }));

        let f = unit(b"-.service", b"app.slice");
        check(&f, &[("%j", ""), ("%J", "")]);

        let f = unit(b"blah@foo-foo.service", b"app-blah.slice");
        check(
            &f,
            &[
                ("%i", "foo-foo"),
                ("%I", "foo/foo"),
                ("%j", "blah"),
                ("%J", "blah"),
                ("%n", "blah@foo-foo.service"),
                ("%N", "blah@foo-foo"),
                ("%p", "blah"),
                ("%P", "blah"),
                ("%f", "/foo/foo"),
                ("%d", "/run/user/1000/credentials/blah@foo-foo.service"),
                ("%c", "/cgroup-root/app.slice/app-blah.slice/blah@foo-foo.service"),
                ("%r", "/cgroup-root/app.slice/app-blah.slice"),
                ("%R", "/cgroup-root"),
            ],
        );

        let f = unit(b"blah-blah\\x2d.slice", b"blah.slice");
        check(
            &f,
            &[
                ("%i", ""),
                ("%I", ""),
                ("%j", "blah\\x2d"),
                ("%J", "blah-"),
                ("%n", "blah-blah\\x2d.slice"),
                ("%N", "blah-blah\\x2d"),
                ("%p", "blah-blah\\x2d"),
                ("%P", "blah/blah-"),
                ("%f", "/blah/blah-"),
            ],
        );
    }

    #[test]
    fn system_and_user_managers_differ() {
        let input = UnitInput::named(b"foo.service");
        let f = super::unit(Scope::System, &input, &no_env).unwrap();
        assert_eq!(
            expand(&f, Scope::System, "%u %U %g %G %t %S %C %L %E %D %d").as_deref(),
            Ok("root 0 root 0 /run /var/lib /var/cache /var/log /etc /usr/share /run/credentials/foo.service")
        );
        assert_eq!(expand(&f, Scope::Global, "%u"), Err(PrintfError::Lookup { specifier: b'u', errno: EUNATCH }));
        assert_eq!(super::unit(Scope::User, &input, &no_env).err(), Some(FactsError::Prefix(ENXIO)));

        let mut f = super::unit(Scope::User, &input, &user_env).unwrap();
        f.uid = 1234;
        f.gid = 4321;
        f.user_name = b"someone".to_vec();
        f.group_name = b"people".to_vec();
        assert_eq!(expand(&f, Scope::User, "%u %U %g %G").as_deref(), Ok("someone 1234 people 4321"));
        assert_eq!(expand(&f, Scope::System, "%u %U %g %G").as_deref(), Ok("root 0 root 0"));
    }

    /// `gethostname_full()`: this machine's host name cannot be changed for
    /// the differential test, so the rules are checked here by hand.
    #[test]
    fn host_names() {
        let mut f = super::unit(Scope::System, &UnitInput::named(b"foo.service"), &no_env).unwrap();
        f.pretty_hostname = None;
        f.default_hostname = b"fallback.example".to_vec();
        let names = |f: &Facts| expand(f, Scope::System, "%H|%l|%q");

        f.nodename = b"host.example.com".to_vec();
        assert_eq!(names(&f).as_deref(), Ok("host.example.com|host|host"));
        f.pretty_hostname = Some(b"Some Host".to_vec());
        assert_eq!(names(&f).as_deref(), Ok("host.example.com|host|Some Host"));
        f.pretty_hostname = None;

        for unset in [&b""[..], b"(none)"] {
            f.nodename = unset.to_vec();
            assert_eq!(names(&f).as_deref(), Ok("fallback.example|fallback|fallback"));
        }
        // A leading dot only matters for the short name.
        f.nodename = b".hidden".to_vec();
        assert_eq!(names(&f).as_deref(), Ok(".hidden|fallback|fallback"));
        f.default_hostname = b".bad".to_vec();
        assert_eq!(names(&f), Err(PrintfError::Lookup { specifier: b'l', errno: 12 }));
        assert_eq!(expand(&f, Scope::System, "%H").as_deref(), Ok(".hidden"));
    }

    /// From `test_slice_to_path()` in upstream's `src/test/test-cgroup-util.c`.
    #[test]
    fn slice_paths() {
        let ok = |s: &str, want: &str| assert_eq!(cgroup::slice_to_path(s.as_bytes()), Ok(want.as_bytes().to_vec()), "{s}");
        let bad = |s: &str| assert_eq!(cgroup::slice_to_path(s.as_bytes()), Err(EINVAL), "{s}");
        ok("foobar.slice", "foobar.slice");
        ok("foobar-waldo.slice", "foobar.slice/foobar-waldo.slice");
        bad("foobar-waldo.service");
        ok("-.slice", "");
        bad("--.slice");
        bad("-");
        bad("-foo-.slice");
        bad("-foo.slice");
        bad("foo-.slice");
        bad("foo--bar.slice");
        bad("foo.slice/foo--bar.slice");
        ok("a-b.slice", "a.slice/a-b.slice");
        ok("a-b-c-d-e.slice", "a.slice/a-b.slice/a-b-c.slice/a-b-c-d.slice/a-b-c-d-e.slice");
        bad("foobar@.slice");
        bad("foobar@waldo.slice");
        bad("foobar@waldo.service");
        bad("-foo@-.slice");
        bad("-foo@.slice");
        bad("foo@-.slice");
        bad("foo@@bar.slice");
        bad("foo.slice/foo@@bar.slice");
    }

    /// `getuid()` and `getgid()` answer even where `/proc` cannot be read, so
    /// `%u`, `%U` and `%h` are the real user's. Reading them from
    /// `/proc/self/status` instead fell back to 0, and so to root, when it was
    /// missing. With `/proc` in place the IDs are its first `Uid`/`Gid` field;
    /// the child run hides `/proc` and drops to an ordinary user, where the
    /// old reading would have answered 0. It is skipped where no mount
    /// namespace can be made (an unprivileged container). The specifier
    /// differential cannot cover this: its oracle, `systemd-analyze`, needs
    /// `/proc` itself.
    #[test]
    fn ids_come_from_the_kernel_not_proc() {
        use std::process::Command;

        // The child: `/proc` is hidden and we have been dropped to uid/gid 1.
        if std::env::var_os("SD_TEST_IDS_NO_PROC").is_some() {
            assert!(fs::read("/proc/self/status").is_err(), "/proc is meant to be hidden here");
            assert_eq!(real_ids(), (1, 1), "the kernel's IDs, not the old fallback to 0 (root)");
            return;
        }

        // With `/proc` readable, the IDs are its first `Uid`/`Gid` field.
        let status = process_status();
        let field = |key| status_field(&status, key).and_then(|v| v.parse::<u32>().ok());
        assert_eq!(real_ids(), (field("Uid:").unwrap(), field("Gid:").unwrap()));

        // Can a mount namespace be made here at all?
        let probe = Command::new("unshare").args(["--mount", "sh", "-c", "mount -t tmpfs tmpfs /tmp"]).status();
        if !probe.is_ok_and(|s| s.success()) {
            eprintln!("no mount namespace can be made here, not checking the IDs without /proc");
            return;
        }
        // Hide `/proc`, drop to uid/gid 1, and run the child part above.
        let child = "mount -t tmpfs tmpfs /proc && exec setpriv --reuid=1 --regid=1 --clear-groups \"$0\" \
                     --exact facts::tests::ids_come_from_the_kernel_not_proc --nocapture";
        let run = Command::new("unshare")
            .args(["--mount", "sh", "-c", child])
            .arg(std::env::current_exe().unwrap())
            .env("SD_TEST_IDS_NO_PROC", "1")
            .status()
            .unwrap();
        assert!(run.success(), "the IDs without /proc, as an ordinary user");
    }

    #[test]
    fn machine_ids() {
        assert_eq!(id128_read(b"0123456789abcdef0123456789ABCDEF\n", false), Ok(b"0123456789abcdef0123456789abcdef".to_vec()));
        assert_eq!(id128_read(b"0123456789abcdef0123456789abcdef", false), Ok(b"0123456789abcdef0123456789abcdef".to_vec()));
        assert_eq!(id128_read(b"01234567-89ab-cdef-0123-456789abcdef\n", true), Ok(b"0123456789abcdef0123456789abcdef".to_vec()));
        assert_eq!(id128_read(b"01234567-89ab-cdef-0123-456789abcdef\n", false), Err(EUCLEAN));
        assert_eq!(id128_read(b"", false), Err(ENOMEDIUM));
        assert_eq!(id128_read(b"uninitialized\n", false), Err(ENOPKG));
        assert_eq!(id128_read(b"00000000000000000000000000000000\n", false), Err(ENOMEDIUM));
        assert_eq!(id128_read(b"0123456789abcdef0123456789abcdef\n\n", false), Err(EUCLEAN));
    }
}
