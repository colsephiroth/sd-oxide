// SPDX-License-Identifier: LGPL-2.1-or-later
//! The state of a unit file: what `systemctl is-enabled` prints. A port of
//! `unit_file_get_state()` in systemd v263's `src/shared/install.c` and of
//! what it needs: finding the unit file of a name and following symlinks
//! to it (`install_info_discover()`), reading `[Install]`
//! (`unit_file_load()`), and looking for the symlinks that enable a unit
//! in each directory of the search path (`find_symlinks_in_scope()`).
//!
//! This is the file system access and the glue. The decisions that take
//! no I/O are in `install_rules.rs`, `path.rs` and `resolve.rs`, verified
//! with Verus. It is compared with v263's `systemctl --root=DIR
//! is-enabled` by `tests/install_differential.rs`.
//!
//! After that, what changes the file system: `mask`, `unmask`, `link`,
//! `disable`, `enable`, `reenable`, `add-wants`, `add-requires`,
//! `set-default` and `revert`, with the list of changes that `systemctl`
//! prints.
//!
//! All three scopes are built: the system manager (`systemd`), the units
//! of all users (`--global`), and one user's manager (`--user`), whose
//! search path lies below `$HOME` and `$XDG_RUNTIME_DIR` (a root directory
//! cannot be combined with `--user`, which upstream refuses with `EINVAL`).
//!
//! Not here yet: the security labels upstream gives what it makes, and
//! preset.
//!
//! What differs from upstream: symlinks are removed through the descriptor
//! of the directory they are in, and without `/proc` that fails with
//! `ENOSYS`, for the reason `dir_fd.rs` gives. So does giving a new
//! directory its mode where the umask kept it from having it at once.
//! Upstream needs no `/proc` for the first, and for the second only on
//! kernels before 6.6.
//!
//! Errors are `errno` values, as upstream returns them.

use crate::dir_fd::DirFd;
use crate::facts::{self, Getenv};
use crate::install_rules::{self, DirFindings, InstallMode, UnitFileState};
use crate::lexer::{lex, DiagnosticKind, Sections};
use crate::lookup::{chase, conf_files, list, null_or_empty, to_path, ChaseFlags, LookupError, LookupPaths};
use crate::name;
use crate::path;
use crate::resolve::{self, PathError, PathInput, Scope};
use crate::rm_rf::remove_tree;
use crate::specifier::{self, PrintfError, Table};
use crate::words::{extract_first_word, ExtractFlags};
use std::ffi::OsString;
use std::fs;
use std::hash::{BuildHasher, Hasher, RandomState};
use std::io;
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::os::unix::fs::{DirBuilderExt, FileTypeExt, MetadataExt, PermissionsExt};
use std::path::{Component, Path, PathBuf};

const ENOENT: i32 = 2;
const ENXIO: i32 = 6;
const EIO: i32 = 5;
const EACCES: i32 = 13;
const EXDEV: i32 = 18;
const ENOTDIR: i32 = 20;
const EISDIR: i32 = 21;
const EINVAL: i32 = 22;
const ENAMETOOLONG: i32 = 36;
const ELOOP: i32 = 40;
const EBADSLT: i32 = 57;
const ENOLINK: i32 = 67;
const EBADMSG: i32 = 74;
const EBADFD: i32 = 77;
const EUCLEAN: i32 = 117;

/// `UNIT_FILE_FOLLOW_SYMLINK_MAX`
const FOLLOW_SYMLINK_MAX: usize = 64;

/// `UNIT_NAME_MAX`, the longest result of `install_name_printf()`.
const UNIT_NAME_MAX: usize = 255;

pub(crate) fn errno(e: &io::Error) -> i32 {
    e.raw_os_error().unwrap_or(match e.kind() {
        // What `lookup::chase()` reports without a system call.
        io::ErrorKind::InvalidInput => ELOOP,
        _ => EIO,
    })
}

/// The directories of a scope by what they are for: `LookupPaths` as
/// `install.c` reads it. For the system manager and `--global` all of them
/// start with the root directory; for a user manager they lie below `$HOME`
/// and `$XDG_RUNTIME_DIR` and there is no root directory. A directory that
/// the scope does not have is an empty `Vec`, or `None`, and never matches a
/// real path: `runtime_config`, `generator` and the runtime half of
/// `control` are absent for a user without `$XDG_RUNTIME_DIR`, and
/// `vendor_config` is absent for a user manager entirely (upstream leaves
/// `lp->vendor_config` NULL there).
#[derive(Debug, Clone)]
pub struct InstallPaths {
    pub scope: Scope,
    pub lookup: LookupPaths,
    persistent_config: Vec<u8>,
    /// Empty when the scope has no runtime configuration directory.
    runtime_config: Vec<u8>,
    /// `generator`, `generator_early`, `generator_late`
    generator: Vec<Vec<u8>>,
    transient: Option<Vec<u8>>,
    /// `persistent_control`, `runtime_control`
    control: Vec<Vec<u8>>,
    /// Empty when the scope has no vendor directory (a user manager).
    vendor_config: Vec<u8>,
}

impl InstallPaths {
    /// `lookup_paths_init()` for the system manager, for the units of all
    /// users (`--global`), or for one user's manager (`--user`). A user
    /// manager's directories come from [`resolve::user_dirs`], which resolves
    /// `$XDG_CONFIG_HOME`/`$HOME` (`get_home_dir()`) and `$XDG_RUNTIME_DIR`
    /// as upstream's `acquire_lookup_dirs()` does; a root directory is
    /// refused for it by [`LookupPaths::new`] (`EINVAL`), as upstream does.
    // port: src/libsystemd/sd-path/path-lookup.c acquire_lookup_dirs partial
    // port: src/libsystemd/sd-path/path-lookup.c acquire_generator_dirs partial
    // port: src/libsystemd/sd-path/path-lookup.c acquire_transient_dir partial
    pub fn new(input: &PathInput) -> Result<InstallPaths, i32> {
        let lookup = LookupPaths::new(input).map_err(|e| match e {
            LookupError::Path(PathError::NoCwd(e)) => e,
            // `get_home_dir()` failing leaves a user manager with no home.
            LookupError::Path(PathError::NoHome) if input.scope == Scope::User => ENXIO,
            _ => EINVAL,
        })?;
        let below = |p: &[u8]| match &input.root {
            Some(root) => [root.as_slice(), p].concat(),
            None => p.to_vec(),
        };
        let all = |ps: &[&[u8]]| ps.iter().map(|p| below(p)).collect::<Vec<_>>();
        match input.scope {
            Scope::System => Ok(InstallPaths {
                scope: input.scope,
                lookup,
                persistent_config: below(b"/etc/systemd/system"),
                runtime_config: below(b"/run/systemd/system"),
                generator: if input.generated {
                    all(&[b"/run/systemd/generator", b"/run/systemd/generator.early", b"/run/systemd/generator.late"])
                } else {
                    Vec::new()
                },
                transient: Some(below(b"/run/systemd/transient")),
                control: all(&[b"/etc/systemd/system.control", b"/run/systemd/system.control"]),
                vendor_config: below(b"/usr/lib/systemd/system"),
            }),
            Scope::Global => Ok(InstallPaths {
                scope: input.scope,
                lookup,
                persistent_config: below(b"/etc/systemd/user"),
                runtime_config: below(b"/run/systemd/user"),
                generator: Vec::new(),
                transient: None,
                control: Vec::new(),
                vendor_config: below(b"/usr/lib/systemd/user"),
            }),
            Scope::User => {
                // The user search path is relative to the home and runtime
                // directories, never to a root directory (refused above).
                let d = resolve::user_dirs(input).map_err(|e| match e {
                    PathError::NoCwd(e) => e,
                    PathError::NoHome => ENXIO,
                    PathError::Invalid => EINVAL,
                })?;
                Ok(InstallPaths {
                    scope: input.scope,
                    lookup,
                    persistent_config: d.persistent_config,
                    runtime_config: d.runtime_config.unwrap_or_default(),
                    generator: [d.generator, d.generator_early, d.generator_late].into_iter().flatten().collect(),
                    transient: d.transient,
                    control: [Some(d.persistent_control), d.runtime_control].into_iter().flatten().collect(),
                    // A user manager has no vendor directory.
                    vendor_config: Vec::new(),
                })
            }
        }
    }

    fn root(&self) -> Option<&[u8]> {
        self.lookup.root.as_deref()
    }

    /// The directory of `path`, for the tests that look at the parent.
    fn parent(path: &[u8]) -> Result<Vec<u8>, i32> {
        path::extract_directory(path)
    }

    // port: src/shared/install.c path_is_generator tested=install_differential
    fn is_generator(&self, path: &[u8]) -> Result<bool, i32> {
        let parent = InstallPaths::parent(path)?;
        Ok(self.generator.iter().any(|g| path::equal(&parent, g)))
    }

    // port: src/shared/install.c path_is_transient tested=install_differential
    fn is_transient(&self, path: &[u8]) -> Result<bool, i32> {
        let parent = InstallPaths::parent(path)?;
        Ok(self.transient.as_ref().is_some_and(|t| path::equal(&parent, t)))
    }

    // port: src/shared/install.c path_is_config tested=install_differential
    fn is_config(&self, path: &[u8], check_parent: bool) -> Result<bool, i32> {
        let parent;
        let path = if check_parent {
            parent = InstallPaths::parent(path)?;
            parent.as_slice()
        } else {
            path
        };
        Ok(path::equal(path, &self.persistent_config) || path::equal(path, &self.runtime_config))
    }

    // port: src/shared/install.c path_is_runtime tested=install_differential
    fn is_runtime(&self, path: &[u8], check_parent: bool) -> Result<bool, i32> {
        // Everything below /run counts, and the runtime directories by name.
        let below_run = install_rules::skip_root(self.root(), path)
            .and_then(|at| path.get(at..))
            .is_some_and(|rest| path::startswith(rest, b"/run").is_some());
        if below_run {
            return Ok(true);
        }
        let parent;
        let path = if check_parent {
            parent = InstallPaths::parent(path)?;
            parent.as_slice()
        } else {
            path
        };
        Ok(path::equal(path, &self.runtime_config)
            || self.generator.iter().any(|g| path::equal(path, g))
            || self.transient.as_ref().is_some_and(|t| path::equal(path, t))
            || self.control.get(1).is_some_and(|c| path::equal(path, c)))
    }

    /// The unit directories below `/usr`, which hold what the vendor
    /// supplies.
    // port: src/shared/install.c path_is_vendor tested=install_differential
    fn is_vendor(&self, path: &[u8]) -> bool {
        let Some(rest) = install_rules::skip_root(self.root(), path).and_then(|at| path.get(at..)) else {
            return false;
        };
        path::equal(path, &self.vendor_config)
            || path::startswith(rest, b"/usr").is_some()
            || path::equal(rest, b"/usr/lib/systemd/system")
            || path::equal(rest, b"/usr/lib/systemd/user")
    }
}

/// `InstallInfo`: what is known of one unit file.
#[derive(Debug, Clone, Default)]
struct InstallInfo {
    name: Vec<u8>,
    path: Option<Vec<u8>>,
    aliases: Vec<Vec<u8>>,
    wanted_by: Vec<Vec<u8>>,
    required_by: Vec<Vec<u8>>,
    upheld_by: Vec<Vec<u8>>,
    also: Vec<Vec<u8>>,
    default_instance: Option<Vec<u8>>,
    /// `None` until the unit file was looked at.
    mode: Option<InstallMode>,
    symlink_target: Option<Vec<u8>>,
    /// Named by another unit's `Also=` only.
    auxiliary: bool,
    /// Moved from `will_process` to `have_processed`.
    processed: bool,
}

impl InstallInfo {
    // port: src/shared/install.c install_info_has_rules tested=install_differential
    fn has_rules(&self) -> bool {
        !(self.aliases.is_empty() && self.wanted_by.is_empty() && self.required_by.is_empty() && self.upheld_by.is_empty())
    }

    // port: src/shared/install.c install_info_has_also tested=install_differential
    fn has_also(&self) -> bool {
        !self.also.is_empty()
    }
}

/// `SearchFlags`, as far as the state of a unit file needs them.
#[derive(Clone, Copy)]
struct Search {
    /// `SEARCH_LOAD`: read `[Install]`.
    load: bool,
    /// `SEARCH_FOLLOW_CONFIG_SYMLINKS`
    follow_config_symlinks: bool,
    /// `SEARCH_DROPIN`: the file is a drop-in.
    dropin: bool,
}

/// The diagnostics `systemctl` logs to stderr while reading unit files:
/// the warnings and errors of `config_parse()` and `unit_file_load()`. The
/// install path has no return value for them, so it appends them here, one
/// line per entry without the trailing newline, each formatted as
/// upstream's logger renders it. Every context writes to the one sink the
/// caller passes, the scratch contexts included, so a warning raised
/// anywhere surfaces. `systemctl` logs them globally to stderr.
pub type Warnings = Vec<Vec<u8>>;

/// `log_syntax()`: a diagnostic about one line of a file, logged as
/// `PATH:LINE: MESSAGE`. The path is simplified, as upstream's search
/// directories are (`path_simplify()` in `lookup_paths_init()`).
fn warn_syntax(warnings: &mut Warnings, path: &[u8], line: u32, message: &str) {
    let mut out = path::simplify(path);
    out.extend_from_slice(format!(":{line}: {message}").as_bytes());
    warnings.push(out);
}

/// A plain `log_error()`/`log_warning()` whose message begins with the
/// path, logged as `PATH: MESSAGE`.
fn warn_plain(warnings: &mut Warnings, path: &[u8], message: &str) {
    let mut out = path::simplify(path);
    out.extend_from_slice(b": ");
    out.extend_from_slice(message.as_bytes());
    warnings.push(out);
}

/// `unit_type_to_string()` for a parsed name's type, as the warnings name
/// it.
// port: src/basic/unit-def.c unit_type_to_string tested=install_differential
fn type_to_string(t: resolve::Ty) -> &'static str {
    match t {
        resolve::Ty::Service => "service",
        resolve::Ty::Mount => "mount",
        resolve::Ty::Swap => "swap",
        resolve::Ty::Socket => "socket",
        resolve::Ty::Target => "target",
        resolve::Ty::Device => "device",
        resolve::Ty::Automount => "automount",
        resolve::Ty::Timer => "timer",
        resolve::Ty::Path => "path",
        resolve::Ty::Slice => "slice",
        resolve::Ty::Scope => "scope",
    }
}

/// The `LOG_NOTICE` that `unit_validate_alias_symlink_or_warn()` logs when
/// the symlink `src` is not a valid alias of the unit file named `dst`
/// (both bare file names) — the classification that
/// [`resolve::validate_alias_errno`] drops, since it returns only the
/// errno and two of the messages share one. This mirrors that proven
/// function branch for branch; it is the plain-Rust side of the same
/// classification, kept out of the `verus!` block so the proof and
/// `resolve_differential` stay untouched. `None` for a self-alias, which
/// upstream logs only at debug, and for a name that is a valid alias.
// port: src/shared/unit-file.c unit_validate_alias_symlink_or_warn tested=install_differential
fn alias_reject_message(src: &[u8], dst: &[u8]) -> Option<Vec<u8>> {
    let s = match resolve::parse(src) {
        None => {
            return Some(format!("{}: not a valid unit name \"{}\": {}", show(src), show(src), strerror(EINVAL)).into_bytes());
        }
        Some(s) => s,
    };
    if !resolve::may_alias(s.ty) {
        return Some(format!("{}: symlinks are not allowed for units of this type, rejecting.", show(src)).into_bytes());
    }
    if s.at.is_some() && !resolve::may_template(s.ty) {
        return Some(
            format!("{}: templates not allowed for {} units, rejecting.", show(src), type_to_string(s.ty)).into_bytes(),
        );
    }
    if src == dst {
        // `unit self-alias`: upstream logs this at debug, not at the notice
        // level, so nothing surfaces here.
        return None;
    }
    let d = match resolve::parse(dst) {
        None => {
            return Some(
                format!("{} points to \"{}\" which is not a valid unit name: {}", show(src), show(dst), strerror(EXDEV)).into_bytes(),
            );
        }
        Some(d) => d,
    };
    let same_kind =
        (s.at.is_none() && d.at.is_none()) || (s.is_template() && d.is_template()) || (s.is_instance() && d.is_instance());
    if !(same_kind || (s.is_instance() && d.is_template())) {
        return Some(
            format!("{}: symlink target name type \"{}\" does not match source, rejecting.", show(src), show(dst)).into_bytes(),
        );
    }
    if d.is_instance() {
        let matched = match (s.at, d.at) {
            (Some(a), Some(b)) => src.get(a + 1..s.dot) == dst.get(b + 1..d.dot),
            _ => false,
        };
        if !matched {
            return Some(
                format!("{}: unit symlink target \"{}\" instance name doesn't match, rejecting.", show(src), show(dst)).into_bytes(),
            );
        }
    }
    if s.ty != d.ty {
        return Some(format!("{}: symlink target \"{}\" has incompatible suffix, rejecting.", show(src), show(dst)).into_bytes());
    }
    None
}

/// `log_warning()` of `unit_file_resolve_symlink()` when `chase()` cannot
/// resolve the symlink `filename` in `dir`, which points at `target`.
// port: src/shared/unit-file.c unit_file_resolve_symlink tested=install_differential
fn resolve_symlink_failed(dir: &[u8], filename: &[u8], target: &[u8], e: i32) -> Vec<u8> {
    format!("Failed to resolve symlink {}/{} pointing to {}: {}", show(dir), show(filename), show(target), strerror(e)).into_bytes()
}

/// `log_warning()` of `unit_file_resolve_symlink()` for an alias whose
/// target `simplified` sits in a subdirectory of the search path.
// port: src/shared/unit-file.c unit_file_resolve_symlink tested=install_differential
fn suspicious_symlink(dir: &[u8], filename: &[u8], simplified: &[u8]) -> Vec<u8> {
    format!("Suspicious symlink {}/{} \u{2192} {}, treating as alias.", show(dir), show(filename), show(simplified)).into_bytes()
}

/// `InstallContext`: the unit files looked at so far, in the order they
/// were first named.
struct Context<'a> {
    paths: &'a InstallPaths,
    getenv: Getenv<'a>,
    infos: Vec<InstallInfo>,
}

/// The sections `unit_file_load()` lets `config_parse()` accept: only
/// `[Install]` is read, the others of unit files are passed over quietly.
const SECTIONS: &[&str] = &[
    "Install",
    "-Unit",
    "-Automount",
    "-Device",
    "-Mount",
    "-Path",
    "-Scope",
    "-Service",
    "-Slice",
    "-Socket",
    "-Swap",
    "-Target",
    "-Timer",
];

fn null_or_empty_meta(meta: &fs::Metadata) -> bool {
    let t = meta.file_type();
    t.is_char_device() || (t.is_file() && meta.len() == 0)
}

fn rest_is_dev_null(path: &[u8], root: Option<&[u8]>) -> bool {
    path::startswith(path, root.unwrap_or(b"/")).is_some_and(|rest| path::equal(rest, b"dev/null"))
}

/// `null_or_empty_path_with_root()`: whether `path`, which starts with the
/// root, is a mask. Below a root directory a symlink to `/dev/null`
/// usually leads nowhere, and is a mask all the same.
// port: src/basic/stat-util.c null_or_empty_path_with_root tested=install_differential
fn null_or_empty_path_with_root(path: &[u8], root: Option<&[u8]>) -> Result<bool, i32> {
    if rest_is_dev_null(path, root) {
        return Ok(true);
    }
    let Some(root) = root else {
        return fs::metadata(to_path(path)).map(|m| null_or_empty_meta(&m)).map_err(|e| errno(&e));
    };
    let resolved =
        chase(path, Some(root), ChaseFlags { nofollow: false, nonexistent: true }).map_err(|e| errno(&e))?;
    if rest_is_dev_null(&resolved, Some(root)) {
        return Ok(true);
    }
    match fs::symlink_metadata(to_path(&resolved)) {
        Ok(m) => Ok(null_or_empty_meta(&m)),
        Err(e) => Err(errno(&e)),
    }
}

/// What an entry of a dependency directory is, with a root directory.
/// `Err` when it cannot be looked at.
// port: src/shared/dropin.c unit_file_classify_dependency_entry tested=install_differential
fn dependency_entry_is_symlink(path: &[u8], root: Option<&[u8]>) -> bool {
    let Ok((start, len)) = path::extract_filename(path) else {
        return false;
    };
    if matches!(null_or_empty_path_with_root(path, root), Ok(true)) {
        return false;
    }
    let Ok(meta) = fs::symlink_metadata(to_path(path)) else {
        return false;
    };
    meta.file_type().is_symlink() && resolve::parse(path.get(start..start + len).unwrap_or_default()).is_some()
}

fn join(dir: &[u8], name: &[u8]) -> Vec<u8> {
    let mut out = dir.to_vec();
    if out.last() != Some(&b'/') {
        out.push(b'/');
    }
    out.extend_from_slice(name);
    out
}

fn same_inode(a: &[u8], b: &[u8]) -> bool {
    match (fs::symlink_metadata(to_path(a)), fs::symlink_metadata(to_path(b))) {
        (Ok(a), Ok(b)) => a.dev() == b.dev() && a.ino() == b.ino(),
        _ => false,
    }
}

impl InstallPaths {
    /// `unit_file_find_dropin_entry()`: the path `unit_file_find_dropin_paths()`
    /// gives for the file `entry` in the `suffix` directories of `unit`.
    // port: src/shared/dropin.c unit_file_find_dropin_entry tested=install_differential
    fn find_dropin_entry(&self, search_path: &Vec<Vec<u8>>, suffix: &[u8], unit: &[u8], entry: &[u8]) -> Option<Vec<u8>> {
        let root = self.root();
        let follow = ChaseFlags { nofollow: false, nonexistent: false };
        for dir in resolve::dropin_dirs(search_path, &vec![unit.to_vec()], suffix) {
            let p = join(&dir, entry);
            if chase(&p, root, ChaseFlags { nofollow: true, nonexistent: false }).is_err() {
                continue;
            }
            // conf_file_new(): the directory as it resolves, and a file
            // that leads somewhere or nowhere, but not in a circle.
            let Ok(resolved_dir) = chase(&dir, root, follow) else {
                continue;
            };
            if !fs::metadata(to_path(&resolved_dir)).is_ok_and(|m| m.is_dir()) {
                continue;
            }
            let result = join(&resolved_dir, entry);
            if chase(&result, root, ChaseFlags { nofollow: false, nonexistent: true }).is_err() {
                continue;
            }
            return Some(result);
        }
        None
    }

    /// Whether PID 1 takes a dependency from the entry `name` of the
    /// dependency directory `dir_path`: it is a symlink named after a
    /// unit, and no entry of the same name in a directory that comes first
    /// hides it.
    // port: src/shared/install.c dependency_entry_is_used tested=install_differential
    // port: src/shared/install.c dependency_entry_is_symlink tested=install_differential
    fn dependency_entry_is_used(&self, search_path: &Vec<Vec<u8>>, dir_path: &[u8], name: &[u8]) -> Result<bool, i32> {
        let path = join(dir_path, name);
        if !dependency_entry_is_symlink(&path, self.root()) {
            return Ok(false);
        }
        let (start, len) = path::extract_filename(dir_path)?;
        let dir = dir_path.get(start..start + len).unwrap_or_default();
        let Some(at) = install_rules::dependency_dir_suffix(dir) else {
            return Ok(false);
        };
        let (unit, suffix) = dir.split_at(at);
        // A directory such as target.wants/ holds no unit name to look up.
        if resolve::parse(unit).is_some() {
            let Some(winner) = self.find_dropin_entry(search_path, suffix, unit, name) else {
                return Ok(false);
            };
            if !(path::equal(&winner, &path) || same_inode(&winner, &path)) {
                return Ok(dependency_entry_is_symlink(&winner, self.root()));
            }
        }
        Ok(true)
    }
}

/// The symlinks of one search directory that have to do with a unit:
/// `CachedSearchPath` for one name.
#[derive(Default)]
struct Symlinks {
    /// Entries of dependency directories named after the unit or an
    /// instance of it: the entry and the directory.
    dependencies: Vec<(Vec<u8>, Vec<u8>)>,
    /// Symlinks in the directory itself that are named like the unit or
    /// lead to a file named like it: the symlink and the file name of its
    /// target.
    direct: Vec<(Vec<u8>, Option<Vec<u8>>)>,
    /// A symlink could not be read.
    direct_error: Option<i32>,
}

/// `cached_search_path_scan()` for one unit name.
// port: src/shared/install.c cached_search_path_scan partial
// port: src/shared/install.c cached_symlink_map_add partial
fn scan(config_path: &[u8], filter: &[u8]) -> Result<Symlinks, i32> {
    let mut found = Symlinks::default();
    match fs::read_dir(to_path(config_path)) {
        Ok(_) => {}
        Err(e) if matches!(errno(&e), EACCES | ENOENT | ENOTDIR) => return Ok(found),
        Err(e) => return Err(errno(&e)),
    }
    for (entry, file_type) in list(config_path) {
        if path::hidden_or_backup_file(&entry) {
            continue;
        }
        if file_type.is_symlink() {
            let dest = match fs::read_link(to_path(&join(config_path, &entry))) {
                Ok(d) => d.into_os_string().into_vec(),
                Err(e) => {
                    if errno(&e) != ENOENT && found.direct_error.is_none() {
                        found.direct_error = Some(errno(&e));
                    }
                    continue;
                }
            };
            let target_name =
                path::extract_filename(&dest).ok().and_then(|(s, l)| dest.get(s..s + l)).map(<[u8]>::to_vec);
            if entry == filter || target_name.as_deref() == Some(filter) {
                found.direct.push((entry, target_name));
            }
        } else if file_type.is_dir() && install_rules::dependency_dir_suffix(&entry).is_some() {
            let dir = join(config_path, &entry);
            for (sub, sub_type) in list(&dir) {
                if path::hidden_or_backup_file(&sub) || !sub_type.is_symlink() {
                    continue;
                }
                let template = name::template_bytes(&sub).ok();
                if sub == filter || template.as_deref() == Some(filter) {
                    found.dependencies.push((sub, dir.clone()));
                }
            }
        }
    }
    Ok(found)
}

impl<'a> Context<'a> {
    fn root(&self) -> Option<&[u8]> {
        self.paths.root()
    }

    /// `install_name_printf()` for the unit `name`.
    fn name_printf(&self, name: &[u8], default_instance: Option<&[u8]>, text: &[u8]) -> Result<Vec<u8>, i32> {
        let f = facts::install(name, default_instance, self.root(), self.getenv);
        specifier::printf(text, UNIT_NAME_MAX, Table::InstallName, self.paths.scope, &f).map_err(|e| match e {
            PrintfError::Unknown { .. } => EBADSLT,
            PrintfError::TooLong => ENAMETOOLONG,
            PrintfError::Lookup { errno, .. } => errno,
        })
    }

    // port: src/shared/install.c install_info_find tested=install_differential
    fn find(&self, name: &[u8]) -> Option<usize> {
        self.infos.iter().position(|i| i.name == name)
    }

    /// `install_info_add()`: the entry for a name or for the file name of
    /// a path, made if it is not there.
    // port: src/shared/install.c install_info_add tested=install_differential
    fn add(&mut self, name: Option<&[u8]>, path: Option<&[u8]>, auxiliary: bool) -> Result<usize, i32> {
        let name = match (name, path) {
            (Some(n), _) => n.to_vec(),
            (None, Some(p)) => {
                let (start, len) = path::extract_filename(p)?;
                p.get(start..start + len).unwrap_or_default().to_vec()
            }
            (None, None) => return Err(EINVAL),
        };
        if resolve::parse(&name).is_none() {
            return Err(EINVAL);
        }
        if let Some(i) = self.find(&name) {
            if let Some(info) = self.infos.get_mut(i) {
                info.auxiliary = info.auxiliary && auxiliary;
            }
            return Ok(i);
        }
        self.infos.push(InstallInfo { name, path: path.map(<[u8]>::to_vec), auxiliary, ..InstallInfo::default() });
        Ok(self.infos.len() - 1)
    }

    /// `config_parse_strv()` for one assignment.
    fn strv(list: &mut Vec<Vec<u8>>, value: &[u8]) {
        if value.is_empty() {
            list.clear();
            return;
        }
        let mut words = Vec::new();
        let mut p = Some(value);
        loop {
            match extract_first_word(&mut p, None, ExtractFlags::UNQUOTE | ExtractFlags::RETAIN_ESCAPE) {
                Ok(Some(w)) => words.push(w),
                Ok(None) => break,
                // Logged, and the assignment is left out.
                Err(_) => return,
            }
        }
        list.extend(words);
    }

    /// `unit_file_load()`: look at the unit file or drop-in `path` of the
    /// entry `i`, and with `load` read its `[Install]` section.
    // port: src/shared/install.c unit_file_load tested=install_differential
    // port: src/shared/install.c config_parse_alias tested=install_differential
    // port: src/shared/install.c config_parse_also tested=install_differential
    // port: src/shared/install.c config_parse_default_instance tested=install_differential
    // port: src/shared/conf-parser.c next_assignment partial
    fn load(&mut self, i: usize, path: &[u8], flags: Search, warnings: &mut Warnings) -> Result<(), i32> {
        let name = self.infos.get(i).map(|info| info.name.clone()).ok_or(EINVAL)?;
        let parts = resolve::parse(&name).ok_or(EINVAL)?;
        let meta = if !flags.dropin {
            if parts.at.is_some() && !resolve::may_template(parts.ty) {
                warn_plain(warnings, path, &format!("unit type {} cannot be templated, ignoring.", type_to_string(parts.ty)));
                return Err(EINVAL);
            }
            let meta = fs::symlink_metadata(to_path(path)).map_err(|e| errno(&e))?;
            if !flags.load {
                let mode = if null_or_empty_meta(&meta) {
                    InstallMode::Masked
                } else if meta.is_file() {
                    InstallMode::Regular
                } else if meta.file_type().is_symlink() {
                    return Err(ELOOP);
                } else if meta.is_dir() {
                    return Err(EISDIR);
                } else {
                    return Err(25);
                };
                if let Some(info) = self.infos.get_mut(i) {
                    info.mode = Some(mode);
                }
                return Ok(());
            }
            // open() with O_NOFOLLOW
            if meta.file_type().is_symlink() {
                return Err(ELOOP);
            }
            meta
        } else {
            if !flags.load {
                return Ok(());
            }
            let resolved =
                chase(path, self.root(), ChaseFlags { nofollow: false, nonexistent: false }).map_err(|e| errno(&e))?;
            fs::metadata(to_path(&resolved)).map_err(|e| errno(&e))?
        };
        if null_or_empty_meta(&meta) {
            if !flags.dropin {
                if let Some(info) = self.infos.get_mut(i) {
                    info.mode = Some(InstallMode::Masked);
                }
            }
            return Ok(());
        }
        // stat_verify_regular()
        if meta.is_dir() {
            return Err(EISDIR);
        }
        if !meta.is_file() {
            return Err(EBADFD);
        }
        let data = if flags.dropin {
            let resolved =
                chase(path, self.root(), ChaseFlags { nofollow: false, nonexistent: false }).map_err(|e| errno(&e))?;
            fs::read(to_path(&resolved))
        } else {
            fs::read(to_path(path))
        }
        .map_err(|e| errno(&e))?;

        let lexed = lex(&data, Sections::Known(SECTIONS));
        // The section and line diagnostics `config_parse()` logs as it
        // reads, each at its own line, in file order.
        for d in &lexed.diagnostics {
            warn_syntax(warnings, path, d.line, &d.to_string());
        }
        // An assignment is applied before a later line is looked at, so
        // what stops the parser counts only if it comes first.
        let fatal_line = lexed.fatal.as_ref().map(|d| d.line);
        for e in &lexed.entries {
            if fatal_line.is_some_and(|l| e.line > l) || e.section != "Install" {
                continue;
            }
            let value = e.value.as_bytes();
            match e.key.as_str() {
                "Alias" => {
                    // config_parse_alias(): one warning per Alias= line for a
                    // type that may not be aliased, nothing stored.
                    if resolve::may_alias(parts.ty) {
                        if let Some(info) = self.infos.get_mut(i) {
                            Context::strv(&mut info.aliases, value);
                        }
                    } else {
                        warn_syntax(
                            warnings,
                            path,
                            e.line,
                            &format!("Alias= is not allowed for {} units, ignoring.", type_to_string(parts.ty)),
                        );
                    }
                }
                "WantedBy" | "RequiredBy" | "UpheldBy" => {
                    if let Some(info) = self.infos.get_mut(i) {
                        let list = match e.key.as_str() {
                            "WantedBy" => &mut info.wanted_by,
                            "RequiredBy" => &mut info.required_by,
                            _ => &mut info.upheld_by,
                        };
                        Context::strv(list, value);
                    }
                }
                "DefaultInstance" => {
                    // config_parse_default_instance(): quietly nothing for an
                    // instance, which may be using a template's unit file.
                    if parts.is_instance() {
                        continue;
                    }
                    // A warning for a plain unit, which is neither template
                    // nor instance.
                    if parts.at.is_none() {
                        warn_syntax(warnings, path, e.line, "DefaultInstance= only makes sense for template units, ignoring.");
                        continue;
                    }
                    let current = self.infos.get(i).and_then(|info| info.default_instance.clone());
                    let printed = match self.name_printf(&name, current.as_deref(), value) {
                        Ok(p) => p,
                        Err(err) => {
                            warn_syntax(
                                warnings,
                                path,
                                e.line,
                                &format!("Failed to resolve instance name in DefaultInstance=\"{}\": {}", e.value, strerror(err)),
                            );
                            return Err(err);
                        }
                    };
                    let printed = Some(printed).filter(|p| !p.is_empty());
                    if let Some(p) = printed.as_ref().filter(|p| !name::instance_is_valid_bytes(p)) {
                        warn_syntax(warnings, path, e.line, &format!("Invalid DefaultInstance= value \"{}\".", show(p)));
                        return Err(EINVAL);
                    }
                    if let Some(info) = self.infos.get_mut(i) {
                        info.default_instance = printed;
                    }
                }
                "Also" => {
                    let mut p = Some(value);
                    loop {
                        let word = match extract_first_word(&mut p, None, ExtractFlags::from_bits_truncate(0)) {
                            Ok(Some(w)) => w,
                            Ok(None) => break,
                            Err(_) => return Err(EINVAL),
                        };
                        let current = self.infos.get(i).and_then(|info| info.default_instance.clone());
                        let printed = match self.name_printf(&name, current.as_deref(), &word) {
                            Ok(pr) => pr,
                            Err(err) => {
                                warn_syntax(
                                    warnings,
                                    path,
                                    e.line,
                                    &format!("Failed to resolve unit name in Also=\"{}\": {}", show(&word), strerror(err)),
                                );
                                return Err(err);
                            }
                        };
                        self.add(Some(&printed), None, true)?;
                        if let Some(info) = self.infos.get_mut(i) {
                            info.also.push(printed);
                        }
                    }
                }
                // next_assignment(): "Unknown key '...' in section
                // [Install], ignoring." for a key that is no known setting
                // and no extension field.
                _ => {
                    if !e.key.starts_with("X-") {
                        warn_syntax(warnings, path, e.line, &format!("Unknown key '{}' in section [Install], ignoring.", e.key));
                    }
                }
            }
        }
        if let Some(d) = &lexed.fatal {
            // The fatal diagnostic that stops `config_parse()` is logged
            // too, save for `read_line()`'s length errors, which upstream
            // does not log without `CONFIG_PARSE_WARN`.
            if !matches!(d.kind, DiagnosticKind::LineTooLong | DiagnosticKind::ContinuationTooLong) {
                warn_syntax(warnings, path, d.line, &d.to_string());
            }
            return Err(EBADMSG);
        }
        if !flags.dropin {
            if let Some(info) = self.infos.get_mut(i) {
                info.mode = Some(InstallMode::Regular);
            }
        }
        Ok(())
    }

    /// `unit_file_load_or_readlink()`: as `load()`, and a symlink is read:
    /// it is a mask, an alias of a unit in the search path, or a unit file
    /// linked in from elsewhere.
    // port: src/shared/install.c unit_file_load_or_readlink tested=install_differential
    fn load_or_readlink(&mut self, i: usize, path: &[u8], flags: Search, warnings: &mut Warnings) -> Result<(), i32> {
        match self.load(i, path, flags, warnings) {
            Err(ELOOP) if !flags.dropin => {}
            other => return other,
        }
        // unit_file_resolve_symlink() with the destination resolved.
        let root = self.root();
        let link = fs::read_link(to_path(path)).map_err(|e| errno(&e))?.into_os_string().into_vec();
        let dir = path::extract_directory(path)?;
        let (start, len) = path::extract_filename(path)?;
        let filename = path.get(start..start + len).unwrap_or_default();
        let absolute = link.first() == Some(&b'/');
        let target = match (absolute, root) {
            (true, None) => link,
            (true, Some(r)) => join(r, &link),
            (false, _) => join(&dir, &link),
        };
        let simplified = match chase(&target, root, ChaseFlags { nofollow: true, nonexistent: true }) {
            Ok(simplified) => simplified,
            Err(e) => {
                let e = errno(&e);
                warnings.push(resolve_symlink_failed(&dir, filename, &target, e));
                return Err(e);
            }
        };
        // `path_startswith_strv()`: the rest of the target below the first
        // search directory it is in, or `None` when it is a linked unit.
        let tail = self.paths.lookup.search_path.iter().find_map(|d| path::startswith(&simplified, d));
        let inside = tail.is_some();
        if let Some(rest) = tail {
            let (s, l) = path::extract_filename(&simplified)?;
            let target_name = simplified.get(s..s + l).unwrap_or_default();
            if let Err(e) = resolve::validate_alias_errno(filename, target_name) {
                if let Some(message) = alias_reject_message(filename, target_name) {
                    warnings.push(message);
                }
                return Err(e);
            }
            // `is_path(tail)`: an alias whose target is not directly in the
            // search directory but in a subdirectory of it.
            if rest.contains(&b'/') {
                warnings.push(suspicious_symlink(&dir, filename, &simplified));
            }
        }
        let masked = match null_or_empty_path_with_root(&simplified, root) {
            Ok(m) => m,
            Err(ENOENT) => false,
            Err(e) => return Err(e),
        };
        if let Some(info) = self.infos.get_mut(i) {
            info.mode = Some(install_rules::symlink_mode(masked, inside));
            info.symlink_target = Some(simplified);
        }
        Ok(())
    }

    /// `unit_file_search()`: find the unit file of entry `i` in the search
    /// path, the template's for an instance without one of its own, and
    /// read its drop-ins.
    // port: src/shared/install.c unit_file_search tested=install_differential
    fn search(&mut self, i: usize, flags: Search, warnings: &mut Warnings) -> Result<(), i32> {
        let Some(info) = self.infos.get(i) else {
            return Err(EINVAL);
        };
        if info.mode.is_some() {
            return Ok(());
        }
        if let Some(path) = info.path.clone() {
            return self.load_or_readlink(i, &path, flags, warnings);
        }
        let name = info.name.clone();
        let template =
            if resolve::parse(&name).is_some_and(|p| p.is_instance()) { name::template_bytes(&name).ok() } else { None };

        let mut found = false;
        for candidate in std::iter::once(&name).chain(template.as_ref()) {
            for dir in &self.paths.lookup.search_path.clone() {
                let path = join(dir, candidate);
                match self.load_or_readlink(i, &path, flags, warnings) {
                    Ok(()) => {
                        if let Some(info) = self.infos.get_mut(i) {
                            info.path = Some(path);
                        }
                        found = true;
                        break;
                    }
                    Err(ENOENT | ENOTDIR | EACCES) => {}
                    Err(e) => return Err(e),
                }
            }
            if found {
                break;
            }
        }
        if !found {
            return Err(ENOENT);
        }
        if self.infos.get(i).is_some_and(|info| info.mode == Some(InstallMode::Masked)) {
            return Ok(());
        }

        let mut dirs = Vec::new();
        for unit in std::iter::once(&name).chain(template.as_ref()) {
            for dir in &self.paths.lookup.search_path {
                dirs.push(join(dir, &[unit.as_slice(), b".d"].concat()));
            }
        }
        // Their paths are resolved, the root directory's among them. When
        // that is named by a symlink or with "..", they do not start with
        // its name, and reading the first one fails with `ECHRNG`.
        for file in conf_files(&dirs, resolve::dropin_file_ok) {
            self.load_or_readlink(i, &file, Search { dropin: true, ..flags }, warnings)?;
        }
        Ok(())
    }

    /// `install_info_follow()`: go on with the target of the symlink that
    /// entry `i` is, under the same name.
    // port: src/shared/install.c install_info_follow tested=install_differential
    fn follow(&mut self, i: usize, flags: Search, ignore_different_name: bool, warnings: &mut Warnings) -> Result<(), i32> {
        let Some(info) = self.infos.get_mut(i) else {
            return Err(EINVAL);
        };
        if !matches!(info.mode, Some(InstallMode::Alias | InstallMode::Linked)) {
            return Err(EINVAL);
        }
        let Some(target) = info.symlink_target.clone() else {
            return Err(EINVAL);
        };
        if !ignore_different_name && !path::equal_filename(&target, &info.name) {
            return Err(EXDEV);
        }
        info.path = Some(target.clone());
        info.symlink_target = None;
        info.mode = None;
        self.load_or_readlink(i, &target, flags, warnings)
    }

    /// `install_info_traverse()`: find the unit file of entry `start` and
    /// follow symlinks from it, to another name if they lead to one. The
    /// entry that is a unit file or a mask.
    // port: src/shared/install.c install_info_traverse tested=install_differential
    fn traverse(&mut self, start: usize, flags: Search, warnings: &mut Warnings) -> Result<usize, i32> {
        self.search(start, flags, warnings)?;
        let mut i = start;
        let mut hops = 0;
        loop {
            let Some(info) = self.infos.get(i) else {
                return Err(EINVAL);
            };
            let linked = match info.mode {
                Some(InstallMode::Alias) => false,
                Some(InstallMode::Linked) => true,
                _ => return Ok(i),
            };
            hops += 1;
            if hops > FOLLOW_SYMLINK_MAX {
                return Err(ELOOP);
            }
            if !flags.follow_config_symlinks {
                if let Some(path) = &info.path {
                    if self.paths.is_config(path, true)? {
                        return Err(ELOOP);
                    }
                }
            }
            let name = info.name.clone();
            // A linked unit file keeps its name whatever the target is called.
            match self.follow(i, flags, linked, warnings) {
                Err(EXDEV) => {}
                other => {
                    other?;
                    continue;
                }
            }
            // Not followed, since the target has another name: go on with
            // an entry for that. A target that was followed and turned out
            // to be a symlink that may not lead where it does left nothing
            // to go on with.
            let Some(target) = self.infos.get(i).and_then(|info| info.symlink_target.clone()) else {
                return Err(EXDEV);
            };
            let (s, l) = path::extract_filename(&target)?;
            let target_name = target.get(s..s + l).unwrap_or_default();
            let instance = install_rules::instance_of(&name);
            let next = match (instance, resolve::parse(target_name)) {
                (Some(instance), Some(t)) if t.is_template() => {
                    let instantiated =
                        name::replace_instance_bytes(target_name, instance, false).map_err(|_| EINVAL)?;
                    if instantiated == name {
                        // With the instance filled in the name is the
                        // same: the link is taken as it is.
                        self.follow(i, flags, true, warnings)?;
                        continue;
                    }
                    instantiated
                }
                _ => target_name.to_vec(),
            };
            i = self.add(Some(&next), None, false)?;
            match self.search(i, flags, warnings) {
                Err(ENOENT) => return Err(ENOLINK),
                other => other?,
            }
        }
    }

    /// `install_info_discover()` for a unit name.
    // port: src/shared/install.c install_info_discover partial
    // port: src/shared/install.c install_info_add_auto partial
    fn discover(&mut self, name: &[u8], flags: Search, warnings: &mut Warnings) -> Result<usize, i32> {
        let i = self.add(Some(name), None, false)?;
        self.traverse(i, flags, warnings)
    }

    /// Whether one of these unit names, with specifiers expanded for the
    /// unit `entry`, is what the dependency directory `dir` is named after.
    // port: src/shared/install.c dependency_dir_is_named tested=install_differential
    fn dependency_dir_is_named(&self, entry: &[u8], targets: &[Vec<u8>], suffix: &[u8], dir: &[u8]) -> bool {
        targets.iter().any(|target| {
            self.name_printf(entry, None, target)
                .is_ok_and(|dst| dir.strip_prefix(dst.as_slice()).is_some_and(|rest| rest == suffix))
        })
    }

    /// `unit_file_verify_alias()` for the unit `unit`: whether `dst` may be
    /// one of its aliases or one of its `.wants`/`.requires` symlinks.
    /// A refusal other than of an alias to the unit itself (`ELOOP`) is
    /// added to `changes`. The result is the alias with the instance of
    /// the unit filled in, where that was done.
    // port: src/shared/install.c unit_file_verify_alias tested=install_differential
    fn verify_alias(unit: &[u8], dst: &[u8], changes: &mut Vec<Change>) -> Result<Option<Vec<u8>>, i32> {
        if let Some(slash) = dst.iter().rposition(|&c| c == b'/') {
            let path_alias = dst.get(slash + 1..).unwrap_or_default();
            let dir = path::extract_directory(dst)?;
            let Some(unit_len) =
                [b".wants".as_slice(), b".requires"].iter().find_map(|s| dir.strip_suffix(*s).map(<[u8]>::len))
            else {
                return Err(failure(changes, EXDEV, dst, None));
            };
            let Some(parts) = resolve::parse(dir.get(..unit_len).unwrap_or_default()) else {
                return Err(failure(changes, EXDEV, dst, None));
            };
            if resolve::symlink_name_compatible(path_alias, unit, parts.is_template()) {
                Ok(None)
            } else {
                Err(failure(changes, EXDEV, dst, Some(unit)))
            }
        } else {
            let mut updated = None;
            if resolve::parse(dst).is_some_and(|p| p.is_template()) {
                if resolve::parse(unit).is_none() {
                    return Err(failure(changes, EUCLEAN, unit, None));
                }
                if let Some(instance) = install_rules::instance_of(unit) {
                    updated = Some(name::replace_instance_bytes(dst, instance, false).map_err(|_| EINVAL)?);
                }
            }
            let shown = updated.as_deref().unwrap_or(dst);
            match resolve::validate_alias_errno(shown, unit) {
                Ok(()) => Ok(updated),
                Err(ELOOP) => Err(ELOOP),
                Err(e) => Err(failure(changes, if e == EINVAL { EXDEV } else { e }, shown, Some(unit))),
            }
        }
    }

    /// Whether the entry `entry` of the vendor's dependency directory
    /// `dir` is one that enabling the unit would make, and not a
    /// dependency the vendor installed besides.
    // port: src/shared/install.c dependency_is_enablement tested=install_differential
    fn dependency_is_enablement(&self, info: &InstallInfo, dir: &[u8], entry: &[u8]) -> bool {
        // For a template the symlink is named after an instance, so the
        // specifiers are expanded from the name of the entry.
        if self.dependency_dir_is_named(entry, &info.wanted_by, b".wants", dir)
            || self.dependency_dir_is_named(entry, &info.required_by, b".requires", dir)
            || self.dependency_dir_is_named(entry, &info.upheld_by, b".upholds", dir)
        {
            return true;
        }
        let path = join(dir, entry);
        info.aliases.iter().any(|alias| {
            self.name_printf(entry, None, alias)
                .is_ok_and(|dst| path::equal(&dst, &path) && Context::verify_alias(entry, &dst, &mut Vec::new()).is_ok())
        })
    }

    /// `find_symlinks()`: what the search directory `config_path` holds
    /// for the unit `info`.
    // port: src/shared/install.c find_symlinks tested=install_differential
    // port: src/shared/install.c dependency_symlink_matches tested=install_differential
    fn find_symlinks(
        &self,
        info: &InstallInfo,
        match_name: bool,
        ignore_same_name: bool,
        config_path: &[u8],
    ) -> Result<DirFindings, i32> {
        let symlinks = scan(config_path, &info.name)?;
        let vendor = self.paths.is_vendor(config_path);
        let known =
            |name: &[u8]| install_rules::known_name(&info.name, &info.aliases, info.default_instance.as_deref(), name);
        let mut found_static = false;
        for (name, dir_path) in &symlinks.dependencies {
            // An entry that cannot be looked up is passed over.
            if !self.paths.dependency_entry_is_used(&self.paths.lookup.search_path, dir_path, name).unwrap_or(false) {
                continue;
            }
            if vendor {
                let (s, l) = path::extract_filename(dir_path)?;
                if !self.dependency_is_enablement(info, dir_path.get(s..s + l).unwrap_or_default(), name) {
                    found_static = true;
                    continue;
                }
            }
            if !match_name || known(name) {
                return Ok(DirFindings { found: true, enablement: true, same_name_link: false });
            }
        }
        let mut same_name_link = false;
        for (name, target_name) in &symlinks.direct {
            match install_rules::direct_symlink(&info.name, name, target_name.as_deref(), ignore_same_name) {
                install_rules::Direct::SameName => same_name_link = true,
                install_rules::Direct::Unrelated => {}
                install_rules::Direct::Candidate => {
                    if !match_name || known(name) {
                        return Ok(DirFindings { found: true, enablement: false, same_name_link });
                    }
                }
            }
        }
        if let Some(e) = symlinks.direct_error {
            return Err(e);
        }
        Ok(DirFindings { found: found_static, enablement: false, same_name_link })
    }

    /// `find_symlinks_in_scope()`: whether and how the unit is enabled,
    /// from the symlinks in every directory of the search path.
    // port: src/shared/install.c find_symlinks_in_scope partial
    fn find_symlinks_in_scope(&self, info: &InstallInfo, match_name: bool) -> Result<Option<UnitFileState>, i32> {
        let mut seen = install_rules::ScopeFindings::new();
        let mut ignore_same_name = false;
        for dir in &self.paths.lookup.search_path {
            let found = self.find_symlinks(info, match_name, ignore_same_name, dir)?;
            let place = install_rules::Place {
                persistent_config: path::equal(dir, &self.paths.persistent_config),
                runtime: self.paths.is_runtime(dir, false)?,
                vendor: self.paths.is_vendor(dir),
            };
            if seen.add(found, place) {
                return Ok(Some(UnitFileState::Enabled));
            }
            // What comes after the unit file's own directory is hidden by it.
            if !ignore_same_name && info.path.as_ref().is_some_and(|p| path::startswith(p, dir).is_some()) {
                ignore_same_name = true;
            }
        }
        Ok(seen.state(resolve::parse(&info.name).is_some_and(|p| p.is_instance())))
    }
}

/// `unit_file_lookup_state()`: the state of the unit file `name`, as
/// `systemctl is-enabled` prints it. `ENOENT` when there is no such unit
/// file.
// port: src/shared/install.c unit_file_lookup_state_cached partial
// port: src/shared/install.c unit_file_lookup_state partial
// port: src/shared/install.c unit_file_get_state partial
pub fn unit_file_state(paths: &InstallPaths, name: &[u8], getenv: Getenv) -> Result<UnitFileState, i32> {
    // `is-enabled` logs the config-parse warnings to stderr; most callers
    // have nowhere to put them, so they are discarded here.
    let mut warnings = Warnings::new();
    unit_file_state_warn(paths, name, getenv, &mut warnings)
}

/// As [`unit_file_state`], but the config-parse and symlink diagnostics that
/// reading the unit file raises are appended to `warnings`, as upstream's
/// `unit_file_get_state()` logs them. `systemctl` calls `unit_file_get_state`
/// again after a `--user` `disable`, so those warnings surface a second time.
// port: src/shared/install.c unit_file_lookup_state partial
// port: src/shared/install.c unit_file_get_state partial
pub fn unit_file_state_warn(paths: &InstallPaths, name: &[u8], getenv: Getenv, warnings: &mut Warnings) -> Result<UnitFileState, i32> {
    if resolve::parse(name).is_none() {
        return Err(EINVAL);
    }
    let mut ctx = Context { paths, getenv, infos: Vec::new() };
    let i = ctx.discover(name, Search { load: true, follow_config_symlinks: true, dropin: false }, warnings)?;
    let info = ctx.infos.get(i).ok_or(EINVAL)?;
    let path = info.path.as_deref().ok_or(EINVAL)?;
    match info.mode {
        Some(InstallMode::Masked) => {
            Ok(if paths.is_runtime(path, true)? { UnitFileState::MaskedRuntime } else { UnitFileState::Masked })
        }
        Some(InstallMode::Regular) => {
            // The name asked for is another one than the file's.
            if !path::equal_filename(name, path) && !resolve::parse(&info.name).is_some_and(|p| p.is_instance()) {
                return Ok(UnitFileState::Alias);
            }
            if paths.is_generator(path)? {
                return Ok(UnitFileState::Generated);
            }
            if paths.is_transient(path)? {
                return Ok(UnitFileState::Transient);
            }
            // The symlinks `systemctl enable` would make for this unit
            // first, then any other name the file is known under.
            if let Some(state) = ctx.find_symlinks_in_scope(info, true)? {
                return Ok(state);
            }
            let other_names = ctx.find_symlinks_in_scope(info, false)?.is_some();
            Ok(install_rules::unlinked_state(other_names, info.has_rules(), info.has_also()))
        }
        _ => Err(EINVAL),
    }
}

// ---------------------------------------------------------------------------
// What changes the file system: mask, unmask, link.
// ---------------------------------------------------------------------------

const ETXTBSY: i32 = 26;
const EEXIST: i32 = 17;
const ERFKILL: i32 = 132;
const EDESTADDRREQ: i32 = 89;
const EADDRNOTAVAIL: i32 = 99;
const EIDRM: i32 = 43;
const EUNATCH: i32 = 49;

/// `InstallChangeType`: what was done, or what went wrong.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ChangeKind {
    Symlink,
    Unlink,
    MaskDependency,
    UnmaskDependency,
    IsMasked,
    IsMaskedGenerator,
    IsDangling,
    DestinationNotPresent,
    AuxiliaryFailed,
    /// An `errno` value.
    Error(i32),
}

/// `InstallChange`
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Change {
    pub kind: ChangeKind,
    pub path: Vec<u8>,
    pub source: Option<Vec<u8>>,
}

/// `UnitFileFlags`, as far as they are acted on.
#[derive(Debug, Clone, Copy, Default)]
pub struct Flags {
    /// `UNIT_FILE_RUNTIME`: below `/run` rather than `/etc`.
    pub runtime: bool,
    /// `UNIT_FILE_FORCE`: replace a symlink that leads elsewhere.
    pub force: bool,
    /// `UNIT_FILE_DRY_RUN`: say what would be removed, remove nothing.
    pub dry_run: bool,
}

/// `install_changes_add()` for something done.
// port: src/shared/install.c install_changes_add tested=install_differential
fn change(changes: &mut Vec<Change>, kind: ChangeKind, path: &[u8], source: Option<&[u8]>) {
    changes.push(Change { kind, path: path::simplify(path), source: source.map(path::simplify) });
}

/// `install_changes_add()` for an error, which it hands back.
fn failure(changes: &mut Vec<Change>, e: i32, path: &[u8], source: Option<&[u8]>) -> i32 {
    change(changes, ChangeKind::Error(e), path, source);
    e
}

/// `RET_GATHER()`: the first error stays.
fn gather(ret: &mut Result<(), i32>, r: Result<(), i32>) {
    if ret.is_ok() {
        *ret = r;
    }
}

/// The text of an `errno` value, as `%m` gives it.
pub fn strerror(e: i32) -> String {
    let text = io::Error::from_raw_os_error(e).to_string();
    text.split(" (os error").next().unwrap_or_default().to_owned()
}

fn show(b: &[u8]) -> String {
    String::from_utf8_lossy(b).into_owned()
}

impl Change {
    /// `install_change_dump_success()`: the line for something done.
    // port: src/shared/install.c install_change_dump_success tested=install_differential
    fn success(&self) -> String {
        let path = show(&self.path);
        let source = show(self.source.as_deref().unwrap_or_default());
        match self.kind {
            ChangeKind::Symlink => format!("Created symlink '{path}' \u{2192} '{source}'."),
            ChangeKind::Unlink => format!("Removed '{path}'."),
            ChangeKind::MaskDependency => format!("Masked dependency '{path}'."),
            ChangeKind::UnmaskDependency => format!("Unmasked dependency '{path}'."),
            ChangeKind::IsMasked => format!("Unit {path} is masked, ignoring."),
            ChangeKind::IsMaskedGenerator => {
                format!("Unit {path} is masked via a generator and cannot be unmasked, skipping.")
            }
            ChangeKind::IsDangling => format!("Unit {path} is an alias to a non-existent unit, ignoring."),
            ChangeKind::DestinationNotPresent => {
                format!("Unit {source} is added as a dependency to a non-existent unit {path}.")
            }
            ChangeKind::AuxiliaryFailed => format!("Failed to enable auxiliary unit {path}, ignoring."),
            ChangeKind::Error(_) => String::new(),
        }
    }

    /// `install_change_dump_error()`: what an error means for a unit, if
    /// it is one of those with a meaning.
    // port: src/shared/install.c install_change_dump_error partial
    fn error_message(&self, e: i32) -> Option<String> {
        let path = show(&self.path);
        let source = self.source.as_deref().map(show);
        Some(match e {
            EEXIST => match source {
                Some(s) => format!("File '{path}' already exists and is a symlink to {s}"),
                None => format!("File '{path}' already exists"),
            },
            ERFKILL => format!("Unit {path} is masked"),
            EADDRNOTAVAIL => format!("Unit {path} is transient or generated"),
            ETXTBSY => format!("File '{path}' is under the systemd unit hierarchy already"),
            EBADSLT => format!("Invalid specifier in unit {path}"),
            EIDRM => format!(
                "Refusing to operate on template unit {} when destination unit {path} is a non-template unit",
                source.unwrap_or_default()
            ),
            EUCLEAN => format!("Invalid unit name {path}"),
            ELOOP => format!("Refusing to operate on linked unit file {path}"),
            EXDEV => match source {
                Some(s) => format!("Cannot alias {s} as {path}"),
                None => format!("Invalid unit reference {path}"),
            },
            ENOENT => format!("Unit {path} does not exist"),
            ENOLINK => format!("Unit {path} is an unresolvable alias"),
            EUNATCH => format!("Cannot resolve specifiers in unit {path}"),
            _ => return None,
        })
    }
}

/// `install_changes_dump()`: the lines `systemctl` logs for these changes
/// and this result of the operation `verb`, and what it then returns: the
/// first error of the result and of the changes.
// port: src/shared/install.c install_changes_dump tested=install_differential
pub fn changes_dump(result: Result<(), i32>, verb: &str, changes: &[Change], quiet: bool) -> (Vec<String>, Result<(), i32>) {
    let mut lines = Vec::new();
    let mut error = result;
    let mut logged = false;
    for c in changes {
        match c.kind {
            ChangeKind::Error(e) => {
                lines.push(match c.error_message(e) {
                    Some(m) => format!("Failed to {verb} unit: {m}"),
                    None => format!("Failed to {verb} unit {}: {}", show(&c.path), strerror(e)),
                });
                gather(&mut error, Err(e));
                logged = true;
            }
            _ => {
                if !quiet {
                    lines.push(c.success());
                }
            }
        }
    }
    if let (Err(e), false) = (error, logged) {
        lines.push(format!("Failed to {verb} units: {}.", strerror(e)));
    }
    (lines, error)
}

/// The mode of a directory that is made for a unit.
const DIRECTORY_MODE: u32 = 0o755;

/// One directory of `mkdir_parents()`: made with `DIRECTORY_MODE`, exactly
/// that and not what the umask leaves of it. What is there already is left
/// as it is, whatever it is.
// port: src/basic/mkdir.c mkdirat_safe_internal partial
// port: src/basic/fs-util.c chmod_and_chown_at partial
fn mkdir_exact(dir: &Path) -> Result<(), i32> {
    match fs::DirBuilder::new().mode(DIRECTORY_MODE).create(dir) {
        Ok(()) => {}
        Err(e) if errno(&e) == EEXIST => return Ok(()),
        Err(e) => return Err(errno(&e)),
    }
    // chmod_and_chown_at(), through a file descriptor as upstream, so that
    // no symlink in its place is followed.
    let meta = fs::symlink_metadata(dir).map_err(|e| errno(&e))?;
    if meta.is_symlink() || meta.permissions().mode() & 0o7777 == DIRECTORY_MODE {
        return Ok(());
    }
    DirFd::chmod_seen(dir, &meta, DIRECTORY_MODE)
}

/// `mkdir_parents_label()` with mode 0755: make the directories above
/// `path` that are missing. PID 1 runs with a umask of 0, so what
/// `fs::create_dir_all()` makes would be writable for everyone.
// port: src/shared/mkdir.h mkdir_parents_label partial
// port: src/basic/mkdir.c mkdirat_parents_internal partial
pub(crate) fn mkdir_parents(path: &[u8]) -> Result<(), i32> {
    if !path::is_safe(path) {
        return Err(ENOTDIR);
    }
    let parent = match path::extract_directory(path) {
        Ok(p) => p,
        // Nothing is above it.
        Err(EADDRNOTAVAIL | EDESTADDRREQ) => return Ok(()),
        Err(e) => return Err(e),
    };
    match fs::metadata(to_path(&parent)) {
        Ok(m) if m.is_dir() => return Ok(()),
        Ok(_) => return Err(ENOTDIR),
        Err(_) => {}
    }
    let mut at = PathBuf::new();
    for part in to_path(&parent).components() {
        at.push(part);
        if part != Component::RootDir {
            mkdir_exact(&at)?;
        }
    }
    Ok(())
}

/// `random_u64()`, for names that must not meet and need not be secret.
/// The standard library has the kernel's random numbers in the keys of its
/// hash maps, and new keys for each of them.
fn random_u64() -> u64 {
    RandomState::new().build_hasher().finish()
}

/// `tempfn_random()`: the path of what stands in for the file `path` while
/// it is replaced, next to it. `EINVAL` when that is too long for a path.
// port: src/basic/tmpfile-util.c tempfn_random partial
// port: src/basic/tmpfile-util.c tempfn_build partial
pub(crate) fn temporary_path(path: &[u8]) -> Result<Vec<u8>, i32> {
    let (start, len) = path::extract_filename(path)?;
    let name = install_rules::temporary_name(path.get(start..start + len).unwrap_or_default(), random_u64());
    let temporary = match path::extract_directory(path) {
        Ok(dir) => path::simplify(&join(&dir, &name)),
        Err(EDESTADDRREQ) => name,
        Err(e) => return Err(e),
    };
    if !path::is_valid(&temporary) {
        return Err(EINVAL);
    }
    Ok(temporary)
}

/// `symlink_atomic()`: make `new_path` a symlink to `old_path` in place of
/// what is there: under a hidden, random name first, then renamed over it.
// port: src/basic/fs-util.c symlinkat_atomic_full_label partial
fn symlink_atomic(old_path: &[u8], new_path: &[u8]) -> Result<(), i32> {
    let temporary = temporary_path(new_path)?;
    std::os::unix::fs::symlink(to_path(old_path), to_path(&temporary)).map_err(|e| errno(&e))?;
    fs::rename(to_path(&temporary), to_path(new_path)).map_err(|e| {
        let _ = fs::remove_file(to_path(&temporary));
        errno(&e)
    })
}

/// `rmdir_parents()`: remove the directories above `path` that are empty,
/// up to `stop`. None when one of the two has ".." in it.
// port: src/basic/fs-util.c rmdir_parents partial
fn rmdir_parents(path: &[u8], stop: &[u8]) {
    if !path::is_safe(path) || !path::is_safe(stop) {
        return;
    }
    let mut p = path.to_vec();
    while let Ok(parent) = path::extract_directory(&p) {
        if path::startswith(stop, &parent).is_some() {
            return;
        }
        match fs::remove_dir(to_path(&parent)) {
            Ok(()) => {}
            Err(e) if errno(&e) == ENOENT => {}
            Err(_) => return,
        }
        p = parent;
    }
}

/// A set of paths, as `path_hash_ops` compares them.
#[derive(Default)]
struct PathSet(Vec<Vec<u8>>);

impl PathSet {
    fn contains(&self, p: &[u8]) -> bool {
        self.0.iter().any(|q| path::equal(q, p))
    }

    /// `mark_symlink_for_removal()`: true when the path is new.
    // port: src/shared/install.c mark_symlink_for_removal tested=install_differential
    fn mark(&mut self, p: &[u8]) -> bool {
        if self.contains(p) {
            return false;
        }
        self.0.push(path::simplify(p));
        true
    }

    // port: src/shared/install.c set_contains_symlink tested=install_differential
    fn contains_symlink(&self, name: &[u8], template: Option<&[u8]>, dest: Option<&[u8]>, dest_name: Option<&[u8]>) -> bool {
        self.contains(name) || [template, dest, dest_name].iter().flatten().any(|p| self.contains(p))
    }
}

/// A directory that `remove_marked_in()` is in the middle of.
struct OpenDir {
    /// None for the one it was given.
    fd: Option<DirFd>,
    path: Vec<u8>,
    /// What is still to be looked at, in the order the file system gives, as
    /// upstream: with a symlink to a symlink, which of the two is met first
    /// decides whether the first still resolves, and so whether it goes.
    entries: std::vec::IntoIter<(OsString, fs::FileType)>,
    /// The error that ended the list, or that ends the work on it.
    end: Result<(), i32>,
    /// The first error of an entry.
    result: Result<(), i32>,
}

impl OpenDir {
    fn list(fd: Option<DirFd>, given: &DirFd, path: Vec<u8>) -> OpenDir {
        let (entries, end) = fd.as_ref().unwrap_or(given).list();
        OpenDir { fd, path, entries: entries.into_iter(), end, result: Ok(()) }
    }
}

/// What an error of one symlink ends.
enum Stop {
    /// The work on that symlink.
    Entry(i32),
    /// The work on the directory it is in.
    Directory(i32),
}

impl InstallPaths {
    /// The directory a change goes to: `/etc/systemd/system` and the like,
    /// or with `runtime` its counterpart below `/run`. `ENXIO` when the scope
    /// has no such directory, as upstream returns for a NULL `runtime_config`
    /// (a user manager without `$XDG_RUNTIME_DIR`).
    // port: src/shared/install.c config_path_from_flags partial
    fn config_path(&self, flags: Flags) -> Result<&[u8], i32> {
        let dir = if flags.runtime { &self.runtime_config } else { &self.persistent_config };
        if dir.is_empty() {
            return Err(ENXIO);
        }
        Ok(dir)
    }

    /// The path without the root directory in front, or as it is when it
    /// is not below the root.
    fn below_root<'a>(&self, path: &'a [u8]) -> &'a [u8] {
        install_rules::skip_root(self.root(), path).and_then(|at| path.get(at..)).unwrap_or(path)
    }

    /// Whether two targets of the symlink `src` mean the same to the
    /// enablement logic: the same file, or files of one name that are
    /// both in the search path. An error when one of them has no file
    /// name, as a target that ends in `..`.
    // port: src/shared/install.c chroot_unit_symlinks_equivalent tested=install_differential
    fn symlinks_equivalent(&self, src: &[u8], target_a: &[u8], target_b: &[u8]) -> Result<bool, i32> {
        let root = self.root().unwrap_or(b"/");
        let relative = target_a.first() != Some(&b'/') || target_b.first() != Some(&b'/');
        let dirname = if relative { path::extract_directory(src)? } else { Vec::new() };
        let full = |t: &[u8]| join(if t.first() == Some(&b'/') { root } else { &dirname }, t);
        let (a, b) = (full(target_a), full(target_b));
        let same_inode = || match (fs::metadata(to_path(&a)), fs::metadata(to_path(&b))) {
            (Ok(a), Ok(b)) => a.dev() == b.dev() && a.ino() == b.ino(),
            _ => false,
        };
        if path::equal(&a, &b) || same_inode() {
            return Ok(true);
        }
        path::extract_filename(&a)?;
        path::extract_filename(&b)?;
        let inside = |p: &[u8]| self.lookup.search_path.iter().any(|d| path::startswith(p, d).is_some());
        Ok(path::equal_filename(&a, &b) && inside(&a) && inside(&b))
    }

    /// `create_symlink()`: make `new_path` a symlink to `old_path`, unless
    /// it is one already.
    // port: src/shared/install.c create_symlink tested=install_differential
    fn create_symlink(&self, old_path: &[u8], new_path: &[u8], force: bool, changes: &mut Vec<Change>) -> Result<(), i32> {
        let old_path = self.below_root(old_path);
        let resolved;
        let new_path = match self.root() {
            Some(root) => match chase(new_path, Some(root), ChaseFlags { nofollow: true, nonexistent: true }) {
                Ok(p) => {
                    resolved = p;
                    resolved.as_slice()
                }
                Err(e) => return Err(failure(changes, errno(&e), new_path, None)),
            },
            None => new_path,
        };
        let _ = mkdir_parents(new_path);
        match std::os::unix::fs::symlink(to_path(old_path), to_path(new_path)) {
            Ok(()) => {
                change(changes, ChangeKind::Symlink, new_path, Some(old_path));
                return Ok(());
            }
            Err(e) if errno(&e) == EEXIST => {}
            Err(e) => return Err(failure(changes, errno(&e), new_path, None)),
        }
        let dest = match fs::read_link(to_path(new_path)) {
            Ok(d) => d.into_os_string().into_vec(),
            // Something that is no symlink is in the way.
            Err(e) if errno(&e) == EINVAL => return Err(failure(changes, EEXIST, new_path, None)),
            Err(e) => return Err(failure(changes, errno(&e), new_path, None)),
        };
        // Upstream takes an error for "the same" here: a symlink to `..`
        // stays, and masking the unit does nothing and says nothing.
        if self.symlinks_equivalent(new_path, &dest, old_path).unwrap_or(true) {
            return Ok(());
        }
        if !force {
            return Err(failure(changes, EEXIST, new_path, Some(&dest)));
        }
        if let Err(e) = symlink_atomic(old_path, new_path) {
            return Err(failure(changes, e, new_path, None));
        }
        change(changes, ChangeKind::Unlink, new_path, None);
        change(changes, ChangeKind::Symlink, new_path, Some(old_path));
        Ok(())
    }

    // port: src/shared/install.c path_is_mask tested=install_differential
    fn path_is_mask(&self, path: &[u8]) -> Result<bool, i32> {
        match null_or_empty_path_with_root(path, self.root()) {
            Err(ENOENT | ENOTDIR | ELOOP) => Ok(false),
            other => other,
        }
    }

    /// One pass of `remove_marked_symlinks()` over an open directory, whose
    /// path `dir` is `config_path` or below it: the symlinks that are named
    /// like something in `marked` or lead to it go, and are marked
    /// themselves. An error does not keep the rest from going. The first is
    /// returned, or the one that ended the list of the directory.
    ///
    /// Upstream calls itself for each directory. The directories that are
    /// open are a list here, so that how deep they may go is a matter of
    /// how many files may be open, as it is upstream (`EMFILE`), and not of
    /// the stack.
    // port: src/shared/install.c remove_marked_symlinks_fd partial
    fn remove_marked_in(
        &self,
        marked: &mut PathSet,
        (fd, dir): (&DirFd, &[u8]),
        config_path: &[u8],
        dry_run: bool,
        restart: &mut bool,
        changes: &mut Vec<Change>,
    ) -> Result<(), i32> {
        let mut above: Vec<OpenDir> = Vec::new();
        let mut current = OpenDir::list(None, fd, dir.to_vec());
        loop {
            let at = current.fd.as_ref().unwrap_or(fd);
            let Some((entry, file_type)) = current.entries.next() else {
                let result = current.end.and(current.result);
                let Some(parent) = above.pop() else {
                    return result;
                };
                current = parent;
                gather(&mut current.result, result);
                continue;
            };
            if path::hidden_or_backup_file(entry.as_bytes()) {
                continue;
            }
            // By the descriptor and not by the path, in whose place there
            // may be a symlink to another directory by now.
            let by_fd = at.entry(&entry);
            let entry = entry.into_vec();
            if file_type.is_dir() {
                match DirFd::open_nofollow(&by_fd) {
                    Ok(sub) => {
                        let sub = OpenDir::list(Some(sub), fd, join(&current.path, &entry));
                        above.push(std::mem::replace(&mut current, sub));
                    }
                    // Gone, or something else by now.
                    Err(ENOENT | ENOTDIR | ELOOP) => {}
                    Err(e) => gather(&mut current.result, Err(e)),
                }
            } else if file_type.is_symlink() && resolve::parse(&entry).is_some() {
                let p = path::simplify(&join(&current.path, &entry));
                if let Err(stop) = self.remove_marked_symlink(marked, (&by_fd, &p, &entry), config_path, dry_run, restart, changes) {
                    match stop {
                        Stop::Entry(e) => gather(&mut current.result, Err(e)),
                        // Nothing more of this directory is looked at.
                        Stop::Directory(e) => {
                            current.entries = Vec::new().into_iter();
                            current.end = Err(e);
                        }
                    }
                }
            }
        }
    }

    /// The symlink at `p`, called `entry` and named by the descriptor of its
    /// directory in `by_fd`, for `remove_marked_in()`.
    fn remove_marked_symlink(
        &self,
        marked: &mut PathSet,
        (by_fd, p, entry): (&Path, &[u8], &[u8]),
        config_path: &[u8],
        dry_run: bool,
        restart: &mut bool,
        changes: &mut Vec<Change>,
    ) -> Result<(), Stop> {
        let template = name::template_bytes(entry).ok();
        let mut found = marked.contains_symlink(entry, template.as_deref(), None, None);
        if !found {
            // Only now is the symlink followed.
            let dest = match chase(p, self.root(), ChaseFlags { nofollow: false, nonexistent: true }) {
                Ok(d) => d,
                Err(e) if errno(&e) == ENOENT => return Ok(()),
                Err(e) => return Err(Stop::Entry(failure(changes, errno(&e), p, None))),
            };
            let (start, len) = path::extract_filename(&dest).map_err(Stop::Directory)?;
            let dest_name = dest.get(start..start + len);
            found = marked.contains_symlink(entry, template.as_deref(), Some(&dest), dest_name);
        }
        // Masks stay: removing one would unmask the unit or enable it.
        if !found || self.path_is_mask(p).map_err(Stop::Directory)? {
            return Ok(());
        }
        if !dry_run {
            match fs::remove_file(by_fd) {
                Ok(()) => {}
                Err(e) if errno(&e) == ENOENT => {}
                Err(e) => return Err(Stop::Entry(failure(changes, errno(&e), p, None))),
            }
            if path::startswith(p, config_path).is_some() {
                rmdir_parents(p, config_path);
            }
        }
        change(changes, ChangeKind::Unlink, p, None);
        // What led to the symlink that is gone goes too.
        if marked.mark(self.below_root(p)) && !dry_run {
            *restart = true;
        }
        Ok(())
    }

    /// `remove_marked_symlinks()` for the administrator's directories.
    // port: src/shared/install.c remove_marked_symlinks partial
    fn remove_marked(&self, marked: &mut PathSet, config_path: &[u8], dry_run: bool, changes: &mut Vec<Change>) -> Result<(), i32> {
        if marked.0.is_empty() {
            return Ok(());
        }
        let fd = match DirFd::open(to_path(config_path)) {
            Ok(fd) => fd,
            Err(ENOENT) => return Ok(()),
            Err(e) => return Err(e),
        };
        let mut ret = Ok(());
        loop {
            let mut restart = false;
            let r = self.remove_marked_in(marked, (&fd, config_path), config_path, dry_run, &mut restart, changes);
            gather(&mut ret, r);
            if !restart {
                return ret;
            }
        }
    }
}

/// `unit_file_mask()`: a symlink to `/dev/null` for each name.
// port: src/shared/install.c unit_file_mask tested=install_differential
pub fn mask(paths: &InstallPaths, flags: Flags, names: &[Vec<u8>], changes: &mut Vec<Change>) -> Result<(), i32> {
    let config_path = paths.config_path(flags)?;
    let mut ret = Ok(());
    for name in names {
        if resolve::parse(name).is_none() {
            gather(&mut ret, Err(EINVAL));
            continue;
        }
        let r = paths.create_symlink(b"/dev/null", &join(config_path, name), flags.force, changes);
        gather(&mut ret, r);
    }
    ret
}

/// `unit_file_unmask()`: remove the masks of these names, and the
/// symlinks that led to them.
// port: src/shared/install.c unit_file_unmask tested=install_differential
pub fn unmask(paths: &InstallPaths, flags: Flags, names: &[Vec<u8>], changes: &mut Vec<Change>, warnings: &mut Warnings) -> Result<(), i32> {
    let config_path = paths.config_path(flags)?;
    let mut todo: Vec<&[u8]> = Vec::new();
    for name in names {
        if resolve::parse(name).is_none() {
            return Err(EINVAL);
        }
        // Without a root directory a generator may be what masks the unit.
        if paths.root().is_none() {
            let getenv = |_: &str| None;
            let mut ctx = Context { paths, getenv: &getenv, infos: Vec::new() };
            let found = ctx
                .add(Some(name), None, false)
                .and_then(|i| ctx.search(i, Search { load: false, follow_config_symlinks: false, dropin: false }, warnings).map(|()| i));
            if let Some(info) = found.ok().and_then(|i| ctx.infos.get(i)) {
                if let (Some(InstallMode::Masked), Some(path)) = (info.mode, info.path.as_deref()) {
                    if paths.is_generator(path).unwrap_or(true) {
                        change(changes, ChangeKind::IsMaskedGenerator, name, Some(path));
                    }
                }
            }
        }
        match null_or_empty(&join(config_path, name)) {
            Ok(true) => {}
            Ok(false) => continue,
            Err(e) if errno(&e) == ENOENT => continue,
            Err(e) => return Err(errno(&e)),
        }
        if !todo.contains(&name.as_slice()) {
            todo.push(name);
        }
    }
    let mut ret = Ok(());
    let mut marked = PathSet::default();
    for name in todo {
        let path = join(config_path, name);
        if !flags.dry_run {
            match fs::remove_file(to_path(&path)) {
                Ok(()) => {}
                Err(e) if errno(&e) == ENOENT => continue,
                Err(e) => {
                    gather(&mut ret, Err(failure(changes, errno(&e), &path, None)));
                    continue;
                }
            }
        }
        change(changes, ChangeKind::Unlink, &path, None);
        marked.mark(paths.below_root(&path));
    }
    let r = paths.remove_marked(&mut marked, config_path, flags.dry_run, changes);
    gather(&mut ret, r);
    ret
}

/// `unit_file_link()`: make unit files from outside the search path
/// available in it, each by a symlink of its name.
// port: src/shared/install.c unit_file_link tested=install_differential
// port: src/shared/install.c in_search_path tested=install_differential
// port: src/shared/install.c underneath_search_path tested=install_differential
pub fn link(paths: &InstallPaths, flags: Flags, files: &[Vec<u8>], changes: &mut Vec<Change>) -> Result<(), i32> {
    let config_path = paths.config_path(flags)?;
    let mut todo: Vec<(&[u8], &[u8])> = Vec::new();
    for file in files {
        if todo.iter().any(|(path, _)| path::equal(path, file)) {
            continue;
        }
        if file.first() != Some(&b'/') {
            return Err(failure(changes, EINVAL, file, None));
        }
        let name = match path::extract_filename(file) {
            Ok((start, len)) => file.get(start..start + len).unwrap_or_default(),
            Err(e) => return Err(failure(changes, e, file, None)),
        };
        if resolve::parse(name).is_none() {
            return Err(failure(changes, EUCLEAN, file, None));
        }
        let full = match paths.root() {
            Some(root) => join(root, file),
            None => file.clone(),
        };
        // verify_regular_at() without following a symlink
        let verified = match fs::symlink_metadata(to_path(&full)) {
            Err(e) => Err(errno(&e)),
            Ok(m) if m.is_dir() => Err(EISDIR),
            Ok(m) if m.file_type().is_symlink() => Err(ELOOP),
            Ok(m) if !m.is_file() => Err(EBADFD),
            Ok(_) => Ok(()),
        };
        if let Err(e) = verified {
            return Err(failure(changes, e, file, None));
        }
        match path::extract_directory(file) {
            Err(e) => return Err(failure(changes, e, file, None)),
            // Nothing to do for a file that is in the search path already.
            Ok(parent) if paths.lookup.search_path.iter().any(|d| path::equal(d, &parent)) => continue,
            Ok(_) => {}
        }
        if paths.lookup.search_path.iter().any(|d| path::startswith(file, d).is_some()) {
            return Err(failure(changes, ETXTBSY, file, None));
        }
        todo.push((file, name));
    }
    let mut ret = Ok(());
    for (path, name) in todo {
        let r = paths.create_symlink(path, &join(config_path, name), flags.force, changes);
        gather(&mut ret, r);
    }
    ret
}

// ---------------------------------------------------------------------------
// disable
// ---------------------------------------------------------------------------

impl ChangeKind {
    /// `install_changes_have_modification()` for one change.
    // port: src/shared/install.h install_changes_have_modification tested=install_differential
    fn is_modification(self) -> bool {
        matches!(self, ChangeKind::Symlink | ChangeKind::Unlink | ChangeKind::MaskDependency | ChangeKind::UnmaskDependency)
    }
}

/// Whether the entry `name` of a dependency directory stands for the unit
/// `unit`: its own name, or an instance of it.
// port: src/shared/install.c dependency_name_matches tested=install_differential
fn dependency_name_matches(unit: &[u8], name: &[u8]) -> bool {
    name == unit || name::template_bytes(name).is_ok_and(|t| t == unit)
}

/// `dependency_symlinks_list()` without following symlinks: the entries
/// named like units in the dependency directories of the search
/// directory `path`, sorted.
// port: src/shared/install.c dependency_symlinks_list partial
fn dependency_symlinks_list(path: &[u8], root: Option<&[u8]>) -> Result<Vec<Vec<u8>>, i32> {
    let resolved = match chase(path, root, ChaseFlags { nofollow: false, nonexistent: false }) {
        Ok(p) => p,
        Err(e) if matches!(errno(&e), ENOENT | ENOTDIR | EACCES) => return Ok(Vec::new()),
        Err(e) => return Err(errno(&e)),
    };
    let mut out = Vec::new();
    for (dir, file_type) in list(&resolved) {
        if path::hidden_or_backup_file(&dir) || install_rules::dependency_dir_suffix(&dir).is_none() || !file_type.is_dir() {
            continue;
        }
        let dir_path = join(path, &dir);
        for (entry, _) in list(&join(&resolved, &dir)) {
            // Entries of every type: an empty file is a mask too.
            if !path::hidden_or_backup_file(&entry) && resolve::parse(&entry).is_some() {
                out.push(join(&dir_path, &entry));
            }
        }
    }
    out.sort();
    Ok(out)
}

impl<'a> Context<'a> {
    /// `install_context_mark_for_removal()`: go through the units asked
    /// about and those their `Also=` names, and mark the names whose
    /// symlinks are to go.
    // port: src/shared/install.c install_context_mark_for_removal partial
    fn mark_for_removal(&mut self, marked: &mut PathSet, changes: &mut Vec<Change>, warnings: &mut Warnings) -> Result<(), i32> {
        let flags = Search { load: true, follow_config_symlinks: true, dropin: false };
        while let Some(i) = self.infos.iter().position(|info| !info.processed) {
            if let Some(info) = self.infos.get_mut(i) {
                info.processed = true;
            }
            let r = self.traverse(i, flags, warnings);
            let Some(info) = self.infos.get(i) else {
                return Err(EINVAL);
            };
            let shown = info.path.as_deref().unwrap_or(&info.name);
            match r {
                // The name leads to a dangling symlink: the name goes.
                Err(ENOLINK) => change(changes, ChangeKind::IsDangling, shown, None),
                // No unit, but a leftover symlink should still go.
                Err(ENOENT) => {
                    if !info.auxiliary {
                        failure(changes, ENOENT, shown, None);
                    }
                }
                Err(e) => {
                    failure(changes, e, shown, None);
                }
                Ok(_) => match info.mode {
                    Some(InstallMode::Masked) => {
                        change(changes, ChangeKind::IsMasked, shown, None);
                        continue;
                    }
                    Some(InstallMode::Regular) => {}
                    _ => continue,
                },
            }
            marked.mark(&info.name);
        }
        Ok(())
    }

    /// `install_info_mask_dependencies()`: shadow with a symlink to
    /// `/dev/null` each symlink below `/usr` that enables the unit. What
    /// the vendor installed cannot be removed for the administrator.
    // port: src/shared/install.c install_info_mask_dependencies tested=install_differential
    fn mask_info_dependencies(
        &self,
        info: &InstallInfo,
        vendor_search_path: &Vec<Vec<u8>>,
        config_path: &[u8],
        dry_run: bool,
        changes: &mut Vec<Change>,
    ) -> Result<(), i32> {
        let mut vendor_symlinks = Vec::new();
        for dir in vendor_search_path {
            vendor_symlinks.extend(dependency_symlinks_list(dir, self.root())?);
        }
        let mut ret = Ok(());
        for vendor_path in &vendor_symlinks {
            let (start, len) = path::extract_filename(vendor_path)?;
            let entry = vendor_path.get(start..start + len).unwrap_or_default();
            if !dependency_name_matches(&info.name, entry) {
                continue;
            }
            let dir_path = path::extract_directory(vendor_path)?;
            let (start, len) = path::extract_filename(&dir_path)?;
            let dir = dir_path.get(start..start + len).unwrap_or_default();
            if !self.dependency_is_enablement(info, dir, entry) {
                continue;
            }
            if !self.paths.dependency_entry_is_used(vendor_search_path, &dir_path, entry)? {
                continue;
            }
            let path = join(&join(config_path, dir), entry);
            // Something that is no symlink shadows the vendor's already.
            match fs::symlink_metadata(to_path(&path)) {
                Ok(m) if m.file_type().is_symlink() => {}
                Err(e) if errno(&e) == ENOENT => {}
                _ => continue,
            }
            // An existing mask stays, so that disabling twice is quiet.
            if self.paths.path_is_mask(&path)? {
                continue;
            }
            if !dry_run {
                let _ = mkdir_parents(&path);
                if let Err(e) = symlink_atomic(b"/dev/null", &path) {
                    gather(&mut ret, Err(failure(changes, e, &path, None)));
                    continue;
                }
            }
            change(changes, ChangeKind::MaskDependency, &path, Some(vendor_path));
        }
        ret
    }

    // port: src/shared/install.c install_context_mask_dependencies tested=install_differential
    fn mask_dependencies(&self, config_path: &[u8], dry_run: bool, changes: &mut Vec<Change>) -> Result<(), i32> {
        if self.paths.is_vendor(config_path) {
            return Ok(());
        }
        let vendor: Vec<Vec<u8>> = self.paths.lookup.search_path.iter().filter(|d| self.paths.is_vendor(d)).cloned().collect();
        if vendor.is_empty() {
            return Ok(());
        }
        let mut ret = Ok(());
        for info in self.infos.iter().filter(|info| info.processed && info.mode == Some(InstallMode::Regular)) {
            let r = self.mask_info_dependencies(info, &vendor, config_path, dry_run, changes);
            gather(&mut ret, r);
        }
        ret
    }
}

/// `unit_file_disable()`: remove the symlinks that enable these units and
/// the units their `Also=` names, and mask the ones the vendor installed.
/// True when something changed or a unit has an `[Install]` section;
/// `systemctl` explains itself when neither holds.
// port: src/shared/install.c unit_file_disable partial
// port: src/shared/install.c do_unit_file_disable tested=install_differential
pub fn disable(
    paths: &InstallPaths,
    flags: Flags,
    names: &[Vec<u8>],
    getenv: Getenv,
    changes: &mut Vec<Change>,
    warnings: &mut Warnings,
) -> Result<bool, i32> {
    let config_path = paths.config_path(flags)?;
    let mut ctx = Context { paths, getenv, infos: Vec::new() };
    let search = Search { load: true, follow_config_symlinks: true, dropin: false };
    let mut has_install_info = false;
    for name in names {
        if resolve::parse(name).is_none() {
            return Err(failure(changes, EUCLEAN, name, None));
        }
        let i = ctx.add(Some(name), None, false);
        if let Err(e) = i.and_then(|i| ctx.traverse(i, search, warnings)) {
            failure(changes, e, name, None);
            // A leftover symlink of a unit that is gone is still removed.
            if e != ENOENT {
                return Err(e);
            }
        }
        if let Some(info) = i.ok().and_then(|i| ctx.infos.get(i)) {
            has_install_info = has_install_info || info.has_rules() || info.has_also();
        }
    }
    let mut marked = PathSet::default();
    ctx.mark_for_removal(&mut marked, changes, warnings)?;
    paths.remove_marked(&mut marked, config_path, flags.dry_run, changes)?;
    ctx.mask_dependencies(config_path, flags.dry_run, changes)?;
    Ok(changes.iter().any(|c| c.kind.is_modification()) || has_install_info)
}

// ---------------------------------------------------------------------------
// enable
// ---------------------------------------------------------------------------

/// `RET_GATHER()` for a count: the first error stays.
fn gather_count(ret: &mut Result<i32, i32>, r: Result<(), i32>) {
    if let (Ok(_), Err(e)) = (&*ret, r) {
        *ret = Err(e);
    }
}

/// `if (q != 0 && r >= 0) r = q;`
fn take_count(ret: &mut Result<i32, i32>, q: Result<i32, i32>) {
    if ret.is_ok() && q != Ok(0) {
        *ret = q;
    }
}

/// `dependency_symlinks_list()` following symlinks: as
/// `dependency_symlinks_list()` above, and a dependency directory may be
/// a symlink to one.
// port: src/shared/install.c dependency_symlinks_list partial
fn dependency_symlinks_list_following(path: &[u8], root: Option<&[u8]>) -> Result<Vec<Vec<u8>>, i32> {
    let resolved = match chase(path, root, ChaseFlags { nofollow: false, nonexistent: false }) {
        Ok(p) => p,
        Err(e) if matches!(errno(&e), ENOENT | ENOTDIR | EACCES) => return Ok(Vec::new()),
        Err(e) => return Err(errno(&e)),
    };
    let mut out = Vec::new();
    for (dir, file_type) in list(&resolved) {
        if path::hidden_or_backup_file(&dir)
            || install_rules::dependency_dir_suffix(&dir).is_none()
            || !(file_type.is_dir() || file_type.is_symlink())
        {
            continue;
        }
        let dir_path = join(path, &dir);
        let sub = match chase(&dir_path, root, ChaseFlags { nofollow: false, nonexistent: false }) {
            Ok(p) => p,
            Err(e) if matches!(errno(&e), ENOENT | ENOTDIR | ELOOP | EACCES) => continue,
            Err(e) => return Err(errno(&e)),
        };
        match fs::metadata(to_path(&sub)) {
            Ok(m) if m.is_dir() => {}
            _ => continue,
        }
        for (entry, _) in list(&sub) {
            if !path::hidden_or_backup_file(&entry) && resolve::parse(&entry).is_some() {
                out.push(join(&dir_path, &entry));
            }
        }
    }
    out.sort();
    Ok(out)
}

impl InstallPaths {
    /// Whether the directory of `path` is one of the search path.
    // port: src/shared/install.c in_search_path tested=install_differential
    fn in_search_path(&self, path: &[u8]) -> Result<bool, i32> {
        let parent = path::extract_directory(path)?;
        Ok(self.lookup.search_path.iter().any(|d| path::equal(d, &parent)))
    }
}

impl<'a> Context<'a> {
    /// `install_info_discover_and_check()`: the unit file of a name or of
    /// an absolute path below the root directory, which must not be a
    /// mask, nor made by a generator, nor transient.
    // port: src/shared/install.c install_info_discover_and_check tested=install_differential
    // port: src/shared/install.c install_info_may_process tested=install_differential
    // port: src/shared/install.c install_info_add_auto tested=install_differential
    fn discover_and_check(&mut self, name_or_path: &[u8], flags: Search, changes: &mut Vec<Change>, warnings: &mut Warnings) -> Result<usize, i32> {
        let added = if name_or_path.first() == Some(&b'/') {
            let full = match self.root() {
                Some(root) => join(root, name_or_path),
                None => name_or_path.to_vec(),
            };
            self.add(None, Some(&full), false)
        } else {
            self.add(Some(name_or_path), None, false)
        };
        let i = match added.and_then(|i| self.traverse(i, flags, warnings)) {
            Ok(i) => i,
            Err(e) => return Err(failure(changes, e, name_or_path, None)),
        };
        let Some(info) = self.infos.get(i) else {
            return Err(EINVAL);
        };
        let path = info.path.as_deref().unwrap_or_default();
        if info.mode == Some(InstallMode::Masked) {
            return Err(failure(changes, ERFKILL, path, None));
        }
        // An error of either check counts as a yes, as upstream's does.
        if self.paths.is_generator(path).unwrap_or(true) || self.paths.is_transient(path).unwrap_or(true) {
            return Err(failure(changes, EADDRNOTAVAIL, path, None));
        }
        Ok(i)
    }

    /// `install_info_symlink_link()`: a unit file outside of the search
    /// path is linked into the configuration directory.
    // port: src/shared/install.c install_info_symlink_link tested=install_differential
    fn symlink_link(&self, info: &InstallInfo, config_path: &[u8], force: bool, changes: &mut Vec<Change>) -> Result<i32, i32> {
        let path = info.path.as_deref().unwrap_or_default();
        if self.paths.in_search_path(path)? {
            return Ok(0);
        }
        self.paths.create_symlink(path, &join(config_path, &info.name), force, changes)?;
        Ok(1)
    }

    /// `install_info_symlink_alias()`: one symlink per `Alias=`.
    // port: src/shared/install.c install_info_symlink_alias partial
    fn symlink_alias(&self, info: &InstallInfo, config_path: &[u8], force: bool, changes: &mut Vec<Change>) -> Result<i32, i32> {
        let path = info.path.as_deref().unwrap_or_default();
        let mut ret = Ok(0);
        for alias in &info.aliases {
            let dst = match self.name_printf(&info.name, info.default_instance.as_deref(), alias) {
                Ok(d) => d,
                Err(e) => {
                    gather_count(&mut ret, Err(failure(changes, e, alias, None)));
                    continue;
                }
            };
            let dst = match Context::verify_alias(&info.name, &dst, changes) {
                Ok(updated) => updated.unwrap_or(dst),
                // An alias to the unit itself is passed over quietly.
                Err(ELOOP) => continue,
                Err(e) => {
                    gather_count(&mut ret, Err(e));
                    continue;
                }
            };
            // path_make_absolute()
            let alias_path = if dst.first() == Some(&b'/') { dst } else { join(config_path, &dst) };
            // A unit file outside of the search path was linked into the
            // configuration directory: the alias leads to that symlink.
            let alias_target = if self.paths.in_search_path(path)? { path.to_vec() } else { join(config_path, &info.name) };
            // A symlink that leads nowhere is replaced.
            let broken = match chase(&alias_path, self.root(), ChaseFlags { nofollow: false, nonexistent: true }) {
                Ok(resolved) => fs::symlink_metadata(to_path(&resolved)).is_err(),
                Err(e) if errno(&e) == ENOENT => false,
                Err(e) => {
                    gather_count(&mut ret, Err(errno(&e)));
                    continue;
                }
            };
            let q = self.paths.create_symlink(&alias_target, &alias_path, force || broken, changes).map(|()| 1);
            take_count(&mut ret, q);
        }
        ret
    }

    /// `install_info_symlink_wants()`: one symlink in the `.wants`,
    /// `.requires` or `.upholds` directory of each unit of `list`.
    // port: src/shared/install.c install_info_symlink_wants partial
    // port: src/shared/install.c unit_file_exists_full partial
    fn symlink_wants(
        &self,
        info: &InstallInfo,
        config_path: &[u8],
        list: &[Vec<u8>],
        suffix: &[u8],
        changes: &mut Vec<Change>,
        warnings: &mut Warnings,
    ) -> Result<i32, i32> {
        if list.is_empty() {
            return Ok(0);
        }
        let path = info.path.as_deref().unwrap_or_default();
        let template = resolve::parse(&info.name).is_some_and(|p| p.is_template());
        // A template alone is enabled as its default instance, or only
        // for units that are instances or templates themselves.
        let mut instances_only = false;
        let n = if !template {
            info.name.clone()
        } else if let Some(default_instance) = &info.default_instance {
            let name = name::replace_instance_bytes(&info.name, default_instance, false).map_err(|_| EINVAL)?;
            let mut scratch = Context { paths: self.paths, getenv: self.getenv, infos: Vec::new() };
            let i = scratch.add(Some(&name), None, false)?;
            scratch.search(i, Search { load: false, follow_config_symlinks: true, dropin: false }, warnings)?;
            if let Some(instance) = scratch.infos.get(i) {
                if instance.mode == Some(InstallMode::Masked) {
                    return Err(failure(changes, ERFKILL, instance.path.as_deref().unwrap_or_default(), None));
                }
            }
            name
        } else {
            instances_only = true;
            info.name.clone()
        };
        let mut r = Ok(0);
        for s in list {
            let dst = match self.name_printf(&info.name, info.default_instance.as_deref(), s) {
                Ok(d) => d,
                Err(e) => {
                    gather_count(&mut r, Err(failure(changes, e, s, None)));
                    continue;
                }
            };
            let parts = resolve::parse(&dst);
            let fits = match &parts {
                None => false,
                Some(p) => !instances_only || p.is_instance() || p.is_template(),
            };
            if !fits {
                let e = if parts.is_some() {
                    failure(changes, EIDRM, &dst, Some(&n))
                } else {
                    failure(changes, EUCLEAN, &dst, None)
                };
                gather_count(&mut r, Err(e));
                continue;
            }
            let link = join(config_path, &[dst.as_slice(), suffix, n.as_slice()].concat());
            let q = self.paths.create_symlink(path, &link, true, changes).map(|()| 1);
            take_count(&mut r, q);
            // unit_file_exists(): only a unit that is not found is told.
            let mut scratch = Context { paths: self.paths, getenv: self.getenv, infos: Vec::new() };
            let found = scratch.discover(&dst, Search { load: false, follow_config_symlinks: false, dropin: false }, warnings);
            if found == Err(ENOENT) {
                change(changes, ChangeKind::DestinationNotPresent, &dst, Some(path));
            }
        }
        r
    }

    /// `install_info_apply()`: the symlinks that enable one unit. The
    /// number is 0 when its `[Install]` section asks for none.
    // port: src/shared/install.c install_info_apply tested=install_differential
    fn apply_info(&self, info: &InstallInfo, config_path: &[u8], force: bool, changes: &mut Vec<Change>, warnings: &mut Warnings) -> Result<i32, i32> {
        // Without the unit file linked in, the other symlinks would lead
        // to nothing or to the wrong unit.
        self.symlink_link(info, config_path, force, changes)?;
        let mut r = self.symlink_alias(info, config_path, force, changes);
        for (list, suffix) in [
            (&info.wanted_by, b".wants/".as_slice()),
            (&info.required_by, b".requires/".as_slice()),
            (&info.upheld_by, b".upholds/".as_slice()),
        ] {
            let q = self.symlink_wants(info, config_path, list, suffix, changes, warnings);
            take_count(&mut r, q);
        }
        r
    }

    /// `install_context_apply()`: enable the units asked for and the units
    /// their `Also=` names. The number of units that had something to
    /// enable.
    // port: src/shared/install.c install_context_apply tested=install_differential
    fn apply(&mut self, config_path: &[u8], force: bool, flags: Search, changes: &mut Vec<Change>, warnings: &mut Warnings) -> Result<i32, i32> {
        let mut r: Result<i32, i32> = Ok(0);
        while let Some(i) = self.infos.iter().position(|info| !info.processed) {
            if let Some(info) = self.infos.get_mut(i) {
                info.processed = true;
            }
            let q = self.traverse(i, flags, warnings);
            let Some(info) = self.infos.get(i) else {
                return Err(EINVAL);
            };
            if let Err(e) = q {
                if info.auxiliary {
                    change(changes, ChangeKind::AuxiliaryFailed, &info.name, None);
                    continue;
                }
                return Err(failure(changes, e, &info.name, None));
            }
            match info.mode {
                // A masked unit another unit names in Also=.
                Some(InstallMode::Masked) => {
                    change(changes, ChangeKind::IsMasked, info.path.as_deref().unwrap_or_default(), None);
                    // Something could have been enabled here.
                    r = r.map(|n| n + 1);
                    continue;
                }
                Some(InstallMode::Regular) => {}
                _ => continue,
            }
            let q = self.apply_info(info, config_path, force, changes, warnings);
            r = match (r, q) {
                (Ok(n), Ok(m)) => Ok(n + m),
                (Ok(_), Err(e)) => Err(e),
                (Err(e), _) => Err(e),
            };
        }
        r
    }

    /// `install_context_unmask_dependencies()`: remove the masks that
    /// disabling put over what the vendor enabled.
    // port: src/shared/install.c install_context_unmask_dependencies tested=install_differential
    fn unmask_dependencies(&self, config_path: &[u8], changes: &mut Vec<Change>) -> Result<(), i32> {
        if !self.infos.iter().any(|info| info.processed) {
            return Ok(());
        }
        let symlinks = dependency_symlinks_list_following(config_path, self.root())?;
        let mut ret = Ok(());
        for info in self.infos.iter().filter(|info| info.processed && info.mode == Some(InstallMode::Regular)) {
            for symlink in &symlinks {
                let (start, len) = path::extract_filename(symlink)?;
                let entry = symlink.get(start..start + len).unwrap_or_default();
                if !dependency_name_matches(&info.name, entry) {
                    continue;
                }
                // A mask in a directory [Install] does not name is the
                // administrator's and stays.
                let dir_path = path::extract_directory(symlink)?;
                let (start, len) = path::extract_filename(&dir_path)?;
                let dir = dir_path.get(start..start + len).unwrap_or_default();
                if !self.dependency_is_enablement(info, dir, entry) {
                    continue;
                }
                if !self.paths.path_is_mask(symlink)? {
                    continue;
                }
                let resolved = match chase(symlink, self.root(), ChaseFlags { nofollow: true, nonexistent: false }) {
                    Ok(p) => p,
                    Err(e) if errno(&e) == ENOENT => continue,
                    Err(e) => return Err(errno(&e)),
                };
                match fs::remove_file(to_path(&resolved)) {
                    Ok(()) => {}
                    Err(e) if errno(&e) == ENOENT => {}
                    Err(e) => {
                        gather(&mut ret, Err(failure(changes, errno(&e), &resolved, None)));
                        continue;
                    }
                }
                if path::startswith(&resolved, config_path).is_some() {
                    rmdir_parents(&resolved, config_path);
                }
                change(changes, ChangeKind::UnmaskDependency, &resolved, None);
            }
        }
        ret
    }
}

// port: src/shared/install.c do_unit_file_enable tested=install_differential
fn do_enable(
    paths: &InstallPaths,
    flags: Flags,
    names_or_paths: &[Vec<u8>],
    getenv: Getenv,
    changes: &mut Vec<Change>,
    warnings: &mut Warnings,
) -> Result<bool, i32> {
    let config_path = paths.config_path(flags)?;
    let mut ctx = Context { paths, getenv, infos: Vec::new() };
    let search = Search { load: true, follow_config_symlinks: true, dropin: false };
    for name in names_or_paths {
        ctx.discover_and_check(name, search, changes, warnings)?;
    }
    // The number of symlinks that were to be made, not of those made:
    // whether the units had anything to install at all.
    let n = ctx.apply(config_path, flags.force, Search { load: true, follow_config_symlinks: false, dropin: false }, changes, warnings)?;
    ctx.unmask_dependencies(config_path, changes)?;
    Ok(n > 0)
}

/// `unit_file_enable()`: make the symlinks the `[Install]` sections of
/// these units ask for, of the units their `Also=` names too. A unit may
/// be given as the absolute path of its file below the root directory.
/// False when no unit asked for anything; `systemctl` then explains what
/// that means.
// port: src/shared/install.c unit_file_enable partial
pub fn enable(
    paths: &InstallPaths,
    flags: Flags,
    names_or_paths: &[Vec<u8>],
    getenv: Getenv,
    changes: &mut Vec<Change>,
    warnings: &mut Warnings,
) -> Result<bool, i32> {
    do_enable(paths, flags, names_or_paths, getenv, changes, warnings)
}

/// `unit_file_reenable()`: disable, then enable from the unit file each
/// name leads to now, so that a linked unit file is linked again.
// port: src/shared/install.c unit_file_reenable partial
// port: src/shared/install.c normalize_linked_files tested=install_differential
pub fn reenable(
    paths: &InstallPaths,
    flags: Flags,
    names_or_paths: &[Vec<u8>],
    getenv: Getenv,
    changes: &mut Vec<Change>,
    warnings: &mut Warnings,
) -> Result<bool, i32> {
    let mut names = Vec::new();
    let mut files = Vec::new();
    for a in names_or_paths {
        let (start, len) = path::extract_filename(a)?;
        if a.last() == Some(&b'/') {
            return Err(EISDIR);
        }
        let n = a.get(start..start + len).unwrap_or_default().to_vec();
        let is_path = a.contains(&b'/');
        let mut file = None;
        if !is_path && !resolve::parse(a).is_some_and(|p| p.is_instance()) {
            let mut ctx = Context { paths, getenv, infos: Vec::new() };
            let search = Search { load: true, follow_config_symlinks: true, dropin: false };
            if let Ok(i) = ctx.discover(&n, search, warnings) {
                // With a root directory the path below it; without one
                // the name is kept.
                if let (Some(root), Some(path)) = (paths.root(), ctx.infos.get(i).and_then(|info| info.path.as_deref())) {
                    file = path.strip_prefix(root).map(<[u8]>::to_vec);
                }
            }
        }
        names.push(n);
        files.push(file.unwrap_or_else(|| a.clone()));
    }
    disable(paths, flags, &names, getenv, changes, warnings)?;
    do_enable(paths, flags, &files, getenv, changes, warnings)
}

// ---------------------------------------------------------------------------
// add-wants, add-requires, set-default, get-default
// ---------------------------------------------------------------------------

/// The dependency `add_dependency()` adds.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Dependency {
    Wants,
    Requires,
    Upholds,
}

/// `unit_file_add_dependency()`: make `target` want, require or uphold
/// these units, with a symlink in its dependency directory, whatever
/// their `[Install]` sections say.
// port: src/shared/install.c unit_file_add_dependency partial
// The install inputs plus both output sinks (changes and warnings) make
// one argument over clippy's default; the shape mirrors the other verbs.
#[allow(clippy::too_many_arguments)]
pub fn add_dependency(
    paths: &InstallPaths,
    flags: Flags,
    names: &[Vec<u8>],
    target: &[u8],
    dependency: Dependency,
    getenv: Getenv,
    changes: &mut Vec<Change>,
    warnings: &mut Warnings,
) -> Result<(), i32> {
    if resolve::parse(target).is_none() {
        return Err(failure(changes, EUCLEAN, target, None));
    }
    let config_path = paths.config_path(flags)?;
    let mut ctx = Context { paths, getenv, infos: Vec::new() };
    // Nothing is read from the unit files.
    let search = Search { load: false, follow_config_symlinks: true, dropin: false };
    let t = ctx.discover_and_check(target, search, changes, warnings)?;
    let target_name = ctx.infos.get(t).map(|info| info.name.clone()).ok_or(EINVAL)?;
    for name in names {
        let i = ctx.discover_and_check(name, search, changes, warnings)?;
        let info = ctx.infos.get_mut(i).ok_or(EINVAL)?;
        let list = match dependency {
            Dependency::Wants => &mut info.wanted_by,
            Dependency::Requires => &mut info.required_by,
            Dependency::Upholds => &mut info.upheld_by,
        };
        *list = vec![target_name.clone()];
    }
    ctx.apply(config_path, flags.force, search, changes, warnings).map(|_| ())
}

/// `SPECIAL_DEFAULT_TARGET`
const DEFAULT_TARGET: &[u8] = b"default.target";

/// `unit_file_set_default()`: make `default.target` in the configuration
/// directory a symlink to this target.
// port: src/shared/install.c unit_file_set_default partial
pub fn set_default(paths: &InstallPaths, flags: Flags, name: &[u8], getenv: Getenv, changes: &mut Vec<Change>, warnings: &mut Warnings) -> Result<(), i32> {
    if resolve::parse(name).is_none() || !name.ends_with(b".target") || name == DEFAULT_TARGET {
        return Err(EINVAL);
    }
    let mut ctx = Context { paths, getenv, infos: Vec::new() };
    let i = ctx.discover_and_check(name, Search { load: false, follow_config_symlinks: false, dropin: false }, changes, warnings)?;
    let path = ctx.infos.get(i).and_then(|info| info.path.clone()).ok_or(EINVAL)?;
    // In the persistent directory, with --runtime too.
    let persistent = paths.config_path(Flags { runtime: false, ..flags })?;
    paths.create_symlink(&path, &join(persistent, DEFAULT_TARGET), flags.force, changes)
}

/// `unit_file_get_default()`: the name of the unit `default.target` leads
/// to.
// port: src/shared/install.c unit_file_get_default tested=install_differential
pub fn get_default(paths: &InstallPaths, getenv: Getenv, warnings: &mut Warnings) -> Result<Vec<u8>, i32> {
    let mut ctx = Context { paths, getenv, infos: Vec::new() };
    // `get-default` reads no `[Install]` section, so no config-parse
    // diagnostic arises, but following `default.target` can still log a
    // symlink-resolution warning (#421).
    let i = ctx.discover(DEFAULT_TARGET, Search { load: false, follow_config_symlinks: true, dropin: false }, warnings)?;
    ctx.infos.get(i).map(|info| info.name.clone()).ok_or(EINVAL)
}

// ---------------------------------------------------------------------------
// revert
// ---------------------------------------------------------------------------

impl InstallPaths {
    // port: src/shared/install.c path_is_control tested=install_differential
    fn is_control(&self, path: &[u8]) -> Result<bool, i32> {
        let parent = InstallPaths::parent(path)?;
        Ok(self.control.iter().any(|c| path::equal(&parent, c)))
    }

    /// Whether a unit file here is what the vendor or a generator
    /// supplies, and so what a unit is reverted to.
    // port: src/shared/install.c path_is_vendor_or_generator tested=install_differential
    fn is_vendor_or_generator(&self, path: &[u8]) -> Result<bool, i32> {
        if install_rules::skip_root(self.root(), path).is_none() {
            return Ok(false);
        }
        if self.is_vendor(path) {
            return Ok(true);
        }
        self.is_generator(path)
    }

    /// Whether a drop-in directory here is one that reverting removes: the
    /// administrator's, one made by `systemctl set-property`, or a
    /// transient unit's.
    // port: src/shared/install.c path_shall_revert tested=install_differential
    fn shall_revert(&self, path: &[u8]) -> Result<bool, i32> {
        Ok(self.is_config(path, true)? || self.is_control(path)? || self.is_transient(path)?)
    }
}

/// `unit_file_revert()`: put these units back to what the vendor
/// supplies. Their drop-in directories in the configuration, control and
/// transient directories go, and where a unit file of the vendor or of a
/// generator exists, so does what stands for the unit in the configuration
/// directories.
// port: src/shared/install.c unit_file_revert tested=install_differential
// port: src/basic/fs-util.c get_files_in_directory partial
pub fn revert(paths: &InstallPaths, names: &[Vec<u8>], changes: &mut Vec<Change>, warnings: &mut Warnings) -> Result<(), i32> {
    let mut todo: Vec<Vec<u8>> = Vec::new();
    for name in names {
        if resolve::parse(name).is_none() {
            return Err(EINVAL);
        }
        let mut has_vendor = false;
        for dir in &paths.lookup.search_path {
            let path = join(dir, name);
            match fs::symlink_metadata(to_path(&path)) {
                Err(e) if errno(&e) == ENOENT => {}
                Err(e) => return Err(failure(changes, errno(&e), &path, None)),
                Ok(m) if m.is_file() => match paths.is_vendor_or_generator(&path) {
                    Err(e) => return Err(failure(changes, e, &path, None)),
                    Ok(true) => has_vendor = true,
                    Ok(false) => {}
                },
                Ok(_) => {}
            }
            let dropin = [path.as_slice(), b".d"].concat();
            match fs::symlink_metadata(to_path(&dropin)) {
                Err(e) if errno(&e) == ENOENT => {}
                Err(e) => return Err(failure(changes, errno(&e), &dropin, None)),
                Ok(m) if m.is_dir() => match paths.shall_revert(&dropin) {
                    Err(e) => return Err(failure(changes, e, &dropin, None)),
                    Ok(true) => todo.push(dropin),
                    Ok(false) => {}
                },
                Ok(_) => {}
            }
        }
        // Without a unit file to fall back on, the administrator's is
        // the unit and stays.
        if !has_vendor {
            continue;
        }
        for dir in &paths.lookup.search_path {
            let path = join(dir, name);
            match fs::symlink_metadata(to_path(&path)) {
                Err(e) if errno(&e) == ENOENT => {}
                Err(e) => return Err(failure(changes, errno(&e), &path, None)),
                Ok(m) if m.is_file() || m.file_type().is_symlink() => match paths.is_config(&path, true) {
                    Err(e) => return Err(failure(changes, e, &path, None)),
                    Ok(true) => todo.push(path),
                    Ok(false) => {}
                },
                Ok(_) => {}
            }
        }
    }
    // strv_uniq()
    let mut unique: Vec<Vec<u8>> = Vec::new();
    for t in todo {
        if !unique.contains(&t) {
            unique.push(t);
        }
    }
    let mut marked = PathSet::default();
    let mut r = Ok(());
    for item in &unique {
        // get_files_in_directory(): nothing for what is no directory, or
        // cannot be listed to its end.
        let files: Vec<Vec<u8>> = match DirFd::open(to_path(item)).map(|fd| fd.list()) {
            Ok((entries, Ok(()))) => entries
                .into_iter()
                .filter(|(_, t)| t.is_file() || t.is_symlink())
                .map(|(name, _)| name.into_vec())
                .filter(|name| !path::hidden_or_backup_file(name))
                .collect(),
            _ => Vec::new(),
        };
        if let Err(e) = remove_tree(item, warnings) {
            if e != ENOENT && r.is_ok() {
                r = Err(e);
                continue;
            }
        }
        for file in &files {
            change(changes, ChangeKind::Unlink, &join(item, file), None);
        }
        change(changes, ChangeKind::Unlink, item, None);
        marked.mark(paths.below_root(item));
    }
    for config_path in [&paths.runtime_config, &paths.persistent_config] {
        let q = paths.remove_marked(&mut marked, config_path, false, changes);
        if r.is_ok() {
            r = q;
        }
    }
    r
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]
mod tests {
    use super::*;

    const EMFILE: i32 = 24;

    /// A directory for one test, removed with it.
    struct Scratch(PathBuf);

    impl Scratch {
        fn new(tag: &str) -> Scratch {
            let dir = std::env::temp_dir().join(format!("sdox-{}-install-{tag}", std::process::id()));
            let _ = fs::remove_dir_all(&dir);
            fs::create_dir_all(&dir).unwrap();
            Scratch(dir)
        }

        fn at(&self, name: &str) -> Vec<u8> {
            self.0.join(name).into_os_string().into_vec()
        }
    }

    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn mode(path: &[u8]) -> u32 {
        fs::symlink_metadata(to_path(path)).unwrap().permissions().mode() & 0o7777
    }

    #[test]
    fn parents_are_made_with_mode_0755() {
        let s = Scratch::new("mkdir");
        let old = s.at("old");
        fs::create_dir(to_path(&old)).unwrap();
        // What is there keeps its mode. The bit for the group is one that a
        // new directory below it inherits, unlike its mode.
        fs::set_permissions(to_path(&old), fs::Permissions::from_mode(0o2700)).unwrap();
        assert_eq!(mkdir_parents(&s.at("old/a/b/file")), Ok(()));
        assert_eq!((mode(&old), mode(&s.at("old/a")), mode(&s.at("old/a/b"))), (0o2700, 0o755, 0o755));
        assert!(fs::symlink_metadata(to_path(&s.at("old/a/b/file"))).is_err());

        fs::write(to_path(&s.at("plain")), "").unwrap();
        assert_eq!(mkdir_parents(&s.at("plain/file")), Err(ENOTDIR));
        assert_eq!(mkdir_parents(&s.at("plain/a/file")), Err(ENOTDIR));
        assert_eq!(mkdir_parents(&s.at("new/../a/file")), Err(ENOTDIR));
        assert_eq!(mkdir_parents(b"/file"), Ok(()));
        // Through a symlink to a directory, and not in place of one that
        // leads nowhere.
        std::os::unix::fs::symlink("old", to_path(&s.at("link"))).unwrap();
        assert_eq!(mkdir_parents(&s.at("link/c/file")), Ok(()));
        assert_eq!(mode(&s.at("old/c")), 0o755);
        std::os::unix::fs::symlink("missing", to_path(&s.at("dangling"))).unwrap();
        assert_eq!(mkdir_parents(&s.at("dangling/file")), Ok(()));
        assert!(fs::symlink_metadata(to_path(&s.at("missing"))).is_err());
    }

    #[test]
    fn empty_directories_go_up_to_a_given_one() {
        let s = Scratch::new("rmdir");
        fs::create_dir_all(to_path(&s.at("a/b/c"))).unwrap();
        let is_there = |name: &str| to_path(&s.at(name)).exists();
        for (path, stop) in [("a/../a/b/c/file", "a"), ("a/b/c/file", "a/../a")] {
            rmdir_parents(&s.at(path), &s.at(stop));
            assert!(is_there("a/b/c"), "{path} up to {stop}");
        }
        rmdir_parents(&s.at("a/b/c/file"), &s.at("a"));
        assert!(is_there("a") && !is_there("a/b"));
    }

    /// The dependency directory is replaced by a symlink to a directory
    /// outside of the root directory after it was opened: what is removed
    /// is in the directory that was there before.
    #[test]
    fn removes_from_the_directory_it_opened() {
        let s = Scratch::new("swap");
        let etc = s.at("root/etc/systemd/system");
        let wants = join(&etc, b"d.target.wants");
        for dir in [&wants, &s.at("outside")] {
            fs::create_dir_all(to_path(dir)).unwrap();
            std::os::unix::fs::symlink("../a.service", to_path(&join(dir, b"a.service"))).unwrap();
        }
        let root = s.0.join("root");
        let input = LookupPaths::input_with(Scope::System, Some(&root), |_| None).unwrap();
        let paths = InstallPaths::new(&input).unwrap();
        let mut marked = PathSet::default();
        marked.mark(b"a.service");

        let fd = DirFd::open_nofollow(to_path(&wants)).unwrap();
        fs::rename(to_path(&wants), to_path(&join(&etc, b"moved"))).unwrap();
        std::os::unix::fs::symlink(s.0.join("outside"), to_path(&wants)).unwrap();
        let (mut restart, mut changes) = (false, Vec::new());
        let r = paths.remove_marked_in(&mut marked, (&fd, &wants), &etc, false, &mut restart, &mut changes);
        assert_eq!((r, changes.len()), (Ok(()), 1));
        let is_there = |path: &[u8]| fs::symlink_metadata(to_path(path)).is_ok();
        assert!(is_there(&s.at("outside/a.service")));
        assert!(!is_there(&join(&etc, b"moved/a.service")));
        // And from the start a symlink there is not gone through.
        let mut changes = Vec::new();
        assert_eq!(paths.remove_marked(&mut marked, &etc, false, &mut changes), Ok(()));
        assert!(changes.is_empty() && is_there(&s.at("outside/a.service")));
    }

    /// Directories that are nested deeper than files may be open, or than
    /// one call for each would leave of the stack.
    #[test]
    fn removes_from_directories_however_deep() {
        // A path of 6000 bytes, more than PATH_MAX. Under AppArmor, as in a
        // container, no directory can be made at one of more than 8192.
        const DEPTH: usize = 3000;
        let s = Scratch::new("deep");
        let etc = s.at("root/etc/systemd/system");
        fs::create_dir_all(to_path(&etc)).unwrap();
        // The path is longer than a path may be: each is made in the last.
        let mut fd = DirFd::open(to_path(&etc)).unwrap();
        for depth in 0..DEPTH {
            if depth == 10 {
                std::os::unix::fs::symlink("/a.service", fd.entry("a.service".as_ref())).unwrap();
            }
            let sub = fd.entry("d".as_ref());
            fs::create_dir(&sub).unwrap();
            fd = DirFd::open_nofollow(&sub).unwrap();
        }
        let input = LookupPaths::input_with(Scope::System, Some(&s.0.join("root")), |_| None).unwrap();
        let paths = InstallPaths::new(&input).unwrap();
        let etc = etc.clone();
        let run = move || {
            let (mut marked, mut changes) = (PathSet::default(), Vec::new());
            marked.mark(b"a.service");
            (paths.remove_marked(&mut marked, &etc, false, &mut changes), changes.len())
        };
        let (result, changes) = std::thread::Builder::new().stack_size(256 << 10).spawn(run).unwrap().join().unwrap();
        // Which of the two is up to the limit this runs with.
        assert!(matches!(result, Ok(()) | Err(EMFILE)), "{result:?}");
        assert_eq!(changes, 1);
        assert!(std::process::Command::new("rm").arg("-rf").arg(&s.0).status().unwrap().success());
    }

    #[test]
    fn a_symlink_is_replaced_under_a_name_that_fits() {
        let s = Scratch::new("atomic");
        let long = "n".repeat(247) + ".service";
        for name in ["a.service", long.as_str()] {
            let path = s.at(name);
            std::os::unix::fs::symlink("/old", to_path(&path)).unwrap();
            assert_eq!(symlink_atomic(b"/dev/null", &path), Ok(()));
            assert_eq!(fs::read_link(to_path(&path)).unwrap().as_os_str().as_bytes(), b"/dev/null");
        }
        assert_eq!(fs::read_dir(&s.0).unwrap().count(), 2);
        // Where the rename fails nothing is left behind.
        fs::create_dir(to_path(&s.at("dir"))).unwrap();
        assert_eq!(symlink_atomic(b"/dev/null", &s.at("dir")), Err(EISDIR));
        assert_eq!(fs::read_dir(&s.0).unwrap().count(), 3);
        assert_eq!(symlink_atomic(b"/dev/null", &s.at("dir/..")), Err(EINVAL));
    }

    #[test]
    fn temporary_names() {
        let name = install_rules::temporary_name(b"waldo", 0xbaa2_a261_1159_84a9);
        assert_eq!(name, b".#waldobaa2a261115984a9");
        assert_eq!(install_rules::temporary_name(b"", 0), b".#0000000000000000");
        for len in [236, 237, 238, 255] {
            let name = install_rules::temporary_name(&vec![b'x'; len], 1);
            assert_eq!(name.len(), (len + 18).min(255));
            assert!(name.ends_with(b"x0000000000000001"));
        }
        assert_ne!(random_u64(), random_u64());
    }
}
