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
//! Not here yet: the user manager's own directories (a root directory
//! cannot be combined with them, and `is-enabled` asks the running
//! manager otherwise), the security labels upstream gives what it makes,
//! and preset.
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
use crate::lexer::{lex, Sections};
use crate::lookup::{chase, conf_files, list, null_or_empty, to_path, ChaseFlags, LookupError, LookupPaths};
use crate::name;
use crate::path;
use crate::resolve::{self, PathError, PathInput, Scope};
use crate::rm_rf::remove_tree;
use crate::specifier::{self, PrintfError, Table};
use crate::words::{extract_first_word, ExtractFlags, WHITESPACE};
use sd_verified::ascii::strip;
use sd_verified::fnmatch::fnmatch;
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
const EOPNOTSUPP: i32 = 95;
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
/// `install.c` reads it. All of them start with the root directory.
#[derive(Debug, Clone)]
pub struct InstallPaths {
    pub scope: Scope,
    pub lookup: LookupPaths,
    persistent_config: Vec<u8>,
    runtime_config: Vec<u8>,
    /// `generator`, `generator_early`, `generator_late`
    generator: Vec<Vec<u8>>,
    transient: Option<Vec<u8>>,
    /// `persistent_control`, `runtime_control`
    control: Vec<Vec<u8>>,
    vendor_config: Vec<u8>,
}

impl InstallPaths {
    /// `lookup_paths_init()` for the system manager or for the units of
    /// all users (`--global`). `EOPNOTSUPP` for one user's manager.
    // port: src/libsystemd/sd-path/path-lookup.c acquire_lookup_dirs partial
    // port: src/libsystemd/sd-path/path-lookup.c acquire_generator_dirs partial
    // port: src/libsystemd/sd-path/path-lookup.c acquire_transient_dir partial
    pub fn new(input: &PathInput) -> Result<InstallPaths, i32> {
        let lookup = LookupPaths::new(input).map_err(|e| match e {
            LookupError::Path(PathError::NoCwd(e)) => e,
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
            Scope::User => Err(EOPNOTSUPP),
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

    /// The unit directories below `/usr/local`, which hold what the
    /// administrator, not the vendor, supplies.
    // port: src/shared/install.c path_is_usr_local tested=install_differential
    fn is_usr_local(&self, path: &[u8]) -> bool {
        install_rules::skip_root(self.root(), path)
            .and_then(|at| path.get(at..))
            .is_some_and(|rest| path::startswith(rest, b"/usr/local").is_some())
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
    /// gives for the file `entry` in the `suffix` directories of `unit`,
    /// together with the search directory (`ret_lookup_path`) the winning
    /// drop-in directory sits in — the unresolved one, so that resolving a
    /// directory symlink does not turn an administrator entry into a vendor
    /// entry.
    // port: src/shared/dropin.c unit_file_find_dropin_entry tested=install_differential
    fn find_dropin_entry(&self, search_path: &Vec<Vec<u8>>, suffix: &[u8], unit: &[u8], entry: &[u8]) -> Option<(Vec<u8>, Vec<u8>)> {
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
            let lookup_dir = path::extract_directory(&dir).ok()?;
            return Some((result, lookup_dir));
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
            let Some((winner, _)) = self.find_dropin_entry(search_path, suffix, unit, name) else {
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
    fn load(&mut self, i: usize, path: &[u8], flags: Search) -> Result<(), i32> {
        let name = self.infos.get(i).map(|info| info.name.clone()).ok_or(EINVAL)?;
        let parts = resolve::parse(&name).ok_or(EINVAL)?;
        let meta = if !flags.dropin {
            if parts.at.is_some() && !resolve::may_template(parts.ty) {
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
                    // "Alias= is not allowed for ... units, ignoring."
                    if resolve::may_alias(parts.ty) {
                        if let Some(info) = self.infos.get_mut(i) {
                            Context::strv(&mut info.aliases, value);
                        }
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
                    // Quietly nothing for an instance, which may be using
                    // a template's unit file; a warning for a plain unit.
                    if parts.at.is_none() || parts.is_instance() {
                        continue;
                    }
                    let current = self.infos.get(i).and_then(|info| info.default_instance.clone());
                    let printed = self.name_printf(&name, current.as_deref(), value)?;
                    let printed = Some(printed).filter(|p| !p.is_empty());
                    if printed.as_ref().is_some_and(|p| !name::instance_is_valid_bytes(p)) {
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
                        let printed = self.name_printf(&name, current.as_deref(), &word)?;
                        self.add(Some(&printed), None, true)?;
                        if let Some(info) = self.infos.get_mut(i) {
                            info.also.push(printed);
                        }
                    }
                }
                // "Unknown key ..., ignoring."
                _ => {}
            }
        }
        if lexed.fatal.is_some() {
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
    fn load_or_readlink(&mut self, i: usize, path: &[u8], flags: Search) -> Result<(), i32> {
        match self.load(i, path, flags) {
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
        let simplified = chase(&target, root, ChaseFlags { nofollow: true, nonexistent: true }).map_err(|e| errno(&e))?;
        let inside = self.paths.lookup.search_path.iter().any(|d| path::startswith(&simplified, d).is_some());
        if inside {
            let (s, l) = path::extract_filename(&simplified)?;
            resolve::validate_alias_errno(filename, simplified.get(s..s + l).unwrap_or_default())?;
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
    fn search(&mut self, i: usize, flags: Search) -> Result<(), i32> {
        let Some(info) = self.infos.get(i) else {
            return Err(EINVAL);
        };
        if info.mode.is_some() {
            return Ok(());
        }
        if let Some(path) = info.path.clone() {
            return self.load_or_readlink(i, &path, flags);
        }
        let name = info.name.clone();
        let template =
            if resolve::parse(&name).is_some_and(|p| p.is_instance()) { name::template_bytes(&name).ok() } else { None };

        let mut found = false;
        for candidate in std::iter::once(&name).chain(template.as_ref()) {
            for dir in &self.paths.lookup.search_path.clone() {
                let path = join(dir, candidate);
                match self.load_or_readlink(i, &path, flags) {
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
            self.load_or_readlink(i, &file, Search { dropin: true, ..flags })?;
        }
        Ok(())
    }

    /// `install_info_follow()`: go on with the target of the symlink that
    /// entry `i` is, under the same name.
    // port: src/shared/install.c install_info_follow tested=install_differential
    fn follow(&mut self, i: usize, flags: Search, ignore_different_name: bool) -> Result<(), i32> {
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
        self.load_or_readlink(i, &target, flags)
    }

    /// `install_info_traverse()`: find the unit file of entry `start` and
    /// follow symlinks from it, to another name if they lead to one. The
    /// entry that is a unit file or a mask.
    // port: src/shared/install.c install_info_traverse tested=install_differential
    fn traverse(&mut self, start: usize, flags: Search) -> Result<usize, i32> {
        self.search(start, flags)?;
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
            match self.follow(i, flags, linked) {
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
                        self.follow(i, flags, true)?;
                        continue;
                    }
                    instantiated
                }
                _ => target_name.to_vec(),
            };
            i = self.add(Some(&next), None, false)?;
            match self.search(i, flags) {
                Err(ENOENT) => return Err(ENOLINK),
                other => other?,
            }
        }
    }

    /// `install_info_discover()` for a unit name.
    // port: src/shared/install.c install_info_discover partial
    // port: src/shared/install.c install_info_add_auto partial
    fn discover(&mut self, name: &[u8], flags: Search) -> Result<usize, i32> {
        let i = self.add(Some(name), None, false)?;
        self.traverse(i, flags)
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
    if resolve::parse(name).is_none() {
        return Err(EINVAL);
    }
    let mut ctx = Context { paths, getenv, infos: Vec::new() };
    let i = ctx.discover(name, Search { load: true, follow_config_symlinks: true, dropin: false })?;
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
    /// `UNIT_FILE_VENDOR`: act on the vendor directories below `/usr`
    /// rather than the administrator's below `/etc` or `/run`.
    pub vendor: bool,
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
    /// The name of this directory when it is a `.wants`/`.requires`/
    /// `.upholds` dependency directory, else `None`: `dependency_dir` in
    /// `remove_marked_symlinks_fd`, read only for a `--vendor` removal.
    dependency_dir: Option<Vec<u8>>,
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
    fn list(fd: Option<DirFd>, given: &DirFd, path: Vec<u8>, dependency_dir: Option<Vec<u8>>) -> OpenDir {
        let (entries, end) = fd.as_ref().unwrap_or(given).list();
        OpenDir { fd, path, dependency_dir, entries: entries.into_iter(), end, result: Ok(()) }
    }
}

/// What an error of one symlink ends.
enum Stop {
    /// The work on that symlink.
    Entry(i32),
    /// The work on the directory it is in.
    Directory(i32),
}

/// `VendorSymlinks`: when a preset or a disable acts on the vendor
/// directories below `/usr` (`--vendor`), which of the symlinks there
/// enabling the unit would make again, so that only those are removed.
/// Compatibility symlinks the vendor installed without an `[Install]` rule
/// (`default.target` and the like) are kept. Empty, and unused, for any
/// other configuration directory.
struct VendorSymlinks<'a> {
    /// A separate load context, so that `Also=` units are not pulled into
    /// the removal set.
    loaded: Context<'a>,
    /// The units in the removal set, by name, with their `[Install]` rules.
    units: Vec<(Vec<u8>, InstallInfo)>,
    /// The names a removed top-level symlink must have: the unit's own name
    /// and its resolved aliases. Not collected while applying a preset.
    own_names: PathSet,
}

impl<'a> VendorSymlinks<'a> {
    fn new(paths: &'a InstallPaths, getenv: Getenv<'a>) -> VendorSymlinks<'a> {
        VendorSymlinks { loaded: Context { paths, getenv, infos: Vec::new() }, units: Vec::new(), own_names: PathSet::default() }
    }

    /// `install_info_collect_vendor_symlinks()`: record what the removal set
    /// unit `info` owns in the vendor directories. When `applying_preset`,
    /// only the unit is recorded (its `units` entry), not its own names: a
    /// preset leaves alias symlinks in place.
    // port: src/shared/install.c install_info_collect_vendor_symlinks tested=install_differential
    fn collect(&mut self, info: &InstallInfo, applying_preset: bool) -> Result<(), i32> {
        // Without an [Install] section the unit's rules are loaded afresh in
        // a context of their own; on failure the name keeps all its symlinks.
        let loaded = if info.has_rules() {
            info.clone()
        } else {
            let search = Search { load: true, follow_config_symlinks: true, dropin: false };
            match self.loaded.discover(&info.name, search) {
                Ok(idx) => self.loaded.infos.get(idx).cloned().unwrap_or_else(|| info.clone()),
                Err(_) => info.clone(),
            }
        };
        if !self.units.iter().any(|(n, _)| n == &info.name) {
            self.units.push((info.name.clone(), loaded.clone()));
        }
        if applying_preset {
            return Ok(());
        }
        if let Some(path) = &loaded.path {
            if !self.loaded.paths.in_search_path(path)? {
                self.own_names.mark(&loaded.name);
            }
        }
        for alias in &loaded.aliases {
            // A name whose specifiers will not resolve is not recorded, so
            // its symlink stays.
            if let Ok(dst) = self.loaded.name_printf(&loaded.name, loaded.default_instance.as_deref(), alias) {
                self.own_names.mark(&dst);
            }
        }
        Ok(())
    }

    /// `vendor_symlinks_find_unit()`: the removal-set unit a symlink named
    /// `name` (template `template`, target `dest_name`) belongs to.
    // port: src/shared/install.c vendor_symlinks_find_unit tested=install_differential
    fn find_unit(&self, name: &[u8], template: Option<&[u8]>, dest_name: Option<&[u8]>) -> Option<&InstallInfo> {
        let get = |key: &[u8]| self.units.iter().find(|(n, _)| n == key).map(|(_, i)| i);
        get(name).or_else(|| template.and_then(get)).or_else(|| dest_name.and_then(get))
    }
}

impl InstallPaths {
    /// The directory a change goes to: `/etc/systemd/system` and the like,
    /// or with `runtime` its counterpart below `/run`. Ignores `vendor`;
    /// callers that honour `--vendor` go through [`config_path_from_flags`].
    fn config_path(&self, flags: Flags) -> &[u8] {
        if flags.runtime {
            &self.runtime_config
        } else {
            &self.persistent_config
        }
    }

    /// `config_path_from_flags()`: the directory a change goes to, honouring
    /// `--vendor`. With it, the vendor directory below `/usr`, resolved
    /// through the root directory as upstream resolves it so the paths it
    /// reports match; without it, `/etc` or, with `runtime`, `/run`.
    // port: src/shared/install.c config_path_from_flags tested=install_differential
    fn config_path_from_flags(&self, flags: Flags) -> Result<Vec<u8>, i32> {
        if flags.vendor {
            if self.vendor_config.is_empty() {
                return Err(EOPNOTSUPP);
            }
            return match self.root() {
                Some(root) => chase(&self.vendor_config, Some(root), ChaseFlags { nofollow: false, nonexistent: true })
                    .map_err(|e| errno(&e)),
                None => Ok(self.vendor_config.clone()),
            };
        }
        let p = self.config_path(flags);
        if p.is_empty() {
            return Err(ENXIO);
        }
        Ok(p.to_vec())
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
    #[allow(clippy::too_many_arguments)]
    fn remove_marked_in(
        &self,
        marked: &mut PathSet,
        (fd, dir): (&DirFd, &[u8]),
        config_path: &[u8],
        vendor: Option<&VendorSymlinks>,
        dry_run: bool,
        restart: &mut bool,
        changes: &mut Vec<Change>,
    ) -> Result<(), i32> {
        let mut above: Vec<OpenDir> = Vec::new();
        let mut current = OpenDir::list(None, fd, dir.to_vec(), None);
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
                        let dep = install_rules::dependency_dir_suffix(&entry).map(|_| entry.clone());
                        let sub = OpenDir::list(Some(sub), fd, join(&current.path, &entry), dep);
                        above.push(std::mem::replace(&mut current, sub));
                    }
                    // Gone, or something else by now.
                    Err(ENOENT | ENOTDIR | ELOOP) => {}
                    Err(e) => gather(&mut current.result, Err(e)),
                }
            } else if vendor.is_some()
                && current.dependency_dir.is_none()
                && path::equal(&current.path, config_path)
                && file_type.is_symlink()
                && install_rules::dependency_dir_suffix(&entry).is_some()
            {
                // A dependency directory below the vendor's that is a symlink:
                // it is followed and gone into, so its enablement symlinks can
                // be removed too.
                let p = join(&current.path, &entry);
                match chase(&p, self.root(), ChaseFlags { nofollow: false, nonexistent: false }) {
                    Ok(resolved) => match DirFd::open(to_path(&resolved)) {
                        Ok(sub) => {
                            let sub = OpenDir::list(Some(sub), fd, resolved, Some(entry.clone()));
                            above.push(std::mem::replace(&mut current, sub));
                        }
                        Err(ENOENT | ENOTDIR | ELOOP) => {}
                        Err(e) => gather(&mut current.result, Err(e)),
                    },
                    Err(e) if matches!(errno(&e), ENOENT | ENOTDIR | ELOOP) => {}
                    Err(e) => gather(&mut current.result, Err(errno(&e))),
                }
            } else if file_type.is_symlink() && resolve::parse(&entry).is_some() {
                let p = path::simplify(&join(&current.path, &entry));
                let dep_dir = current.dependency_dir.clone();
                if let Err(stop) = self.remove_marked_symlink(
                    marked,
                    (&by_fd, &p, &entry),
                    config_path,
                    vendor,
                    dep_dir.as_deref(),
                    dry_run,
                    restart,
                    changes,
                ) {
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
    #[allow(clippy::too_many_arguments)]
    fn remove_marked_symlink(
        &self,
        marked: &mut PathSet,
        (by_fd, p, entry): (&Path, &[u8], &[u8]),
        config_path: &[u8],
        vendor: Option<&VendorSymlinks>,
        dependency_dir: Option<&[u8]>,
        dry_run: bool,
        restart: &mut bool,
        changes: &mut Vec<Change>,
    ) -> Result<(), Stop> {
        let template = name::template_bytes(entry).ok();
        let mut dest_name: Option<Vec<u8>> = None;
        let mut found = marked.contains_symlink(entry, template.as_deref(), None, None);
        if !found {
            // Only now is the symlink followed.
            let dest = match chase(p, self.root(), ChaseFlags { nofollow: false, nonexistent: true }) {
                Ok(d) => d,
                Err(e) if errno(&e) == ENOENT => return Ok(()),
                Err(e) => return Err(Stop::Entry(failure(changes, errno(&e), p, None))),
            };
            let (start, len) = path::extract_filename(&dest).map_err(Stop::Directory)?;
            dest_name = dest.get(start..start + len).map(<[u8]>::to_vec);
            found = marked.contains_symlink(entry, template.as_deref(), Some(&dest), dest_name.as_deref());
        }
        // Masks stay: removing one would unmask the unit or enable it.
        if !found || self.path_is_mask(p).map_err(Stop::Directory)? {
            return Ok(());
        }
        // In the vendor directories only the symlinks that enabling would make
        // again are removed: the static dependencies the vendor installed, and
        // the compatibility names enabling never creates, are kept.
        if let Some(v) = vendor {
            match dependency_dir {
                Some(dir) => {
                    if let Some(info) = v.find_unit(entry, template.as_deref(), dest_name.as_deref()) {
                        if !dependency_name_matches(&info.name, entry) {
                            return Ok(());
                        }
                        if !v.loaded.dependency_is_enablement(info, dir, entry) {
                            return Ok(());
                        }
                    }
                }
                None => {
                    if !v.own_names.contains_symlink(entry, template.as_deref(), None, None) {
                        return Ok(());
                    }
                }
            }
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

    /// `remove_marked_symlinks()`: remove the marked symlinks of `config_path`.
    /// `vendor` is consulted only when `config_path` is itself a vendor
    /// directory, as upstream drops it otherwise.
    // port: src/shared/install.c remove_marked_symlinks partial
    fn remove_marked(
        &self,
        marked: &mut PathSet,
        config_path: &[u8],
        vendor: Option<&VendorSymlinks>,
        dry_run: bool,
        changes: &mut Vec<Change>,
    ) -> Result<(), i32> {
        if marked.0.is_empty() {
            return Ok(());
        }
        let vendor = if self.is_vendor(config_path) { vendor } else { None };
        let fd = match DirFd::open(to_path(config_path)) {
            Ok(fd) => fd,
            Err(ENOENT) => return Ok(()),
            Err(e) => return Err(e),
        };
        let mut ret = Ok(());
        loop {
            let mut restart = false;
            let r = self.remove_marked_in(marked, (&fd, config_path), config_path, vendor, dry_run, &mut restart, changes);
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
    let config_path = paths.config_path(flags);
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
pub fn unmask(paths: &InstallPaths, flags: Flags, names: &[Vec<u8>], changes: &mut Vec<Change>) -> Result<(), i32> {
    let config_path = paths.config_path(flags);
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
                .and_then(|i| ctx.search(i, Search { load: false, follow_config_symlinks: false, dropin: false }).map(|()| i));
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
    let r = paths.remove_marked(&mut marked, config_path, None, flags.dry_run, changes);
    gather(&mut ret, r);
    ret
}

/// `unit_file_link()`: make unit files from outside the search path
/// available in it, each by a symlink of its name.
// port: src/shared/install.c unit_file_link tested=install_differential
// port: src/shared/install.c in_search_path tested=install_differential
// port: src/shared/install.c underneath_search_path tested=install_differential
pub fn link(paths: &InstallPaths, flags: Flags, files: &[Vec<u8>], changes: &mut Vec<Change>) -> Result<(), i32> {
    let config_path = paths.config_path(flags);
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
    /// symlinks are to go. When `config_path` is a vendor directory, each
    /// unit found is also recorded in `vendor`, so the removal keeps the
    /// symlinks enabling would not make.
    // port: src/shared/install.c install_context_mark_for_removal partial
    fn mark_for_removal(
        &mut self,
        marked: &mut PathSet,
        mut vendor: Option<&mut VendorSymlinks>,
        config_path: &[u8],
        applying_preset: bool,
        changes: &mut Vec<Change>,
    ) -> Result<(), i32> {
        let collect = self.paths.is_vendor(config_path);
        let flags = Search { load: true, follow_config_symlinks: true, dropin: false };
        while let Some(i) = self.infos.iter().position(|info| !info.processed) {
            if let Some(info) = self.infos.get_mut(i) {
                info.processed = true;
            }
            let r = self.traverse(i, flags);
            let found = r.is_ok();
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
            // Only a unit that was found (`Ok`, regular) is recorded; one
            // that is missing is not, so its leftover symlinks are removed.
            if found && collect {
                if let Some(v) = vendor.as_deref_mut() {
                    v.collect(info, applying_preset)?;
                }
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
) -> Result<bool, i32> {
    let config_path = paths.config_path_from_flags(flags)?;
    let mut ctx = Context { paths, getenv, infos: Vec::new() };
    let search = Search { load: true, follow_config_symlinks: true, dropin: false };
    let mut has_install_info = false;
    for name in names {
        if resolve::parse(name).is_none() {
            return Err(failure(changes, EUCLEAN, name, None));
        }
        let i = ctx.add(Some(name), None, false);
        if let Err(e) = i.and_then(|i| ctx.traverse(i, search)) {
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
    let mut vendor = VendorSymlinks::new(paths, getenv);
    ctx.mark_for_removal(&mut marked, Some(&mut vendor), &config_path, false, changes)?;
    paths.remove_marked(&mut marked, &config_path, Some(&vendor), flags.dry_run, changes)?;
    ctx.mask_dependencies(&config_path, flags.dry_run, changes)?;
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
    fn discover_and_check(&mut self, name_or_path: &[u8], flags: Search, changes: &mut Vec<Change>) -> Result<usize, i32> {
        let added = if name_or_path.first() == Some(&b'/') {
            let full = match self.root() {
                Some(root) => join(root, name_or_path),
                None => name_or_path.to_vec(),
            };
            self.add(None, Some(&full), false)
        } else {
            self.add(Some(name_or_path), None, false)
        };
        let i = match added.and_then(|i| self.traverse(i, flags)) {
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
    ///
    /// `preset` is `UNIT_FILE_APPLYING_PRESET` (which also implies
    /// `UNIT_FILE_IGNORE_AUXILIARY_FAILURE`, since only a preset sets it):
    /// an alias the vendor already provides below the configuration
    /// directory is not written again, and a conflicting alias already in
    /// place (`EEXIST`) does not fail the preset.
    // port: src/shared/install.c install_info_symlink_alias partial
    fn symlink_alias(
        &self,
        info: &InstallInfo,
        config_path: &[u8],
        force: bool,
        preset: bool,
        changes: &mut Vec<Change>,
    ) -> Result<i32, i32> {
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
            // A preset does not re-create an alias the vendor already
            // provides below the configuration directory. The skipped
            // symlink still counts as installation information.
            if preset && self.alias_provided_below(config_path, &dst, info)? {
                take_count(&mut ret, Ok(1));
                continue;
            }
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
            // A conflicting alias (`EEXIST`) does not fail a preset: the
            // change is recorded, but the preset carries on with the rest.
            if preset && q == Err(EEXIST) {
                continue;
            }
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
        preset: bool,
        changes: &mut Vec<Change>,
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
            scratch.search(i, Search { load: false, follow_config_symlinks: true, dropin: false })?;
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
                // A preset passes `UNIT_FILE_IGNORE_AUXILIARY_FAILURE`, so a
                // name that cannot be realized (a template with no instance,
                // say `preset serial-getty@.service`) is skipped quietly
                // rather than reported, unlike `enable`.
                if preset {
                    continue;
                }
                let e = if parts.is_some() {
                    failure(changes, EIDRM, &dst, Some(&n))
                } else {
                    failure(changes, EUCLEAN, &dst, None)
                };
                gather_count(&mut r, Err(e));
                continue;
            }
            let rel = [dst.as_slice(), suffix, n.as_slice()].concat();
            // A preset does not re-create a dependency symlink the vendor
            // already provides below the configuration directory. The
            // skipped symlink still counts as installation information.
            if preset {
                match self.paths.dependency_provided_below(config_path, &rel) {
                    Ok(true) => {
                        take_count(&mut r, Ok(1));
                        continue;
                    }
                    Ok(false) => {}
                    Err(e) => return Err(e),
                }
            }
            let link = join(config_path, &rel);
            let q = self.paths.create_symlink(path, &link, true, changes).map(|()| 1);
            take_count(&mut r, q);
            // unit_file_exists(): only a unit that is not found is told.
            let mut scratch = Context { paths: self.paths, getenv: self.getenv, infos: Vec::new() };
            let found = scratch.discover(&dst, Search { load: false, follow_config_symlinks: false, dropin: false });
            if found == Err(ENOENT) {
                change(changes, ChangeKind::DestinationNotPresent, &dst, Some(path));
            }
        }
        r
    }

    /// `install_info_apply()`: the symlinks that enable one unit. The
    /// number is 0 when its `[Install]` section asks for none.
    // port: src/shared/install.c install_info_apply tested=install_differential
    fn apply_info(
        &self,
        info: &InstallInfo,
        config_path: &[u8],
        force: bool,
        preset: bool,
        changes: &mut Vec<Change>,
    ) -> Result<i32, i32> {
        // Without the unit file linked in, the other symlinks would lead
        // to nothing or to the wrong unit.
        self.symlink_link(info, config_path, force, changes)?;
        let mut r = self.symlink_alias(info, config_path, force, preset, changes);
        for (list, suffix) in [
            (&info.wanted_by, b".wants/".as_slice()),
            (&info.required_by, b".requires/".as_slice()),
            (&info.upheld_by, b".upholds/".as_slice()),
        ] {
            let q = self.symlink_wants(info, config_path, list, suffix, preset, changes);
            take_count(&mut r, q);
        }
        r
    }

    /// `install_context_apply()`: enable the units asked for and the units
    /// their `Also=` names. The number of units that had something to
    /// enable.
    // port: src/shared/install.c install_context_apply tested=install_differential
    fn apply(
        &mut self,
        config_path: &[u8],
        force: bool,
        flags: Search,
        preset: bool,
        changes: &mut Vec<Change>,
    ) -> Result<i32, i32> {
        let mut r: Result<i32, i32> = Ok(0);
        while let Some(i) = self.infos.iter().position(|info| !info.processed) {
            if let Some(info) = self.infos.get_mut(i) {
                info.processed = true;
            }
            let q = self.traverse(i, flags);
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
            let q = self.apply_info(info, config_path, force, preset, changes);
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
) -> Result<bool, i32> {
    let config_path = paths.config_path_from_flags(flags)?;
    let mut ctx = Context { paths, getenv, infos: Vec::new() };
    let search = Search { load: true, follow_config_symlinks: true, dropin: false };
    for name in names_or_paths {
        ctx.discover_and_check(name, search, changes)?;
    }
    // The number of symlinks that were to be made, not of those made:
    // whether the units had anything to install at all.
    let n = ctx.apply(&config_path, flags.force, Search { load: true, follow_config_symlinks: false, dropin: false }, false, changes)?;
    ctx.unmask_dependencies(&config_path, changes)?;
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
) -> Result<bool, i32> {
    do_enable(paths, flags, names_or_paths, getenv, changes)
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
            if let Ok(i) = ctx.discover(&n, search) {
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
    disable(paths, flags, &names, getenv, changes)?;
    do_enable(paths, flags, &files, getenv, changes)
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
pub fn add_dependency(
    paths: &InstallPaths,
    flags: Flags,
    names: &[Vec<u8>],
    target: &[u8],
    dependency: Dependency,
    getenv: Getenv,
    changes: &mut Vec<Change>,
) -> Result<(), i32> {
    if resolve::parse(target).is_none() {
        return Err(failure(changes, EUCLEAN, target, None));
    }
    let config_path = paths.config_path(flags);
    let mut ctx = Context { paths, getenv, infos: Vec::new() };
    // Nothing is read from the unit files.
    let search = Search { load: false, follow_config_symlinks: true, dropin: false };
    let t = ctx.discover_and_check(target, search, changes)?;
    let target_name = ctx.infos.get(t).map(|info| info.name.clone()).ok_or(EINVAL)?;
    for name in names {
        let i = ctx.discover_and_check(name, search, changes)?;
        let info = ctx.infos.get_mut(i).ok_or(EINVAL)?;
        let list = match dependency {
            Dependency::Wants => &mut info.wanted_by,
            Dependency::Requires => &mut info.required_by,
            Dependency::Upholds => &mut info.upheld_by,
        };
        *list = vec![target_name.clone()];
    }
    ctx.apply(config_path, flags.force, search, false, changes).map(|_| ())
}

/// `SPECIAL_DEFAULT_TARGET`
const DEFAULT_TARGET: &[u8] = b"default.target";

/// `unit_file_set_default()`: make `default.target` in the configuration
/// directory a symlink to this target.
// port: src/shared/install.c unit_file_set_default partial
pub fn set_default(paths: &InstallPaths, flags: Flags, name: &[u8], getenv: Getenv, changes: &mut Vec<Change>) -> Result<(), i32> {
    if resolve::parse(name).is_none() || !name.ends_with(b".target") || name == DEFAULT_TARGET {
        return Err(EINVAL);
    }
    let mut ctx = Context { paths, getenv, infos: Vec::new() };
    let i = ctx.discover_and_check(name, Search { load: false, follow_config_symlinks: false, dropin: false }, changes)?;
    let path = ctx.infos.get(i).and_then(|info| info.path.clone()).ok_or(EINVAL)?;
    // In the persistent directory, with --runtime too.
    let persistent = paths.config_path(Flags { runtime: false, ..flags });
    paths.create_symlink(&path, &join(persistent, DEFAULT_TARGET), flags.force, changes)
}

/// `unit_file_get_default()`: the name of the unit `default.target` leads
/// to.
// port: src/shared/install.c unit_file_get_default tested=install_differential
pub fn get_default(paths: &InstallPaths, getenv: Getenv) -> Result<Vec<u8>, i32> {
    let mut ctx = Context { paths, getenv, infos: Vec::new() };
    let i = ctx.discover(DEFAULT_TARGET, Search { load: false, follow_config_symlinks: true, dropin: false })?;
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
pub fn revert(paths: &InstallPaths, names: &[Vec<u8>], changes: &mut Vec<Change>) -> Result<(), i32> {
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
        if let Err(e) = remove_tree(item) {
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
        let q = paths.remove_marked(&mut marked, config_path, None, false, changes);
        if r.is_ok() {
            r = q;
        }
    }
    r
}

// ---------------------------------------------------------------------------
// Preset rules.
//
// A port of systemd v263's unit-file preset logic in `src/shared/install.c`:
// the rule type (`struct UnitFilePresetRule`), the per-line parsing of a
// `.preset` file's contents (the inner loop of `read_presets()`), the
// single-unit policy query (`query_presets()`), the on-disk discovery of
// `.preset` files (`presets_find_config()`), reading and parsing them all
// (`read_presets()`), and the cached single-unit query
// (`unit_file_query_preset()`).
//
// Deferred, the remaining U6 preset work:
//   * The initrd-preset fallback of `presets_find_config()`: upstream chases
//     `/etc/initrd-release` under the root and, when it is there, prefers the
//     `systemd/initrd-preset` directories. System scope always uses the
//     system-preset directories here.
//   * The `LONG_LINE_MAX` line-length cap of `read_stripped_line()`, which
//     `parse_presets()` does not enforce.
//   * `pattern_match_multiple_instances()`: instance-substitution matching
//     (`enable getty@.service tty1 tty2`). The instances are parsed and
//     stored on the rule, but a query matches on the pattern alone with
//     `fnmatch`.
//   * The `preset`/`preset-all` verbs and the `list-unit-files` preset
//     column (`crates/sd-unit/src/main.rs`).
// ---------------------------------------------------------------------------

/// `PresetAction` (`src/shared/install.h`), without the internal
/// `PRESET_UNKNOWN` state: a query that matches no rule returns `Enable`,
/// the documented default.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PresetAction {
    /// `PRESET_ENABLE`.
    Enable,
    /// `PRESET_DISABLE`.
    Disable,
    /// `PRESET_IGNORE`.
    Ignore,
}

/// One rule of a `.preset` file: `struct UnitFilePresetRule`. `pattern` is an
/// `fnmatch` glob; `instances` holds the extra tokens of an `enable` line of
/// a template (`enable getty@.service tty1 tty2`), kept for the deferred
/// instance-substitution matching.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PresetRule {
    pub pattern: Vec<u8>,
    pub action: PresetAction,
    pub instances: Vec<Vec<u8>>,
}

/// `first_word()`: if `s` starts with `word` followed by its end or by
/// whitespace, the stripped remainder after `word`; else `None`. A word
/// stuck to the next character (`enabled` for `enable`) does not match.
// port: src/basic/string-util.c first_word
fn first_word<'a>(s: &'a [u8], word: &[u8]) -> Option<&'a [u8]> {
    let p = s.strip_prefix(word)?;
    match p.first() {
        // Followed by the end of the line: an empty parameter.
        None => Some(p),
        // Followed by whitespace: skip it and return the rest.
        Some(c) if WHITESPACE.contains(c) => {
            let start = p.iter().position(|c| !WHITESPACE.contains(c)).unwrap_or(p.len());
            p.get(start..)
        }
        // Stuck to another character: not this word.
        Some(_) => None,
    }
}

/// `split_pattern_into_name_and_instances()`: the first whitespace-delimited
/// token of an `enable` parameter is the pattern; any remaining tokens are
/// instance names. When instances are present the pattern must be a valid
/// template, else upstream returns `-EINVAL` and the line is dropped (here:
/// `None`).
///
/// Partial: the first token is taken by plain whitespace splitting rather
/// than `extract_first_word(..., EXTRACT_RETAIN_ESCAPE)`, so a backslash
/// escape in the token is not unescaped. Preset patterns do not use escapes.
// port: src/shared/install.c split_pattern_into_name_and_instances partial
fn split_pattern_into_name_and_instances(parameter: &[u8]) -> Option<(Vec<u8>, Vec<Vec<u8>>)> {
    let mut tokens = parameter.split(|c| WHITESPACE.contains(c)).filter(|t| !t.is_empty());
    let unit_name = tokens.next().unwrap_or_default();
    let instances: Vec<Vec<u8>> = tokens.map(<[u8]>::to_vec).collect();
    if !instances.is_empty() && !name::is_valid_bytes(unit_name, name::NameFlags::TEMPLATE) {
        return None;
    }
    Some((unit_name.to_vec(), instances))
}

/// Parse the contents of one `.preset` file into rules, in file order: the
/// inner loop of `read_presets()`. Split into lines, strip each line, skip
/// empty and comment lines (first byte `#` or `;`), and match the keyword
/// `enable`/`disable`/`ignore` followed by whitespace. An unparseable or
/// unknown-keyword non-empty line is skipped (upstream logs and ignores it).
/// `read_presets` finds the files on disk and calls this on each.
///
/// Partial: the `LONG_LINE_MAX` limit of `read_stripped_line()` is not
/// enforced, so an over-long line is still parsed.
// port: src/shared/install.c read_presets partial
pub fn parse_presets(content: &[u8]) -> Vec<PresetRule> {
    let mut rules = Vec::new();
    for raw in content.split(|&b| b == b'\n') {
        let (a, b) = strip(raw);
        let line = raw.get(a..b).unwrap_or_default();
        if line.is_empty() {
            continue;
        }
        if matches!(line.first(), Some(b'#' | b';')) {
            continue;
        }
        if let Some(parameter) = first_word(line, b"enable") {
            // An unparseable `enable` line (upstream -EINVAL) is dropped.
            if let Some((pattern, instances)) = split_pattern_into_name_and_instances(parameter) {
                rules.push(PresetRule { pattern, action: PresetAction::Enable, instances });
            }
        } else if let Some(parameter) = first_word(line, b"disable") {
            rules.push(PresetRule { pattern: parameter.to_vec(), action: PresetAction::Disable, instances: Vec::new() });
        } else if let Some(parameter) = first_word(line, b"ignore") {
            rules.push(PresetRule { pattern: parameter.to_vec(), action: PresetAction::Ignore, instances: Vec::new() });
        }
        // Else: an unknown keyword; the line is skipped.
    }
    rules
}

/// `query_presets()`: the action for `name` given `rules`, matched in order,
/// first match wins; no match yields `Enable`, the documented default. The
/// name must be a valid unit name of any kind, else `Err(EINVAL)`.
///
/// Partial: a rule matches by `fnmatch` on its pattern only.
/// `pattern_match_multiple_instances()` (instance substitution from the
/// rule's stored `instances`) is deferred, so an `enable foo@.service a b`
/// rule matches `name` by its glob, not by instance membership. `fnmatch`
/// here is `FNM_NOESCAPE`-approximate: `sd_verified::fnmatch` treats a
/// backslash as an escape, which upstream's `FNM_NOESCAPE` does not; preset
/// patterns do not use backslashes.
// port: src/shared/install.c query_presets partial
pub fn query_presets(rules: &[PresetRule], name: &[u8]) -> Result<PresetAction, i32> {
    if !name::is_valid_bytes(name, name::NameFlags::ANY) {
        return Err(EINVAL);
    }
    for rule in rules {
        if fnmatch(&rule.pattern, name, false) {
            return Ok(rule.action);
        }
    }
    Ok(PresetAction::Enable)
}

/// Parse `content` as a single `.preset` file and query the policy for
/// `name`: the in-memory variant of `unit_file_query_preset()`, taking a
/// file's bytes directly rather than reading the configuration cascade off
/// disk. `unit_file_query_preset` is the disk-backed form.
///
/// Partial: `content` is one file's bytes rather than the concatenation of
/// every `.preset` file `read_presets()` would gather, and matching is as in
/// `query_presets`.
// port: src/shared/install.c unit_file_query_preset partial
pub fn query_preset_content(content: &[u8], name: &[u8]) -> Result<PresetAction, i32> {
    query_presets(&parse_presets(content), name)
}

/// The standard cascade of configuration directories for a subpath, highest
/// precedence first: `/etc/`, `/run/`, `/usr/local/lib/`, `/usr/lib/`, each
/// with `subpath` appended. This is the `CONF_PATHS(n)` macro from
/// `src/basic/constants.h` (not a C function, so it carries no port row).
/// The directories are un-rooted; `conf_files_list` joins each with the root
/// directory when one is given.
fn conf_paths(subpath: &[u8]) -> Vec<Vec<u8>> {
    [b"/etc/".as_slice(), b"/run/", b"/usr/local/lib/", b"/usr/lib/"]
        .iter()
        .map(|prefix| [prefix, subpath].concat())
        .collect()
}

/// `presets_find_config()`: the `.preset` files for `scope`, in precedence
/// order, from the standard configuration cascade. The system manager reads
/// `systemd/system-preset`; the per-user and global scopes read
/// `systemd/user-preset`. The result is what `conf_files_list` yields: the
/// root-prefixed `.preset` files, one per basename (the earliest directory
/// winning) and sorted by basename.
///
/// Partial: the initrd-preset fallback is deferred. Upstream, for the system
/// scope, chases `/etc/initrd-release` under the root and, when it exists,
/// prefers the `systemd/initrd-preset` directories; here the system scope
/// always uses the system-preset directories.
// port: src/shared/install.c presets_find_config partial
pub fn presets_find_config(scope: Scope, root: Option<&[u8]>) -> Result<Vec<Vec<u8>>, i32> {
    let dirs = match scope {
        Scope::System => conf_paths(b"systemd/system-preset"),
        Scope::Global | Scope::User => conf_paths(b"systemd/user-preset"),
    };
    let refs: Vec<&[u8]> = dirs.iter().map(Vec::as_slice).collect();
    crate::conf_files::conf_files_list(b".preset", root, &refs)
}

/// `read_presets()`: every preset rule for `scope`, in file order.
/// `presets_find_config` finds the `.preset` files; each is read and parsed
/// by `parse_presets`, and the rules of all files are concatenated in the
/// order the files come back (sorted by basename, the earliest directory
/// winning). Upstream caches this per manager; this uncached form recomputes
/// it on each call.
///
/// A file that cannot be opened with `ENOENT` is skipped, as upstream's
/// `fopen()` loop continues past a file that vanished after listing; any
/// other open or read error is returned, as upstream returns `-errno`.
///
/// Partial: the delegated `parse_presets` defers the `LONG_LINE_MAX` cap, and
/// the delegated `presets_find_config` defers the initrd fallback.
// port: src/shared/install.c read_presets partial
pub fn read_presets(scope: Scope, root: Option<&[u8]>) -> Result<Vec<PresetRule>, i32> {
    let files = presets_find_config(scope, root)?;
    let mut rules = Vec::new();
    for path in &files {
        let content = match fs::read(to_path(path)) {
            Ok(c) => c,
            // A file that disappeared after listing: upstream's `fopen`
            // `ENOENT` arm continues to the next file.
            Err(e) if errno(&e) == ENOENT => continue,
            // Any other open or read error is upstream's `return -errno`.
            Err(e) => return Err(errno(&e)),
        };
        rules.extend(parse_presets(&content));
    }
    Ok(rules)
}

/// `unit_file_query_preset()`: the preset policy for `name` under `scope`,
/// reading the `.preset` files off disk. Equivalent to `read_presets`
/// followed by `query_presets`. Upstream caches the rules through its
/// `cached` argument; this form reads them on each call.
///
/// Instance substitution is not exercised on this path: upstream passes
/// `instance_name_list = NULL` to `query_presets` here, so matching by the
/// rule's `fnmatch` glob alone is faithful for this entry point.
// port: src/shared/install.c unit_file_query_preset
pub fn unit_file_query_preset(scope: Scope, root: Option<&[u8]>, name: &[u8]) -> Result<PresetAction, i32> {
    let rules = read_presets(scope, root)?;
    query_presets(&rules, name)
}

// ---------------------------------------------------------------------------
// preset, preset-all
// ---------------------------------------------------------------------------

/// `UnitFilePresetMode`: whether `preset` applies the enable rules, the
/// disable rules, or both.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnitFilePresetMode {
    /// `UNIT_FILE_PRESET_FULL`: both the disable and the enable rules.
    Full,
    /// `UNIT_FILE_PRESET_ENABLE_ONLY`.
    EnableOnly,
    /// `UNIT_FILE_PRESET_DISABLE_ONLY`.
    DisableOnly,
}

/// What `pattern_match_multiple_instances()` found for one rule and name.
enum InstanceMatch {
    /// The rule's pattern does not match the name through its instances.
    /// The caller still tries the rule's `fnmatch` glob.
    None,
    /// A template name matched: the rule's stored instances substituted
    /// into it, one unit name each (`unit_name_replace_instance`).
    Template(Vec<Vec<u8>>),
    /// An instance name matched: the rule's instances contain it. No
    /// substituted list is produced.
    Instance,
}

/// `pattern_match_multiple_instances()`: match `name` against one rule by
/// its stored instances. The rule's pattern must equal the template of
/// `name` (`unit_name_template`); then a template name yields the list of
/// `unit_name_replace_instance(name, inst)` for each stored instance, and
/// an instance name matches when the rule's instances contain its instance.
/// A rule with no stored instances never matches here.
///
/// Any name or instance error upstream returns as a negative value that
/// `query_presets()` reads as "not matched" (it is not `> 0`); here such a
/// case is `InstanceMatch::None`, so the caller falls through to `fnmatch`.
// port: src/shared/install.c pattern_match_multiple_instances tested=install_differential
fn pattern_match_multiple_instances(rule: &PresetRule, name: &[u8]) -> InstanceMatch {
    // A rule without stored instances cannot match this way.
    if rule.instances.is_empty() {
        return InstanceMatch::None;
    }
    // `unit_name_template()` fails for a plain name; upstream treats the
    // negative return as "not matched".
    let Ok(templated) = name::template_bytes(name) else {
        return InstanceMatch::None;
    };
    if rule.pattern != templated {
        return InstanceMatch::None;
    }
    if name::is_valid_bytes(name, name::NameFlags::TEMPLATE) {
        let mut out = Vec::new();
        for inst in &rule.instances {
            match name::replace_instance_bytes(name, inst, false) {
                Ok(n) => out.push(n),
                // A substitution error is upstream's negative return.
                Err(_) => return InstanceMatch::None,
            }
        }
        InstanceMatch::Template(out)
    } else {
        // An instance name: match when the rule names its instance.
        match name::instance_range(name) {
            Some((_, Some((a, b)))) => {
                let instance = name.get(a..b).unwrap_or_default();
                if rule.instances.iter().any(|i| i.as_slice() == instance) {
                    InstanceMatch::Instance
                } else {
                    InstanceMatch::None
                }
            }
            _ => InstanceMatch::None,
        }
    }
}

/// `query_presets()` with an instance list, the full upstream match: a rule
/// matches when `pattern_match_multiple_instances()` matches it through the
/// rule's stored instances or when the rule's `fnmatch` glob matches the
/// name. The first matching rule wins; no match yields `Enable`. The second
/// member is the substituted instance names when a template name matched a
/// rule's stored instances, else empty.
///
/// `query_presets()` above is the `instance_name_list = NULL` form used by
/// `unit_file_query_preset`; this is the form `preset_prepare_one` uses.
// port: src/shared/install.c query_presets partial
fn query_presets_instances(rules: &[PresetRule], name: &[u8]) -> Result<(PresetAction, Vec<Vec<u8>>), i32> {
    if !name::is_valid_bytes(name, name::NameFlags::ANY) {
        return Err(EINVAL);
    }
    for rule in rules {
        match pattern_match_multiple_instances(rule, name) {
            InstanceMatch::Template(list) => return Ok((rule.action, list)),
            InstanceMatch::Instance => return Ok((rule.action, Vec::new())),
            InstanceMatch::None => {
                if fnmatch(&rule.pattern, name, false) {
                    return Ok((rule.action, Vec::new()));
                }
            }
        }
    }
    Ok((PresetAction::Enable, Vec::new()))
}

impl InstallPaths {
    /// `dependency_provided_below()`: whether the vendor already provides the
    /// dependency symlink `rel` (`dst.wants/name` and the like) in a search
    /// directory below `config_path`, so that a preset need not write its
    /// own. A symlink in `config_path` takes precedence over the directories
    /// below it, so an existing non-mask entry there means "not provided";
    /// a mask there is looked past. Only a vendor entry counts, not one in
    /// `/run`, from a generator, or below `/usr/local/` (the
    /// administrator's).
    // port: src/shared/install.c dependency_provided_below tested=install_differential
    fn dependency_provided_below(&self, config_path: &[u8], rel: &[u8]) -> Result<bool, i32> {
        let path = join(config_path, rel);
        match chase(&path, self.root(), ChaseFlags { nofollow: true, nonexistent: false }) {
            Ok(resolved) => match self.path_is_mask(&resolved) {
                // A real entry already sits in config_path: not provided.
                Ok(false) => return Ok(false),
                Ok(true) => {}
                Err(e) => return Err(e),
            },
            // Nothing in config_path: look at the directories below it.
            Err(e) if errno(&e) == ENOENT => {}
            // Anything else we cannot look at: write our own symlink.
            Err(_) => return Ok(false),
        }

        // The search directories after config_path, lower in precedence.
        let Some(pos) = self.lookup.search_path.iter().position(|d| path::equal(d, config_path)) else {
            return Ok(false);
        };
        let below: Vec<Vec<u8>> = self.lookup.search_path.iter().skip(pos + 1).cloned().collect();

        let dir = path::extract_directory(rel)?;
        let (fstart, flen) = path::extract_filename(rel)?;
        let entry = rel.get(fstart..fstart + flen).unwrap_or_default();
        let Some(at) = install_rules::dependency_dir_suffix(&dir) else {
            return Ok(false);
        };
        let (unit, suffix) = dir.split_at(at);

        let Some((winner, lookup_dir)) = self.find_dropin_entry(&below, suffix, unit, entry) else {
            return Ok(false);
        };
        if !dependency_entry_is_symlink(&winner, self.root()) {
            return Ok(false);
        }
        // Only what the vendor provides counts, not /usr/local/.
        Ok(self.is_vendor(&lookup_dir) && !self.is_usr_local(&lookup_dir))
    }
}

impl<'a> Context<'a> {
    /// `alias_provided_below()`: whether the vendor already provides the
    /// alias `rel` for `info` in a search directory below `config_path`, so
    /// that a preset need not write it again. Only a vendor symlink that
    /// leads to the same unit file counts; a mask, a non-symlink, a
    /// `/usr/local/` entry, or anything that cannot be looked at means "not
    /// provided", so the preset writes its own symlink.
    // port: src/shared/install.c alias_provided_below tested=install_differential
    fn alias_provided_below(&self, config_path: &[u8], rel: &[u8], info: &InstallInfo) -> Result<bool, i32> {
        let mut below = false;
        for p in &self.paths.lookup.search_path {
            if !below {
                below = path::equal(p, config_path);
                if !below {
                    continue;
                }
            }
            let path = join(p, rel);
            let entry = match chase(&path, self.root(), ChaseFlags { nofollow: true, nonexistent: false }) {
                Ok(entry) => entry,
                Err(e) if matches!(errno(&e), ENOENT | ENOTDIR) => continue,
                // Anything we cannot look at: write our own symlink.
                Err(_) => return Ok(false),
            };
            let Ok(st) = fs::symlink_metadata(to_path(&entry)) else {
                return Ok(false);
            };
            // An entry in config_path itself: write our own symlink.
            if path::equal(p, config_path) {
                return Ok(false);
            }
            match self.paths.path_is_mask(&entry) {
                Ok(true) => return Ok(false),
                Ok(false) => {}
                Err(_) => return Ok(false),
            }
            // Only a vendor symlink, not /usr/local/, counts.
            if !st.file_type().is_symlink() || !self.paths.is_vendor(p) || self.paths.is_usr_local(p) {
                return Ok(false);
            }
            let Ok(dest) = fs::read_link(to_path(&entry)) else {
                return Ok(false);
            };
            let dest = dest.into_os_string().into_vec();
            let (dstart, dlen) = path::extract_filename(&dest)?;
            let dest_name = dest.get(dstart..dstart + dlen).unwrap_or_default();
            if !resolve::symlink_name_compatible(&info.name, dest_name, true) {
                return Ok(false);
            }
            let resolved = match chase(&entry, self.root(), ChaseFlags { nofollow: false, nonexistent: false }) {
                Ok(r) => r,
                Err(_) => return Ok(false),
            };
            let target = info.path.as_deref().unwrap_or_default();
            return Ok(path::equal(&resolved, target) || same_inode(&resolved, target));
        }
        Ok(false)
    }

    /// `install_info_discover()` recording a failure in `changes`, as the
    /// preset paths want: like `discover()`, but a lookup error is added as
    /// a change the way `systemctl` reports it, and then returned.
    // port: src/shared/install.c install_info_discover tested=install_differential
    fn discover_recording(&mut self, name: &[u8], flags: Search, changes: &mut Vec<Change>) -> Result<usize, i32> {
        match self.discover(name, flags) {
            Ok(i) => Ok(i),
            Err(e) => Err(failure(changes, e, name, None)),
        }
    }
}

/// Whether `e` is one of the per-unit issues the preset verbs swallow so
/// that one bad unit does not stop the rest: `ERRNO_IS_NEG_UNIT_ISSUE()`.
// port: src/shared/install.c ERRNO_IS_NEG_UNIT_ISSUE tested=install_differential
fn is_unit_issue(e: i32) -> bool {
    matches!(
        e,
        EEXIST | ERFKILL | EADDRNOTAVAIL | ETXTBSY | EBADSLT | EIDRM | EUCLEAN | ELOOP | EXDEV | ENOENT | ENOLINK | EUNATCH
    )
}

/// `preset_prepare_one()`: work out the preset policy for `name` and sort it
/// into the enable context `plus` or the disable context `minus`. A name
/// already in either context is left; a name that is an alias for another
/// unit is skipped. For an `enable` policy a template with stored instances
/// adds each substituted instance, otherwise the name itself; a `disable`
/// policy adds the name to `minus`; `ignore` does nothing.
// port: src/shared/install.c preset_prepare_one tested=install_differential
fn preset_prepare_one(
    paths: &InstallPaths,
    getenv: Getenv,
    plus: &mut Context,
    minus: &mut Context,
    name: &[u8],
    rules: &[PresetRule],
    changes: &mut Vec<Change>,
) -> Result<(), i32> {
    if plus.find(name).is_some() || minus.find(name).is_some() {
        return Ok(());
    }
    // Discover the name on its own, to see whether it is an alias.
    let follow = Search { load: false, follow_config_symlinks: true, dropin: false };
    let mut tmp = Context { paths, getenv, infos: Vec::new() };
    let i = tmp.discover_recording(name, follow, changes)?;
    let info_name = tmp.infos.get(i).map(|info| info.name.clone()).ok_or(EINVAL)?;
    if name != info_name.as_slice() {
        // An alias for another unit: the other unit carries the policy.
        return Ok(());
    }

    let (action, instances) = query_presets_instances(rules, name)?;
    match action {
        PresetAction::Enable => {
            let load = Search { load: true, follow_config_symlinks: true, dropin: false };
            if instances.is_empty() {
                plus.discover_and_check(name, load, changes)?;
            } else {
                for inst in &instances {
                    plus.discover_and_check(inst, load, changes)?;
                }
            }
        }
        PresetAction::Disable => {
            minus.discover_recording(name, follow, changes)?;
        }
        PresetAction::Ignore => {}
    }
    Ok(())
}

/// `execute_preset()`: apply the disable set `minus` (unless `EnableOnly`)
/// and then the enable set `plus` (unless `DisableOnly`), gathering the
/// changes. Unlike `disable()`, a preset's "disable" removes the
/// configuration symlinks but does not mask the vendor's symlinks below
/// `/usr` (`UNIT_FILE_APPLYING_PRESET`): `mask_dependencies()` is not called.
/// For the ordinary configuration directory the vendor collection has no
/// effect, since `remove_marked()` drops its vendor argument unless the
/// configuration directory is itself a vendor path. With `--vendor` that
/// directory is the vendor's, so the collection decides which of its
/// symlinks the preset removes. The enable side runs with the preset flag,
/// so a symlink the vendor already provides is not written again.
// port: src/shared/install.c execute_preset tested=install_differential
fn execute_preset(
    paths: &InstallPaths,
    flags: Flags,
    plus: &mut Context,
    minus: &mut Context,
    config_path: &[u8],
    mode: UnitFilePresetMode,
    changes: &mut Vec<Change>,
) -> Result<i32, i32> {
    let mut r: Result<i32, i32> = Ok(0);
    if mode != UnitFilePresetMode::EnableOnly {
        let mut marked = PathSet::default();
        // A preset disables with the applying-preset flag, so it keeps the
        // alias symlinks the vendor provides even when removing from the
        // vendor directories (`--vendor`).
        let mut vendor = VendorSymlinks::new(paths, minus.getenv);
        minus.mark_for_removal(&mut marked, Some(&mut vendor), config_path, true, changes)?;
        if let Err(e) = paths.remove_marked(&mut marked, config_path, Some(&vendor), flags.dry_run, changes) {
            r = Err(e);
        }
    }
    if mode != UnitFilePresetMode::DisableOnly {
        let search = Search { load: true, follow_config_symlinks: false, dropin: false };
        let q = plus.apply(config_path, flags.force, search, true, changes);
        r = match (r, q) {
            (Ok(n), Ok(m)) => Ok(n + m),
            (Ok(_), Err(e)) => Err(e),
            (Err(e), _) => Err(e),
        };
        if let (Ok(_), Err(e)) = (&r, plus.unmask_dependencies(config_path, changes)) {
            r = Err(e);
        }
    }
    r
}

/// `unit_file_preset()`: apply the preset policy to the named units. The
/// `.preset` files (`read_presets`) decide, for each name, whether to enable
/// or disable it; `execute_preset` then makes the changes. A per-unit issue
/// (a name that does not exist, a masked unit, and the like) is recorded and
/// passed over so the rest still apply.
// port: src/shared/install.c unit_file_preset tested=install_differential
pub fn preset(
    paths: &InstallPaths,
    flags: Flags,
    names: &[Vec<u8>],
    mode: UnitFilePresetMode,
    getenv: Getenv,
    changes: &mut Vec<Change>,
) -> Result<(), i32> {
    let config_path = paths.config_path_from_flags(flags)?;
    let rules = read_presets(paths.scope, paths.root())?;
    let mut plus = Context { paths, getenv, infos: Vec::new() };
    let mut minus = Context { paths, getenv, infos: Vec::new() };
    for name in names {
        match preset_prepare_one(paths, getenv, &mut plus, &mut minus, name, &rules, changes) {
            Ok(()) => {}
            Err(e) if is_unit_issue(e) => {}
            Err(e) => return Err(e),
        }
    }
    execute_preset(paths, flags, &mut plus, &mut minus, &config_path, mode, changes).map(|_| ())
}

/// `unit_file_preset_all()`: apply the preset policy to every unit file in
/// the search path. The search directories are read in order; each entry
/// that is a valid unit name and a symlink or regular file is run through
/// `preset_prepare_one`, then `execute_preset` makes the changes. A
/// directory that is not there is skipped, as upstream's `opendir` `ENOENT`
/// arm continues.
// port: src/shared/install.c unit_file_preset_all tested=install_differential
pub fn preset_all(
    paths: &InstallPaths,
    flags: Flags,
    mode: UnitFilePresetMode,
    getenv: Getenv,
    changes: &mut Vec<Change>,
) -> Result<(), i32> {
    let config_path = paths.config_path_from_flags(flags)?;
    let rules = read_presets(paths.scope, paths.root())?;
    let mut plus = Context { paths, getenv, infos: Vec::new() };
    let mut minus = Context { paths, getenv, infos: Vec::new() };
    for dir in &paths.lookup.search_path {
        // Upstream reads each directory with `opendir`/`readdir`, in the order
        // the file system lists it, not sorted. The order decides which units
        // are processed before a non-unit issue aborts the loop and how often
        // a name that also appears as another unit's instance is recorded, so
        // the raw order is kept rather than the sorted `list()`.
        let Ok(entries) = fs::read_dir(to_path(dir)) else {
            continue;
        };
        for de in entries.filter_map(Result::ok) {
            let entry = de.file_name().into_vec();
            let Ok(file_type) = de.file_type() else {
                continue;
            };
            if !name::is_valid_bytes(&entry, name::NameFlags::ANY) {
                continue;
            }
            if !(file_type.is_symlink() || file_type.is_file()) {
                continue;
            }
            match preset_prepare_one(paths, getenv, &mut plus, &mut minus, &entry, &rules, changes) {
                Ok(()) => {}
                Err(e) if is_unit_issue(e) => {}
                Err(e) => return Err(e),
            }
        }
    }
    execute_preset(paths, flags, &mut plus, &mut minus, &config_path, mode, changes).map(|_| ())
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
        let r = paths.remove_marked_in(&mut marked, (&fd, &wants), &etc, None, false, &mut restart, &mut changes);
        assert_eq!((r, changes.len()), (Ok(()), 1));
        let is_there = |path: &[u8]| fs::symlink_metadata(to_path(path)).is_ok();
        assert!(is_there(&s.at("outside/a.service")));
        assert!(!is_there(&join(&etc, b"moved/a.service")));
        // And from the start a symlink there is not gone through.
        let mut changes = Vec::new();
        assert_eq!(paths.remove_marked(&mut marked, &etc, None, false, &mut changes), Ok(()));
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
            (paths.remove_marked(&mut marked, &etc, None, false, &mut changes), changes.len())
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

    // ----- preset rules ------------------------------------------------

    fn rule(pattern: &[u8], action: PresetAction, instances: &[&[u8]]) -> PresetRule {
        PresetRule {
            pattern: pattern.to_vec(),
            action,
            instances: instances.iter().map(|i| i.to_vec()).collect(),
        }
    }

    #[test]
    fn preset_parse_each_keyword() {
        let rules = parse_presets(b"enable foo.service\ndisable bar.service\nignore baz.service\n");
        assert_eq!(
            rules,
            vec![
                rule(b"foo.service", PresetAction::Enable, &[]),
                rule(b"bar.service", PresetAction::Disable, &[]),
                rule(b"baz.service", PresetAction::Ignore, &[]),
            ]
        );
    }

    #[test]
    fn preset_skips_comments_and_blanks() {
        // Comment chars are `#` and `;`; blank and whitespace-only lines go
        // too. Leading/trailing whitespace on a rule line is stripped.
        let content = b"# a comment\n; another\n\n   \n  enable foo.service  \n\t#indented comment\ndisable *\n";
        let rules = parse_presets(content);
        assert_eq!(
            rules,
            vec![
                rule(b"foo.service", PresetAction::Enable, &[]),
                rule(b"*", PresetAction::Disable, &[]),
            ]
        );
    }

    #[test]
    fn preset_no_trailing_newline() {
        // A final line without a newline is still parsed.
        let rules = parse_presets(b"enable foo.service\ndisable bar.service");
        assert_eq!(rules.len(), 2);
        assert_eq!(rules[1], rule(b"bar.service", PresetAction::Disable, &[]));
    }

    #[test]
    fn preset_enable_stores_instances() {
        // `enable` on a template stores the remaining tokens as instances;
        // extra whitespace between them is collapsed.
        let rules = parse_presets(b"enable getty@.service  tty1   tty2\n");
        assert_eq!(
            rules,
            vec![rule(b"getty@.service", PresetAction::Enable, &[b"tty1", b"tty2"])]
        );
    }

    #[test]
    fn preset_enable_instances_require_template() {
        // Instances given but the pattern is not a valid template: upstream
        // -EINVAL, the line is dropped. A following valid line survives.
        let rules = parse_presets(b"enable foo.service tty1\nenable keep.service\n");
        assert_eq!(rules, vec![rule(b"keep.service", PresetAction::Enable, &[])]);
    }

    #[test]
    fn preset_disable_ignore_keep_whole_parameter() {
        // For disable/ignore the whole parameter is the pattern, spaces and
        // all; no instances are split off.
        let rules = parse_presets(b"disable foo@.service a b\n");
        assert_eq!(rules, vec![rule(b"foo@.service a b", PresetAction::Disable, &[])]);
    }

    #[test]
    fn preset_unknown_keyword_skipped() {
        // An unknown keyword, and a word merely sharing a prefix with one,
        // are both skipped.
        let rules = parse_presets(b"enabled foo.service\nmask foo.service\nenable ok.service\n");
        assert_eq!(rules, vec![rule(b"ok.service", PresetAction::Enable, &[])]);
    }

    #[test]
    fn preset_query_first_match_wins() {
        let rules = parse_presets(b"disable foo.service\nenable *\n");
        assert_eq!(query_presets(&rules, b"foo.service"), Ok(PresetAction::Disable));
        // A later `enable *` catches everything else.
        assert_eq!(query_presets(&rules, b"bar.service"), Ok(PresetAction::Enable));
    }

    #[test]
    fn preset_query_glob_and_actions() {
        let rules = parse_presets(b"ignore systemd-*.service\ndisable *.service\n");
        assert_eq!(query_presets(&rules, b"systemd-logind.service"), Ok(PresetAction::Ignore));
        assert_eq!(query_presets(&rules, b"other.service"), Ok(PresetAction::Disable));
    }

    #[test]
    fn preset_query_default_enable_when_no_match() {
        let rules = parse_presets(b"disable foo.service\n");
        // No rule matches: the documented default is enable.
        assert_eq!(query_presets(&rules, b"bar.service"), Ok(PresetAction::Enable));
        // No rules at all: still enable.
        assert_eq!(query_presets(&[], b"bar.service"), Ok(PresetAction::Enable));
    }

    #[test]
    fn preset_query_rejects_invalid_name() {
        let rules = parse_presets(b"enable *\n");
        // Not a valid unit name (no unit-type suffix).
        assert_eq!(query_presets(&rules, b"not-a-unit"), Err(EINVAL));
        assert_eq!(query_presets(&rules, b""), Err(EINVAL));
        // The in-memory one-shot path agrees.
        assert_eq!(query_preset_content(b"enable *\n", b"not-a-unit"), Err(EINVAL));
        assert_eq!(query_preset_content(b"disable foo.service\n", b"foo.service"), Ok(PresetAction::Disable));
    }

    // ----- preset discovery on disk ------------------------------------

    /// Create `<base>/<rel>` and any parent directories, with `content`.
    fn write_preset(base: &Scratch, rel: &str, content: &[u8]) {
        let path = base.0.join(rel);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(&path, content).unwrap();
    }

    /// `<base>` as a root-directory byte string for the preset functions.
    fn root_of(base: &Scratch) -> Vec<u8> {
        base.0.clone().into_os_string().into_vec()
    }

    /// The last path component of `p`.
    fn basename(p: &[u8]) -> Vec<u8> {
        p.rsplit(|b| *b == b'/').next().unwrap().to_vec()
    }

    #[test]
    fn preset_find_config_sorted_etc_wins() {
        let s = Scratch::new("preset2a-find");
        write_preset(&s, "usr/lib/systemd/system-preset/10-foo.preset", b"enable foo.service\n");
        write_preset(&s, "etc/systemd/system-preset/20-bar.preset", b"disable bar.service\n");
        // Same basename in both /etc and /usr/lib: /etc wins (higher
        // precedence directory), and both are still one 30-shared result.
        write_preset(&s, "etc/systemd/system-preset/30-shared.preset", b"ignore shared.service\n");
        write_preset(&s, "usr/lib/systemd/system-preset/30-shared.preset", b"enable shared.service\n");

        let root = root_of(&s);
        let files = presets_find_config(Scope::System, Some(&root)).unwrap();

        // Sorted by basename, one entry per basename.
        let names: Vec<_> = files.iter().map(|p| basename(p)).collect();
        assert_eq!(
            names,
            vec![b"10-foo.preset".to_vec(), b"20-bar.preset".to_vec(), b"30-shared.preset".to_vec()]
        );
        // 10-foo comes from /usr/lib; 20-bar and the winning 30-shared from
        // /etc (the /usr/lib 30-shared is shadowed).
        assert!(files[0].ends_with(b"/usr/lib/systemd/system-preset/10-foo.preset"));
        assert!(files[1].ends_with(b"/etc/systemd/system-preset/20-bar.preset"));
        assert!(files[2].ends_with(b"/etc/systemd/system-preset/30-shared.preset"));
    }

    #[test]
    fn preset_find_config_user_scope_dirs() {
        let s = Scratch::new("preset2a-user");
        // User and global scopes read systemd/user-preset, never
        // system-preset.
        write_preset(&s, "etc/systemd/user-preset/10-u.preset", b"enable app.service\n");
        write_preset(&s, "etc/systemd/system-preset/99-sys.preset", b"enable sys.service\n");

        let root = root_of(&s);
        for scope in [Scope::Global, Scope::User] {
            let files = presets_find_config(scope, Some(&root)).unwrap();
            assert_eq!(files.len(), 1, "{scope:?}");
            assert!(files[0].ends_with(b"/etc/systemd/user-preset/10-u.preset"), "{scope:?}");
        }
    }

    #[test]
    fn preset_read_presets_concatenates_in_order() {
        let s = Scratch::new("preset2a-read");
        write_preset(&s, "usr/lib/systemd/system-preset/10-foo.preset", b"enable foo.service\n");
        write_preset(&s, "etc/systemd/system-preset/20-bar.preset", b"disable bar.service\n# a comment\n");
        write_preset(&s, "etc/systemd/system-preset/30-shared.preset", b"ignore shared.service\n");
        write_preset(&s, "usr/lib/systemd/system-preset/30-shared.preset", b"enable shared.service\n");

        let root = root_of(&s);
        let rules = read_presets(Scope::System, Some(&root)).unwrap();
        // Rules in file (= basename) order; the /etc 30-shared shadows the
        // /usr/lib one, so shared.service is ignore not enable.
        assert_eq!(
            rules,
            vec![
                rule(b"foo.service", PresetAction::Enable, &[]),
                rule(b"bar.service", PresetAction::Disable, &[]),
                rule(b"shared.service", PresetAction::Ignore, &[]),
            ]
        );
    }

    #[test]
    fn preset_read_presets_empty_when_no_files() {
        let s = Scratch::new("preset2a-empty");
        // No preset directories exist under the root: no rules, no error.
        let root = root_of(&s);
        assert_eq!(read_presets(Scope::System, Some(&root)), Ok(Vec::new()));
    }

    #[test]
    fn preset_unit_file_query_preset_disk() {
        let s = Scratch::new("preset2a-query");
        write_preset(&s, "usr/lib/systemd/system-preset/10-foo.preset", b"enable foo.service\n");
        write_preset(&s, "etc/systemd/system-preset/20-bar.preset", b"disable bar.service\n");
        write_preset(&s, "etc/systemd/system-preset/30-shared.preset", b"ignore shared.service\n");
        write_preset(&s, "usr/lib/systemd/system-preset/30-shared.preset", b"enable shared.service\n");

        let root = root_of(&s);
        let q = |name: &[u8]| unit_file_query_preset(Scope::System, Some(&root), name);
        assert_eq!(q(b"foo.service"), Ok(PresetAction::Enable));
        assert_eq!(q(b"bar.service"), Ok(PresetAction::Disable));
        // /etc wins over /usr/lib for the shared basename.
        assert_eq!(q(b"shared.service"), Ok(PresetAction::Ignore));
        // No rule matches: the documented default is enable.
        assert_eq!(q(b"unmatched.service"), Ok(PresetAction::Enable));
        // With no preset files at all, every valid name defaults to enable.
        let empty = Scratch::new("preset2a-query-empty");
        let eroot = root_of(&empty);
        assert_eq!(unit_file_query_preset(Scope::System, Some(&eroot), b"foo.service"), Ok(PresetAction::Enable));
        // An invalid unit name is rejected by query_presets.
        assert_eq!(q(b"not-a-unit"), Err(EINVAL));
    }
}
