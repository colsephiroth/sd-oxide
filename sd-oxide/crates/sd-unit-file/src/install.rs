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
//! Not here yet: the user manager's own directories (a root directory
//! cannot be combined with them, and `is-enabled` asks the running
//! manager otherwise), and everything that changes the file system
//! (enable, disable, preset, mask, link, revert).
//!
//! Errors are `errno` values, as upstream returns them.

use crate::facts::{self, Getenv};
use crate::install_rules::{self, DirFindings, InstallMode, UnitFileState};
use crate::lexer::{lex, Sections};
use crate::lookup::{chase, conf_files, list, to_path, ChaseFlags, LookupPaths};
use crate::name;
use crate::path;
use crate::resolve::{self, PathInput, Scope};
use crate::specifier::{self, PrintfError, Table};
use crate::words::{extract_first_word, ExtractFlags};
use std::fs;
use std::io;
use std::os::unix::ffi::OsStringExt;
use std::os::unix::fs::{FileTypeExt, MetadataExt};

const ENOENT: i32 = 2;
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

fn errno(e: &io::Error) -> i32 {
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
        let lookup = LookupPaths::new(input).map_err(|_| EINVAL)?;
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
    /// gives for the file `entry` in the `suffix` directories of `unit`.
    // port: src/shared/dropin.c unit_file_find_dropin_entry tested=install_differential
    fn find_dropin_entry(&self, suffix: &[u8], unit: &[u8], entry: &[u8]) -> Option<Vec<u8>> {
        let root = self.root();
        let follow = ChaseFlags { nofollow: false, nonexistent: false };
        for dir in resolve::dropin_dirs(&self.lookup.search_path, &vec![unit.to_vec()], suffix) {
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
    fn dependency_entry_is_used(&self, dir_path: &[u8], name: &[u8]) -> Result<bool, i32> {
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
            let Some(winner) = self.find_dropin_entry(suffix, unit, name) else {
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
    fn add(&mut self, name: Option<&[u8]>, path: Option<&[u8]>) -> Result<usize, i32> {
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
            return Ok(i);
        }
        self.infos.push(InstallInfo { name, path: path.map(<[u8]>::to_vec), ..InstallInfo::default() });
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
                        self.add(Some(&printed), None)?;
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
            i = self.add(Some(&next), None)?;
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
        let i = self.add(Some(name), None)?;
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
    // port: src/shared/install.c unit_file_verify_alias partial
    fn verify_alias(unit: &[u8], dst: &[u8]) -> Result<(), i32> {
        if let Some(slash) = dst.iter().rposition(|&c| c == b'/') {
            let path_alias = dst.get(slash + 1..).unwrap_or_default();
            let dir = path::extract_directory(dst)?;
            let unit_len = [b".wants".as_slice(), b".requires"]
                .iter()
                .find_map(|s| dir.strip_suffix(*s).map(<[u8]>::len))
                .ok_or(EXDEV)?;
            let template = resolve::parse(dir.get(..unit_len).unwrap_or_default()).ok_or(EXDEV)?.is_template();
            if resolve::symlink_name_compatible(path_alias, unit, template) {
                Ok(())
            } else {
                Err(EXDEV)
            }
        } else {
            let mut updated = None;
            if resolve::parse(dst).is_some_and(|p| p.is_template()) {
                if resolve::parse(unit).is_none() {
                    return Err(EUCLEAN);
                }
                if let Some(instance) = install_rules::instance_of(unit) {
                    updated = Some(name::replace_instance_bytes(dst, instance, false).map_err(|_| EINVAL)?);
                }
            }
            match resolve::validate_alias_errno(updated.as_deref().unwrap_or(dst), unit) {
                Ok(()) => Ok(()),
                Err(EINVAL) => Err(EXDEV),
                Err(e) => Err(e),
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
                .is_ok_and(|dst| path::equal(&dst, &path) && Context::verify_alias(entry, &dst).is_ok())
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
            if !self.paths.dependency_entry_is_used(dir_path, name).unwrap_or(false) {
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
