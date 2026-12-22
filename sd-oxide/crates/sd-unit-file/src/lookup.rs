// SPDX-License-Identifier: LGPL-2.1-or-later
//! Finding unit files and their drop-ins on disk, as systemd v263 does.
//!
//! This is the thin layer around `resolve.rs`: it reads the environment,
//! lists directories, reads symlinks and stats files, and leaves every
//! decision to the verified functions there. What it does on its own is
//! follow paths through symlinks ([`chase`], after `chase()` in
//! `src/basic/chase.c`), and that part is not verified.
//!
//! Where this differs from upstream on purpose:
//!
//! - upstream walks a unit's names in hash table order, which changes from
//!   one process to the next, so when two of a unit's names have drop-ins
//!   with the same file name, which one wins is random there. Here the
//!   name asked for comes first and the others follow in byte order;
//! - the home directory of a user without a usable `$HOME` is read from
//!   `/etc/passwd`, not through NSS;
//! - a drop-in directory that cannot be resolved for a reason other than
//!   not existing is skipped on its own, where upstream also skips the less
//!   specific directories of the same search directory.

use crate::path;
use crate::resolve::{self, Fragment, IdEntry, NameEntry, PathError, PathInput, Scope, Target};
use std::collections::VecDeque;
use std::ffi::{OsStr, OsString};
use std::fmt;
use std::fs;
use std::io;
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::os::unix::fs::{FileTypeExt, MetadataExt};
use std::path::{Path, PathBuf};

/// `CHASE_MAX`: how many symlinks a path may go through.
const CHASE_MAX: usize = 32;

/// What [`chase`] returns for a path outside of the root directory.
const ECHRNG: i32 = 44;

/// How [`chase`] treats the end of a path.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ChaseFlags {
    /// `CHASE_NOFOLLOW`: leave the last component alone if it is a symlink.
    pub nofollow: bool,
    /// `CHASE_NONEXISTENT`: a missing component is fine; the rest of the
    /// path is kept as written.
    pub nonexistent: bool,
}

pub(crate) fn to_path(bytes: &[u8]) -> &Path {
    Path::new(OsStr::from_bytes(bytes))
}

fn components(p: &[u8]) -> impl DoubleEndedIterator<Item = &[u8]> {
    p.split(|&c| c == b'/').filter(|c| !c.is_empty() && *c != b".")
}

fn join_under(root: &[u8], done: &[Vec<u8>], extra: Option<&[u8]>) -> Vec<u8> {
    let mut out = if root == b"/" { Vec::new() } else { root.to_vec() };
    for c in done.iter().map(Vec::as_slice).chain(extra) {
        out.push(b'/');
        out.extend_from_slice(c);
    }
    if out.is_empty() {
        out.push(b'/');
    }
    out
}

/// `chase()`: resolve the absolute `path` below `root`, component by
/// component: `.` and `..` are taken out, `..` never leaves the root, and a
/// symlink is followed inside the root. `path` has to start with the root as
/// it is written, and the result does too: `ECHRNG` when it does not.
// port: src/basic/chase.c chase partial
pub fn chase(path: &[u8], root: Option<&[u8]>, flags: ChaseFlags) -> io::Result<Vec<u8>> {
    let root = root.unwrap_or(b"/");
    let rest = path::startswith(path, root).ok_or_else(|| io::Error::from_raw_os_error(ECHRNG))?;
    let mut todo: VecDeque<Vec<u8>> = components(rest).map(<[u8]>::to_vec).collect();
    let mut done: Vec<Vec<u8>> = Vec::new();
    let mut hops = 0;
    while let Some(c) = todo.pop_front() {
        if c == b".." {
            done.pop();
            continue;
        }
        let here = join_under(root, &done, Some(&c));
        let meta = match fs::symlink_metadata(to_path(&here)) {
            Ok(m) => m,
            Err(e) if e.kind() == io::ErrorKind::NotFound && flags.nonexistent => {
                // The rest is kept as written, so it must not climb.
                if todo.iter().any(|c| c == b"..") {
                    return Err(e);
                }
                done.push(c);
                done.extend(todo);
                return Ok(join_under(root, &done, None));
            }
            Err(e) => return Err(e),
        };
        if meta.file_type().is_symlink() && !(flags.nofollow && todo.is_empty()) {
            hops += 1;
            if hops > CHASE_MAX {
                return Err(io::Error::new(io::ErrorKind::InvalidInput, "too many levels of symbolic links"));
            }
            let target = fs::read_link(to_path(&here))?.into_os_string().into_vec();
            if target.first() == Some(&b'/') {
                done.clear();
            }
            for part in components(&target).rev() {
                todo.push_front(part.to_vec());
            }
            continue;
        }
        done.push(c);
    }
    Ok(join_under(root, &done, None))
}

/// `null_or_empty_path()`: whether the file is `/dev/null`, another
/// character device, or an empty regular file. Symlinks are followed.
// port: src/basic/stat-util.h null_or_empty_path tested=resolve_differential
pub fn null_or_empty(file: &[u8]) -> io::Result<bool> {
    if path::startswith(file, b"/").is_some_and(|rest| path::simplify(rest) == b"dev/null") {
        return Ok(true);
    }
    let meta = fs::metadata(to_path(file))?;
    let t = meta.file_type();
    Ok(t.is_char_device() || (t.is_file() && meta.len() == 0))
}

/// Why units cannot be looked up.
#[derive(Debug)]
pub enum LookupError {
    /// The search path cannot be worked out.
    Path(PathError),
    /// Not a valid unit name.
    InvalidName,
    /// Too many aliases in a row.
    Loop,
    Io(io::Error),
}

impl fmt::Display for LookupError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LookupError::Path(PathError::Invalid) => f.write_str("invalid search path or root directory"),
            LookupError::Path(PathError::NoHome) => f.write_str("no home directory"),
            LookupError::Path(PathError::NoCwd(e)) => write!(f, "no working directory: {}", io::Error::from_raw_os_error(*e)),
            LookupError::InvalidName => f.write_str("not a valid unit name"),
            LookupError::Loop => f.write_str("too many levels of aliases"),
            LookupError::Io(e) => e.fmt(f),
        }
    }
}

impl std::error::Error for LookupError {}

impl From<io::Error> for LookupError {
    fn from(e: io::Error) -> Self {
        LookupError::Io(e)
    }
}

fn env(name: &str) -> Option<Vec<u8>> {
    std::env::var_os(name).map(OsString::into_vec)
}

/// `get_home_dir()`: a valid, absolute `$HOME`, else `/root` for root, else
/// the home directory `/etc/passwd` has for this user.
// port: src/basic/user-util.c get_home_dir partial
fn home_dir(home: Option<&[u8]>) -> Option<Vec<u8>> {
    if let Some(h) = home.filter(|h| h.first() == Some(&b'/') && path::is_valid(h)) {
        return Some(path::simplify(h));
    }
    let uid = fs::metadata("/proc/self").ok()?.uid();
    if uid == 0 {
        return Some(b"/root".to_vec());
    }
    let passwd = fs::read("/etc/passwd").ok()?;
    passwd.split(|&c| c == b'\n').find_map(|line| {
        let mut fields = line.split(|&c| c == b':');
        let entry_uid = fields.nth(2)?;
        let dir = fields.nth(2)?;
        (entry_uid == uid.to_string().as_bytes() && dir.first() == Some(&b'/') && path::is_valid(dir))
            .then(|| path::simplify(dir))
    })
}

/// `ENOMEDIUM`
const ENOMEDIUM: i32 = 123;

/// `safe_getcwd()`: the working directory as `get_current_dir_name()` tells
/// it, which is `$PWD` if that leads to the same directory, so that a path
/// with a symlink in it stays as the user wrote it. The error is an `errno`.
// port: src/basic/path-util.c safe_getcwd tested=path_differential
pub fn safe_getcwd(getenv: impl Fn(&str) -> Option<Vec<u8>>) -> Result<Vec<u8>, i32> {
    let is_here = |p: &Vec<u8>| match (fs::metadata("."), fs::metadata(to_path(p))) {
        (Ok(here), Ok(there)) => (here.dev(), here.ino()) == (there.dev(), there.ino()),
        _ => false,
    };
    let cwd = match getenv("PWD").filter(is_here) {
        Some(pwd) => pwd,
        None => std::env::current_dir().map_err(|e| e.raw_os_error().unwrap_or(ENOMEDIUM))?.into_os_string().into_vec(),
    };
    // Let's make sure the directory is really absolute, to protect us from the logic behind CVE-2018-1000001
    if cwd.first() != Some(&b'/') {
        return Err(ENOMEDIUM);
    }
    Ok(cwd)
}

/// `LookupPaths`: where the units of a scope are.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LookupPaths {
    /// The directories to search, most important first.
    pub search_path: Vec<Vec<u8>>,
    /// The directory that stands for `/`, if not `/` itself.
    pub root: Option<Vec<u8>>,
}

impl LookupPaths {
    /// What the search path depends on, read from this process's
    /// environment. `root` is made absolute; an empty one or `/` counts as
    /// none.
    pub fn input_from_env(scope: Scope, root: Option<&Path>) -> io::Result<PathInput> {
        LookupPaths::input_with(scope, root, env)
    }

    /// As `input_from_env()`, with `getenv` in place of the environment.
    pub fn input_with(
        scope: Scope,
        root: Option<&Path>,
        getenv: impl Fn(&str) -> Option<Vec<u8>>,
    ) -> io::Result<PathInput> {
        let cwd = safe_getcwd(&getenv);
        let root = match root.map(|r| r.as_os_str().as_bytes()).filter(|r| !r.is_empty()) {
            Some(r) => {
                if !fs::metadata(to_path(r))?.is_dir() {
                    return Err(io::Error::new(io::ErrorKind::InvalidInput, "root is not a directory"));
                }
                let absolute = match &cwd {
                    _ if r.first() == Some(&b'/') => r.to_vec(),
                    Ok(cwd) => path::join(cwd, r),
                    Err(e) => return Err(io::Error::from_raw_os_error(*e)),
                };
                Some(path::simplify(&absolute)).filter(|r| r != b"/")
            }
            None => None,
        };
        let home = getenv("HOME");
        Ok(PathInput {
            scope,
            root,
            split_usr: false,
            generated: true,
            cwd,
            unit_path: getenv("SYSTEMD_UNIT_PATH"),
            home_dir: home_dir(home.as_deref()),
            home,
            xdg_config_home: getenv("XDG_CONFIG_HOME"),
            xdg_config_dirs: getenv("XDG_CONFIG_DIRS"),
            xdg_data_home: getenv("XDG_DATA_HOME"),
            xdg_data_dirs: getenv("XDG_DATA_DIRS"),
            xdg_runtime_dir: getenv("XDG_RUNTIME_DIR"),
        })
    }

    /// `lookup_paths_init()`.
    pub fn new(input: &PathInput) -> Result<LookupPaths, LookupError> {
        let search_path = resolve::search_path(input).map_err(LookupError::Path)?;
        Ok(LookupPaths { search_path, root: input.root.clone() })
    }

    /// `lookup_paths_init()` for this process.
    pub fn from_env(scope: Scope, root: Option<&Path>) -> Result<LookupPaths, LookupError> {
        LookupPaths::new(&LookupPaths::input_from_env(scope, root)?)
    }
}

/// A unit as found on disk.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedUnit {
    /// The unit file. A unit can do without one and consist of drop-ins.
    pub fragment: Option<PathBuf>,
    /// The unit file is empty or `/dev/null`. Drop-ins are not looked for
    /// then.
    pub masked: bool,
    /// All names of the unit: the one asked for first, if it is one of
    /// them, then the others in byte order.
    pub names: Vec<Vec<u8>>,
    /// The drop-ins that apply, in the order they are read.
    pub dropins: Vec<PathBuf>,
    /// The entries of the unit's `.wants`, `.requires` and `.upholds`
    /// directories, found the way drop-ins are, in the order of their
    /// file names.
    pub wants: Vec<PathBuf>,
    pub requires: Vec<PathBuf>,
    pub upholds: Vec<PathBuf>,
}

/// What an entry of a `.wants`, `.requires` or `.upholds` directory is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DependencyEntry {
    /// `/dev/null` or an empty file: the dependency is masked.
    Mask,
    NotSymlink,
    /// A symlink whose own name is not a unit name.
    InvalidName,
    Symlink,
}

/// `unit_file_classify_dependency_entry()` without a root directory, as
/// the manager calls it: what the entry at `path` is, and its file name.
/// The name of the symlink is the unit; where it points is not looked at
/// here. An entry that cannot be examined is an error, and never a mask.
// port: src/shared/dropin.c unit_file_classify_dependency_entry partial
pub fn classify_dependency_entry(path: &[u8]) -> io::Result<(DependencyEntry, Vec<u8>)> {
    let (start, len) = path::extract_filename(path).map_err(io::Error::from_raw_os_error)?;
    let name = path.get(start..start + len).unwrap_or_default().to_vec();
    let kind = if null_or_empty(path).unwrap_or(false) {
        DependencyEntry::Mask
    } else if !fs::symlink_metadata(to_path(path))?.file_type().is_symlink() {
        DependencyEntry::NotSymlink
    } else if resolve::parse(&name).is_none() {
        DependencyEntry::InvalidName
    } else {
        DependencyEntry::Symlink
    };
    Ok((kind, name))
}

/// `conf_files_list_strv()` without a root and with no flags: the files
/// in `dirs` whose names pass `keep`, for each file name the one in the
/// first directory that has it, in the order of the file names. The path of
/// a file is that of its directory with all symlinks and `..` resolved, and
/// its name as it is there. A directory that cannot be resolved is passed
/// over.
pub(crate) fn conf_files(dirs: &[Vec<u8>], keep: fn(&[u8]) -> bool) -> Vec<Vec<u8>> {
    let dirs: Vec<Vec<u8>> =
        dirs.iter().filter_map(|dir| chase(dir, None, ChaseFlags { nofollow: false, nonexistent: false }).ok()).collect();
    let listings: Vec<Vec<Vec<u8>>> = dirs
        .iter()
        .map(|dir| {
            list(dir)
                .into_iter()
                .filter(|(file, _)| keep(file))
                // Upstream drops a file whose path does not resolve, such
                // as a symlink loop, or a file in a directory that may be
                // read and not searched. A symlink to nothing stays.
                .filter(|(file, _)| {
                    let path = [dir.as_slice(), b"/", file].concat();
                    chase(&path, None, ChaseFlags { nofollow: false, nonexistent: true }).is_ok()
                })
                .map(|(file, _)| file)
                .collect()
        })
        .collect();
    resolve::merge_dropins(&listings)
        .into_iter()
        .filter_map(|d| {
            let dir = dirs.get(d.dir)?;
            Some([dir.as_slice(), b"/", &d.name].concat())
        })
        .collect()
}

/// The unit files in a search path: upstream's `unit_ids_map` and
/// `unit_name_map`.
pub struct UnitFiles {
    lookup: LookupPaths,
    ids: Vec<IdEntry>,
    names: Vec<NameEntry>,
}

/// The names in a directory with their file types, sorted, so that results
/// don't depend on the order the file system gives them in.
pub(crate) fn list(dir: &[u8]) -> Vec<(Vec<u8>, fs::FileType)> {
    let Ok(entries) = fs::read_dir(to_path(dir)) else {
        return Vec::new();
    };
    let mut out: Vec<_> = entries
        .filter_map(Result::ok)
        .filter_map(|e| Some((e.file_name().into_vec(), e.file_type().ok()?)))
        .collect();
    out.sort_by(|a, b| a.0.cmp(&b.0));
    out
}

impl UnitFiles {
    /// `unit_file_build_name_map()`: read the search directories.
    // port: src/shared/unit-file.c unit_file_build_name_map tested=resolve_differential
    pub fn load(lookup: &LookupPaths) -> UnitFiles {
        let root = lookup.root.as_deref();
        let follow = ChaseFlags { nofollow: false, nonexistent: false };
        let keep_last = ChaseFlags { nofollow: true, nonexistent: true };

        // The search path with every directory also as it resolves, so that
        // a search directory that is itself a symlink doesn't turn all its
        // units into linked ones. Upstream resolves these without the root.
        let mut expanded: Vec<Vec<u8>> = Vec::new();
        for dir in &lookup.search_path {
            expanded.push(dir.clone());
            if let Ok(resolved) = chase(dir, None, follow) {
                if !expanded.contains(&resolved) {
                    expanded.push(resolved);
                }
            }
        }

        let mut ids: Vec<IdEntry> = Vec::new();
        for dir in &lookup.search_path {
            for (name, file_type) in list(dir) {
                if !(file_type.is_file() || file_type.is_symlink()) || !resolve::wanted(&ids, &name) {
                    continue;
                }
                let path = [dir.as_slice(), b"/", &name].concat();
                let target = if file_type.is_symlink() {
                    let Ok(link) = fs::read_link(to_path(&path)) else {
                        continue;
                    };
                    let link = link.into_os_string().into_vec();
                    let absolute = link.first() == Some(&b'/');
                    let target = match (absolute, root) {
                        (true, None) => link,
                        (true, Some(r)) => [r, b"/", &link].concat(),
                        (false, _) => [dir.as_slice(), b"/", &link].concat(),
                    };
                    let Ok(simplified) = chase(&target, root, keep_last) else {
                        continue;
                    };
                    match resolve::symlink_target(dir, &name, &simplified, &expanded) {
                        Some(t) => t,
                        None => continue,
                    }
                } else {
                    Target::File { path, masked: false }
                };
                let target = match target {
                    // Upstream leaves a file it cannot stat out of the
                    // reverse map, like a masked one.
                    Target::File { path, .. } => {
                        let masked = !matches!(null_or_empty(&path), Ok(false));
                        Target::File { path, masked }
                    }
                    alias @ Target::Alias { .. } => alias,
                };
                ids.push(IdEntry { name, target });
            }
        }
        let names = resolve::build_names(&ids);
        UnitFiles { lookup: lookup.clone(), ids, names }
    }

    /// The map from names to unit files and aliases, in search order.
    pub fn ids(&self) -> &[IdEntry] {
        &self.ids
    }

    /// For each unit file's name, the names that lead to it.
    pub fn names(&self) -> &[NameEntry] {
        &self.names
    }

    /// `unit_file_find_fragment()` and `unit_file_find_dropin_paths()`, as
    /// `systemctl cat` uses them: the unit file, names and drop-ins of
    /// `name`.
    // port: src/shared/dropin.c unit_file_find_dropin_paths tested=resolve_differential
    pub fn find(&self, name: &[u8]) -> Result<ResolvedUnit, LookupError> {
        let found = resolve::find_fragment(&self.ids, &self.names, name).map_err(|e| match e {
            Fragment::Loop => LookupError::Loop,
            _ => LookupError::InvalidName,
        })?;
        let mut names = found.names;
        names.sort();
        if let Some(own) = names.iter().position(|n| n == name) {
            let own = names.remove(own);
            names.insert(0, own);
        }

        let fragment = match found.fragment.and_then(|i| self.ids.get(i)).map(|e| &e.target) {
            Some(Target::File { path, .. }) => Some(path.clone()),
            _ => None,
        };
        if let Some(path) = &fragment {
            if null_or_empty(path)? {
                return Ok(ResolvedUnit {
                    fragment: Some(PathBuf::from(OsString::from_vec(path.clone()))),
                    masked: true,
                    names,
                    dropins: Vec::new(),
                    wants: Vec::new(),
                    requires: Vec::new(),
                    upholds: Vec::new(),
                });
            }
        }

        let mut unit = ResolvedUnit {
            fragment: fragment.map(|p| PathBuf::from(OsString::from_vec(p))),
            masked: false,
            names,
            dropins: Vec::new(),
            wants: Vec::new(),
            requires: Vec::new(),
            upholds: Vec::new(),
        };
        self.find_dropins(&mut unit);
        Ok(unit)
    }

    /// The drop-ins and the entries of the dependency directories of a unit,
    /// by its names. [`UnitFiles::find`] gives a masked unit none; the
    /// manager reads them for the few units that a mask does nothing to.
    pub fn find_dropins(&self, unit: &mut ResolvedUnit) {
        unit.dropins = self.dropin_paths(&unit.names, b".d", resolve::dropin_file_ok);
        unit.wants = self.dropin_paths(&unit.names, b".wants", resolve::dependency_file_ok);
        unit.requires = self.dropin_paths(&unit.names, b".requires", resolve::dependency_file_ok);
        unit.upholds = self.dropin_paths(&unit.names, b".upholds", resolve::dependency_file_ok);
    }

    /// `unit_file_find_dropin_paths()`: the files in the directories
    /// `NAME<dir_suffix>` of a unit with these names, for each file name
    /// the one in the first directory that has it, in the order of the
    /// file names. `keep` is the test on the file name.
    // port: src/core/load-dropin.c unit_find_dropin_paths tested=settings_differential
    fn dropin_paths(&self, names: &Vec<Vec<u8>>, dir_suffix: &[u8], keep: fn(&[u8]) -> bool) -> Vec<PathBuf> {
        let root = self.lookup.root.as_deref();
        let follow = ChaseFlags { nofollow: false, nonexistent: false };
        let dirs: Vec<Vec<u8>> = resolve::dropin_dirs(&self.lookup.search_path, names, dir_suffix)
            .iter()
            .filter_map(|dir| chase(dir, root, follow).ok())
            .collect();
        conf_files(&dirs, keep).into_iter().map(|p| PathBuf::from(OsString::from_vec(p))).collect()
    }
}

#[cfg(test)]
mod tests {
    #![allow(clippy::unwrap_used, clippy::indexing_slicing)]
    use super::*;
    use std::os::unix::fs::symlink;

    fn scratch(tag: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("sd-oxide-lookup-{}-{tag}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn chase_stays_in_root() {
        let root = scratch("chase");
        let r = root.as_os_str().as_bytes();
        fs::create_dir_all(root.join("a/b")).unwrap();
        fs::write(root.join("a/b/file"), "x").unwrap();
        symlink("/a/b", root.join("abs")).unwrap();
        symlink("../../../../a", root.join("a/b/up")).unwrap();
        symlink("loop", root.join("loop")).unwrap();
        let follow = ChaseFlags { nofollow: false, nonexistent: false };
        let lax = ChaseFlags { nofollow: true, nonexistent: true };
        let p = |rest: &str| [r, rest.as_bytes()].concat();
        assert_eq!(chase(&p("/abs/file"), Some(r), follow).unwrap(), p("/a/b/file"));
        assert_eq!(chase(&p("/a/b/up/b/./file"), Some(r), follow).unwrap(), p("/a/b/file"));
        assert_eq!(chase(&p("/a/../../.."), Some(r), follow).unwrap(), r);
        assert!(chase(&p("/missing"), Some(r), follow).is_err());
        assert_eq!(chase(&p("/abs/missing/x"), Some(r), lax).unwrap(), p("/a/b/missing/x"));
        assert_eq!(chase(&p("/abs"), Some(r), lax).unwrap(), p("/abs"));
        assert!(chase(&p("/loop/x"), Some(r), follow).is_err());
        assert_eq!(chase(b"/elsewhere", Some(r), follow).unwrap_err().raw_os_error(), Some(ECHRNG));
        let _ = fs::remove_dir_all(&root);
    }

    /// With a root directory, the search path and absolute symlink targets
    /// are below the root. Upstream has no tool to compare this with.
    #[test]
    fn units_below_a_root() {
        let root = scratch("root");
        let etc = root.join("etc/systemd/system");
        let lib = root.join("usr/lib/systemd/system");
        fs::create_dir_all(etc.join("foo.service.d")).unwrap();
        fs::create_dir_all(lib.join("service.d")).unwrap();
        fs::write(lib.join("foo.service"), "[Unit]\n").unwrap();
        fs::write(lib.join("service.d/10-all.conf"), "[Unit]\n").unwrap();
        fs::write(etc.join("foo.service.d/20-own.conf"), "[Unit]\n").unwrap();
        symlink("/usr/lib/systemd/system/foo.service", etc.join("bar.service")).unwrap();
        symlink("/dev/null", etc.join("off.service")).unwrap();

        let input = LookupPaths::input_with(Scope::System, Some(&root), |_| None).unwrap();
        let lp = LookupPaths::new(&input).unwrap();
        assert!(lp.search_path.iter().all(|d| d.starts_with(root.as_os_str().as_bytes())));
        let files = UnitFiles::load(&lp);
        let bar = files.find(b"bar.service").unwrap();
        assert_eq!(bar.fragment, Some(lib.join("foo.service")));
        assert_eq!(bar.names, [b"bar.service".to_vec(), b"foo.service".to_vec()]);
        assert_eq!(bar.dropins, [lib.join("service.d/10-all.conf"), etc.join("foo.service.d/20-own.conf")]);
        assert!(files.find(b"off.service").unwrap().masked);
        assert!(LookupPaths::input_with(Scope::User, Some(&root), |_| None)
            .map_err(LookupError::Io)
            .and_then(|i| LookupPaths::new(&i))
            .is_err());
        let _ = fs::remove_dir_all(&root);
    }
}
