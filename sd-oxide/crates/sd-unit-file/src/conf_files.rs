// SPDX-License-Identifier: LGPL-2.1-or-later
//! Finding the configuration files `systemd-analyze cat-config` shows: a
//! main file and the drop-ins that extend it, across the `/etc`, `/run`,
//! `/usr/local/lib` and `/usr/lib` cascade, as systemd v263 does.
//!
//! Like [`crate::lookup`], this does filesystem I/O: it lists directories,
//! reads symlinks and stats files, and leaves path arithmetic to
//! [`crate::path`] and symlink resolution to [`crate::lookup::chase`]. It
//! has no `verus!` block for that reason.
//!
//! Upstream: `guess_type()` and `conf_files_cat()` in
//! `src/shared/pretty-print.c`, and `conf_file_new()`,
//! `conf_file_chase_and_verify()` and `files_add()` (reached through
//! `conf_files_list_strv_full()`) in `src/basic/conf-files.c`. A file is a
//! regular, non-masked file; a file is masked when it is empty or resolves
//! to `/dev/null`. Drop-ins override by file name (the first directory in
//! the cascade wins) and a masked file in an earlier directory masks the
//! lower ones; the whole set is then sorted by file name.

use crate::lookup::{chase, null_or_empty, to_path, ChaseFlags};
use crate::path;
use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::fs;
use std::os::unix::ffi::OsStringExt;

/// The four `CONF_PATHS("")` directories, most important first.
const STD_PREFIXES: &[&[u8]] = &[b"/etc/", b"/run/", b"/usr/local/lib/", b"/usr/lib/"];
/// `/run` alone, for the formats written only there.
const RUN_PREFIXES: &[&[u8]] = &[b"/run/"];

/// One configuration file to show: where it was looked for, where it
/// resolves to, and its bytes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConfFile {
    /// The path as written, with the root prefix, simplified. When it
    /// differs from `resolved_path` the file is reached through a symlink.
    pub original_path: Vec<u8>,
    /// The path with every symlink and `..` resolved, with the root prefix.
    pub resolved_path: Vec<u8>,
    /// The file's bytes, verbatim.
    pub contents: Vec<u8>,
}

/// What [`conf_files_cat`] found for one name.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CatConfig {
    /// The name after `guess_type()` has had its say (`environment.d`
    /// becomes `environment`). The "not found" line uses it.
    pub name: Vec<u8>,
    /// Whether the name is a collection of directories with no main file,
    /// so the main file is not looked for and the "not found" line is never
    /// printed.
    pub is_collection: bool,
    /// The main file, when one was found and is not masked. A masked main
    /// file stops the search and leaves this `None`, like a missing one.
    pub main: Option<ConfFile>,
    /// The drop-ins that apply, sorted by file name.
    pub dropins: Vec<ConfFile>,
}

/// What a candidate path turned out to be.
enum Candidate {
    /// A regular, non-masked file, read and ready to show.
    File(ConfFile),
    /// Empty or `/dev/null`: masking.
    Masked,
    /// Missing, unreadable, or not a regular file: passed over.
    Skip,
}

/// What `guess_type()` works out from a name.
struct Guess {
    prefixes: &'static [&'static [u8]],
    is_collection: bool,
    extension: &'static [u8],
    name: Vec<u8>,
}

/// `path_equal()`: two paths that name the same location, `.`, `//` and
/// trailing slashes aside.
fn path_equal(a: &[u8], b: &[u8]) -> bool {
    path::simplify(a) == path::simplify(b)
}

/// `guess_type()`: from a configuration name, the directory cascade to look
/// in, whether it is a collection (and so has no main file and no sections),
/// the file extension of its drop-ins, and the name itself, which is
/// rewritten for the one special case `environment.d`.
// port: src/shared/pretty-print.c guess_type tested=cat_config_differential
fn guess_type(name: &[u8]) -> Guess {
    // Special case: environment.d keeps /etc/environment in the search path,
    // even though the whole concept is called environment.d.
    let name = if path_equal(name, b"environment.d") { b"environment".to_vec() } else { name.to_vec() };

    // delete_trailing_chars(n, "/")
    let trimmed = {
        let end = name.iter().rposition(|&c| c != b'/').map_or(0, |i| i + 1);
        name.get(..end).unwrap_or_default()
    };

    // systemd-style config files support the /usr-/run-/etc split and
    // drop-ins; a name ending in ".d" is a collection.
    let mut is_collection = trimmed.ends_with(b".d");
    let mut run_only = false;
    let mut extension: &'static [u8] = b".conf";

    if path_equal(trimmed, b"udev/hwdb.d") {
        extension = b".hwdb";
    } else if path_equal(trimmed, b"udev/rules.d") {
        extension = b".rules";
    } else if path_equal(trimmed, b"kernel/install.d") {
        extension = b".install";
    } else if path_equal(trimmed, b"machine-tags.d") {
        is_collection = true;
        extension = b".tags";
    } else if path_equal(trimmed, b"systemd/ntp-units.d") {
        is_collection = true;
        extension = b".list";
    } else if path_equal(trimmed, b"systemd/relabel-extra.d") {
        is_collection = true;
        run_only = true;
        extension = b".relabel";
    } else if [b"systemd/system-preset".as_slice(), b"systemd/user-preset", b"systemd/initrd-preset"]
        .iter()
        .any(|p| path_equal(trimmed, p))
    {
        is_collection = true;
        extension = b".preset";
    }

    Guess { prefixes: if run_only { RUN_PREFIXES } else { STD_PREFIXES }, is_collection, extension, name }
}

/// The root directory with the one that stands for "no root" (`None` or
/// `/`) folded into `None`, as `empty_or_root_harder_to_null()` does.
fn normalize_root(root: Option<&[u8]>) -> Option<Vec<u8>> {
    root.map(path::simplify).filter(|r| r != b"/")
}

/// A path `p` (absolute, as the cascade writes it, e.g. `/etc/foo.conf`)
/// placed under the root directory.
fn under_root(root: Option<&[u8]>, p: &[u8]) -> Vec<u8> {
    match root {
        Some(r) => {
            let mut v = r.to_vec();
            v.extend_from_slice(p);
            v
        }
        None => p.to_vec(),
    }
}

/// Whether a resolved path, with the root prefix stripped, is `/dev/null`:
/// a symlink to `/dev/null` whose target need not exist under the root.
/// This is `path_equal(skip_leading_slash(resolved_path), "dev/null")` of
/// `conf_file_chase_and_verify()`.
fn resolves_to_dev_null(resolved: &[u8], root: Option<&[u8]>) -> bool {
    // Strip the root prefix. path_startswith() drops the separator, so the
    // remainder is relative; without a root the path keeps its leading
    // slash, which skip_leading_slash removes next.
    let rel = match root {
        Some(r) => path::startswith(resolved, r).unwrap_or(resolved),
        None => resolved,
    };
    let rel = rel.strip_prefix(b"/").unwrap_or(rel);
    path::simplify(rel) == b"dev/null"
}

/// `conf_file_new()` with `conf_file_chase_and_verify()` for the flags
/// `CONF_FILES_REGULAR | CONF_FILES_FILTER_MASKED`: resolve `original_abs`
/// (an absolute path already under the root) and decide whether it is a
/// file to show, a mask, or neither.
// port: src/basic/conf-files.c conf_file_chase_and_verify partial
fn examine(original_abs: &[u8], root: Option<&[u8]>) -> Candidate {
    // CHASE_NONEXISTENT is in effect (FILTER_MASKED implies the
    // mask-by-symlink flag), so a symlink to a /dev/null that is absent
    // under the root still resolves, to <root>/dev/null.
    let resolved = match chase(original_abs, root, ChaseFlags { nofollow: false, nonexistent: true }) {
        Ok(r) => r,
        Err(_) => return Candidate::Skip,
    };

    // A symlink to /dev/null is a mask even when the device node is absent.
    if resolves_to_dev_null(&resolved, root) {
        return Candidate::Masked;
    }

    // null_or_empty() covers a character device (stat_may_be_dev_null) and
    // an empty regular file (stat_is_empty); an error means the path is not
    // there, so there is nothing to show.
    match null_or_empty(&resolved) {
        Ok(true) => Candidate::Masked,
        Ok(false) => match fs::metadata(to_path(&resolved)) {
            // CONF_FILES_REGULAR: only a regular file is kept.
            Ok(meta) if meta.is_file() => match fs::read(to_path(&resolved)) {
                Ok(contents) => Candidate::File(ConfFile {
                    original_path: path::simplify(original_abs),
                    resolved_path: resolved,
                    contents,
                }),
                Err(_) => Candidate::Skip,
            },
            _ => Candidate::Skip,
        },
        Err(_) => Candidate::Skip,
    }
}

/// Locate the main file, as `conf_files_cat()` does for a non-collection:
/// the first prefix in the cascade that holds a regular file stops the
/// search, and so does the first that holds a mask, which leaves no file.
fn locate_main(root: Option<&[u8]>, prefixes: &[&[u8]], name: &[u8]) -> Option<ConfFile> {
    for prefix in prefixes {
        let mut rel = prefix.to_vec();
        rel.extend_from_slice(name);
        match examine(&under_root(root, &rel), root) {
            Candidate::File(c) => return Some(c),
            // A mask stops the search with no file, exactly like a hit.
            Candidate::Masked => return None,
            Candidate::Skip => {}
        }
    }
    None
}

/// The names in a directory, each read once. The order does not matter: file
/// names are unique within a directory, and the cascade's order is what
/// decides overrides and masking.
fn read_dir_names(dir: &[u8]) -> Vec<Vec<u8>> {
    match fs::read_dir(to_path(dir)) {
        Ok(entries) => entries.filter_map(Result::ok).map(|e| e.file_name().into_vec()).collect(),
        Err(_) => Vec::new(),
    }
}

/// List the drop-ins, as `conf_files_list_strv_full()` does: walk the
/// cascade in order, keep the first file found for each name, let a mask in
/// an earlier directory mask the lower ones, then sort by file name. The
/// per-directory work (the suffix test, the override and the masking) is
/// `files_add()`; the final sort is `dump_files()`'s `hashmap_dump_sorted`.
// port: src/basic/conf-files.c files_add tested=cat_config_differential
fn locate_dropins(root: Option<&[u8]>, dirs: &[Vec<u8>], extension: &[u8]) -> Vec<ConfFile> {
    // Keyed and ordered by file name: a BTreeMap both enforces the
    // first-wins override and gives the sorted result.
    let mut files: BTreeMap<Vec<u8>, ConfFile> = BTreeMap::new();
    let mut masked: BTreeSet<Vec<u8>> = BTreeSet::new();

    for dir in dirs {
        let dir_abs = under_root(root, dir);
        // The directory must exist; chase_and_opendirat skips it otherwise.
        let resolved_dir = match chase(&dir_abs, root, ChaseFlags { nofollow: false, nonexistent: false }) {
            Ok(r) => r,
            Err(_) => continue,
        };
        if !fs::metadata(to_path(&resolved_dir)).is_ok_and(|m| m.is_dir()) {
            continue;
        }

        for base in read_dir_names(&resolved_dir) {
            // FOREACH_DIRENT skips hidden and backup files before anything
            // else; "." and ".." never reach here from read_dir.
            if path::hidden_or_backup_file(&base) {
                continue;
            }
            if !base.ends_with(extension) {
                continue;
            }
            // Already found in an earlier directory, or masked there.
            if files.contains_key(&base) || masked.contains(&base) {
                continue;
            }
            // The original path keeps the directory as the cascade writes
            // it; chase resolves symlinks for the displayed resolved path.
            let mut original_abs = dir_abs.clone();
            original_abs.push(b'/');
            original_abs.extend_from_slice(&base);
            match examine(&original_abs, root) {
                Candidate::File(c) => {
                    files.insert(base, c);
                }
                Candidate::Masked => {
                    masked.insert(base);
                }
                Candidate::Skip => {}
            }
        }
    }

    files.into_values().collect()
}

/// `conf_files_cat()`: for a configuration name (and an optional root), the
/// main file and the drop-ins that `systemd-analyze cat-config` would show.
// port: src/shared/pretty-print.c conf_files_cat tested=cat_config_differential
pub fn conf_files_cat(root: Option<&[u8]>, name: &[u8]) -> CatConfig {
    let root = normalize_root(root);
    let root = root.as_deref();
    let guess = guess_type(name);

    // The drop-in directories: <prefix><name> for a collection, with ".d"
    // appended otherwise.
    let dirs: Vec<Vec<u8>> = guess
        .prefixes
        .iter()
        .map(|prefix| {
            let mut dir = prefix.to_vec();
            dir.extend_from_slice(&guess.name);
            if !guess.is_collection {
                dir.extend_from_slice(b".d");
            }
            dir
        })
        .collect();

    let main = if guess.is_collection { None } else { locate_main(root, guess.prefixes, &guess.name) };
    let dropins = locate_dropins(root, &dirs, guess.extension);

    CatConfig { name: guess.name, is_collection: guess.is_collection, main, dropins }
}

#[cfg(test)]
mod tests {
    #![allow(clippy::unwrap_used, clippy::indexing_slicing)]
    use super::*;
    use std::os::unix::ffi::OsStrExt;
    use std::os::unix::fs::symlink;
    use std::path::PathBuf;

    fn scratch(tag: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("sd-oxide-conf-files-{}-{tag}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn main_and_sorted_dropins_with_override_and_masking() {
        let root = scratch("basic");
        let r = root.as_os_str().as_bytes();
        for d in ["etc", "run", "usr/local/lib", "usr/lib"] {
            fs::create_dir_all(root.join(d)).unwrap();
        }
        fs::create_dir_all(root.join("usr/lib/foo.conf.d")).unwrap();
        fs::create_dir_all(root.join("etc/foo.conf.d")).unwrap();
        fs::create_dir_all(root.join("run/foo.conf.d")).unwrap();
        fs::write(root.join("usr/lib/foo.conf"), "Main=1\n").unwrap();
        fs::write(root.join("usr/lib/foo.conf.d/10-a.conf"), "lower\n").unwrap();
        fs::write(root.join("etc/foo.conf.d/10-a.conf"), "override\n").unwrap();
        fs::write(root.join("etc/foo.conf.d/20-b.conf"), "B=2\n").unwrap();
        fs::write(root.join("run/foo.conf.d/30-empty.conf"), "").unwrap();
        symlink("/dev/null", root.join("etc/foo.conf.d/40-null.conf")).unwrap();

        let cfg = conf_files_cat(Some(r), b"foo.conf");
        assert!(!cfg.is_collection);
        assert_eq!(cfg.main.as_ref().unwrap().contents, b"Main=1\n");
        let names: Vec<&[u8]> = cfg.dropins.iter().map(|d| d.resolved_path.as_slice()).collect();
        // 10-a.conf (from /etc, overriding /usr/lib), then 20-b.conf. The
        // empty and /dev/null files are masked out.
        assert_eq!(names.len(), 2);
        assert!(names[0].ends_with(b"/etc/foo.conf.d/10-a.conf"));
        assert_eq!(cfg.dropins[0].contents, b"override\n");
        assert!(names[1].ends_with(b"/etc/foo.conf.d/20-b.conf"));
        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn masked_main_counts_as_not_found() {
        let root = scratch("masked-main");
        let r = root.as_os_str().as_bytes();
        fs::create_dir_all(root.join("etc")).unwrap();
        fs::create_dir_all(root.join("usr/lib")).unwrap();
        fs::write(root.join("etc/m.conf"), "").unwrap(); // empty = masked, higher priority
        fs::write(root.join("usr/lib/m.conf"), "REAL=1\n").unwrap();
        let cfg = conf_files_cat(Some(r), b"m.conf");
        assert!(cfg.main.is_none());
        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn environment_d_is_rewritten() {
        let g = guess_type(b"environment.d");
        assert_eq!(g.name, b"environment");
        assert!(!g.is_collection);
        assert_eq!(g.extension, b".conf");
    }

    #[test]
    fn preset_is_a_collection() {
        let g = guess_type(b"systemd/system-preset");
        assert!(g.is_collection);
        assert_eq!(g.extension, b".preset");
    }
}
