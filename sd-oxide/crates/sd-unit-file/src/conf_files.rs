// SPDX-License-Identifier: LGPL-2.1-or-later
//! The directory-listing core of `conf_files_list()` from systemd v263's
//! `src/basic/conf-files.c`, for the `flags = 0` case only.
//!
//! This is what `presets_find_config()` in `src/shared/install.c` uses to
//! find `.preset` files: `conf_files_list_strv(ret, ".preset", root_dir,
//! /* flags= */ 0, dirs)`. For that use-case the port here is faithful: it
//! walks the directories in order, keeps the first entry seen for each
//! basename (earlier directory wins), drops entries that do not resolve to
//! a regular file, and returns the root-prefixed paths sorted by basename.
//!
//! Deferred (the preset use-case does not exercise these, so they are left
//! out and this port is marked `partial`):
//!
//! - `conf_file_chase_and_verify()`'s `CHASE_SAFE` / symlink-jail-within-root
//!   semantics. Here symlinks are followed with a plain `std::fs::metadata`,
//!   so a symlink that escapes the root directory is followed rather than
//!   rejected. Upstream chases within the root descriptor.
//! - `CONF_FILES_FILTER_MASKED` and the `masked` set (`/dev/null` masking):
//!   `flags = 0` does not set it.
//! - `CONF_FILES_BASENAME`, `CONF_FILES_TRUNCATE_SUFFIX`,
//!   `CONF_FILES_DONT_PREFIX_ROOT`, the `replacement` argument, and the
//!   other public wrappers (`conf_files_list_strv()` et al.).

use crate::lookup::to_path;
use std::fs;
use std::os::unix::ffi::OsStringExt;

/// Join `left` and `right` with a single `/`, collapsing a trailing slash
/// of `left` and a leading slash of `right`, as `path_join()` does for two
/// non-empty path components. This keeps a root prefix (`/tmp/root`) joined
/// to an absolute directory (`/etc/foo`) from producing a double slash.
fn join(left: &[u8], right: &[u8]) -> Vec<u8> {
    let left = match left.strip_suffix(b"/") {
        Some(l) => l,
        None => left,
    };
    let right = {
        let mut r = right;
        while let Some(rest) = r.strip_prefix(b"/") {
            r = rest;
        }
        r
    };
    let mut out = left.to_vec();
    out.push(b'/');
    out.extend_from_slice(right);
    out
}

/// The files in `dirs` whose names end in `suffix`, keyed by basename with
/// the first directory winning, that resolve to a regular file, as
/// root-prefixed paths sorted by basename.
///
/// `root`, when given, is the directory the whole tree is read under: each
/// `dir` is read at `root`-joined-with-`dir`, and the results keep that
/// prefix. `dirs` are taken in order; a directory that does not exist is
/// skipped. This is `conf_files_list_strv(ret, suffix, root, 0, dirs)`.
///
/// The `Err(i32)` arm (a positive errno) never occurs for this body: the
/// original returns errors only on allocation failure, which Rust does not
/// surface here. It is kept so the signature matches the upstream contract
/// and `install.rs`'s error style.
// port: src/basic/conf-files.c conf_files_list_impl partial
// port: src/basic/conf-files.c files_add partial
// port: src/basic/conf-files.c copy_and_sort_files_from_hashmap partial
pub fn conf_files_list(suffix: &[u8], root: Option<&[u8]>, dirs: &[&[u8]]) -> Result<Vec<Vec<u8>>, i32> {
    // basename -> full (root-prefixed) path, in first-seen (precedence)
    // order; `files_add` records each basename once, earlier dir winning.
    let mut found: Vec<(Vec<u8>, Vec<u8>)> = Vec::new();

    for dir in dirs {
        // The on-disk directory: root (if any) joined with the dir.
        let dir_path: Vec<u8> = match root {
            Some(r) => join(r, dir),
            None => dir.to_vec(),
        };

        let entries = match fs::read_dir(to_path(&dir_path)) {
            Ok(e) => e,
            // A directory that does not exist is passed over (the -ENOENT
            // arm of `chase_and_opendirat`); any other read error is logged
            // and skipped by upstream too. Either way: continue.
            Err(_) => continue,
        };

        for entry in entries {
            let Ok(entry) = entry else { continue };
            let name = entry.file_name().into_vec();

            // Does the name match the suffix?
            if !name.ends_with(suffix) {
                continue;
            }

            // Already recorded from an earlier directory? (precedence)
            if found.iter().any(|(n, _)| n == &name) {
                continue;
            }

            let full = join(&dir_path, &name);

            // Resolve + stat (chase + stat follows symlinks); keep only
            // regular files. A failed stat drops the entry.
            match fs::metadata(to_path(&full)) {
                Ok(md) if md.file_type().is_file() => {}
                _ => continue,
            }

            found.push((name, full));
        }
    }

    // `hashmap_dump_sorted()` orders by key = basename.
    found.sort_by(|a, b| a.0.cmp(&b.0));

    Ok(found.into_iter().map(|(_, full)| full).collect())
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]
mod tests {
    use super::*;
    use std::fs;
    use std::os::unix::ffi::OsStrExt;
    use std::path::PathBuf;

    struct Scratch(PathBuf);

    impl Scratch {
        fn new(tag: &str) -> Scratch {
            let dir = std::env::temp_dir().join(format!("sdox-{}-conffiles-{tag}", std::process::id()));
            let _ = fs::remove_dir_all(&dir);
            fs::create_dir_all(&dir).unwrap();
            Scratch(dir)
        }
        fn bytes(&self) -> Vec<u8> {
            self.0.as_os_str().as_bytes().to_vec()
        }
    }

    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn touch(path: &PathBuf) {
        fs::write(path, b"").unwrap();
    }

    #[test]
    fn suffix_filtering() {
        let s = Scratch::new("suffix");
        let d = s.0.join("d");
        fs::create_dir_all(&d).unwrap();
        touch(&d.join("a.preset"));
        touch(&d.join("b.conf"));
        touch(&d.join("c.preset"));

        let dir = [s.bytes().as_slice(), b"/d"].concat();
        let out = conf_files_list(b".preset", None, &[dir.as_slice()]).unwrap();

        let names: Vec<_> = out
            .iter()
            .map(|p| p.rsplit(|b| *b == b'/').next().unwrap().to_vec())
            .collect();
        assert_eq!(names, vec![b"a.preset".to_vec(), b"c.preset".to_vec()]);
    }

    #[test]
    fn precedence_first_dir_wins() {
        let s = Scratch::new("prec");
        let d1 = s.0.join("d1");
        let d2 = s.0.join("d2");
        fs::create_dir_all(&d1).unwrap();
        fs::create_dir_all(&d2).unwrap();
        touch(&d1.join("x.preset"));
        touch(&d2.join("x.preset"));

        let p1 = [s.bytes().as_slice(), b"/d1"].concat();
        let p2 = [s.bytes().as_slice(), b"/d2"].concat();
        let out = conf_files_list(b".preset", None, &[p1.as_slice(), p2.as_slice()]).unwrap();

        // The one x.preset result comes from the first directory, d1.
        assert_eq!(out.len(), 1);
        let expect = [p1.as_slice(), b"/x.preset"].concat();
        assert_eq!(out[0], expect);
    }

    #[test]
    fn sort_by_basename_across_dirs() {
        let s = Scratch::new("sort");
        let d1 = s.0.join("d1");
        let d2 = s.0.join("d2");
        fs::create_dir_all(&d1).unwrap();
        fs::create_dir_all(&d2).unwrap();
        // zebra in the first dir, alpha in the second: sorted output is
        // alpha (from d2) then zebra (from d1), i.e. by basename not path.
        touch(&d1.join("zebra.preset"));
        touch(&d2.join("alpha.preset"));

        let p1 = [s.bytes().as_slice(), b"/d1"].concat();
        let p2 = [s.bytes().as_slice(), b"/d2"].concat();
        let out = conf_files_list(b".preset", None, &[p1.as_slice(), p2.as_slice()]).unwrap();

        let names: Vec<_> = out
            .iter()
            .map(|p| p.rsplit(|b| *b == b'/').next().unwrap().to_vec())
            .collect();
        assert_eq!(names, vec![b"alpha.preset".to_vec(), b"zebra.preset".to_vec()]);
        // alpha came from d2, zebra from d1.
        assert_eq!(out[0], [p2.as_slice(), b"/alpha.preset"].concat());
        assert_eq!(out[1], [p1.as_slice(), b"/zebra.preset"].concat());
    }

    #[test]
    fn non_regular_entry_skipped() {
        let s = Scratch::new("nonreg");
        let d = s.0.join("d");
        fs::create_dir_all(&d).unwrap();
        // A subdirectory named like a match is not a regular file.
        fs::create_dir_all(d.join("x.preset")).unwrap();
        touch(&d.join("y.preset"));

        let dir = [s.bytes().as_slice(), b"/d"].concat();
        let out = conf_files_list(b".preset", None, &[dir.as_slice()]).unwrap();

        let names: Vec<_> = out
            .iter()
            .map(|p| p.rsplit(|b| *b == b'/').next().unwrap().to_vec())
            .collect();
        assert_eq!(names, vec![b"y.preset".to_vec()]);
    }

    #[test]
    fn nonexistent_dir_skipped() {
        let s = Scratch::new("missing");
        let d = s.0.join("real");
        fs::create_dir_all(&d).unwrap();
        touch(&d.join("a.preset"));

        let real = [s.bytes().as_slice(), b"/real"].concat();
        let missing = [s.bytes().as_slice(), b"/does-not-exist"].concat();
        // The missing directory (listed first) is skipped, not an error.
        let out = conf_files_list(b".preset", None, &[missing.as_slice(), real.as_slice()]).unwrap();

        assert_eq!(out.len(), 1);
        assert_eq!(out[0], [real.as_slice(), b"/a.preset"].concat());
    }

    #[test]
    fn root_prefixing() {
        let s = Scratch::new("root");
        // root/etc/foo-preset/a.preset
        let d = s.0.join("etc").join("foo-preset");
        fs::create_dir_all(&d).unwrap();
        touch(&d.join("a.preset"));

        let root = s.bytes();
        let out = conf_files_list(b".preset", Some(root.as_slice()), &[b"/etc/foo-preset"]).unwrap();

        assert_eq!(out.len(), 1);
        // The result is the root-prefixed full path.
        let expect = [root.as_slice(), b"/etc/foo-preset/a.preset"].concat();
        assert_eq!(out[0], expect);
        assert!(out[0].starts_with(root.as_slice()));
    }
}
