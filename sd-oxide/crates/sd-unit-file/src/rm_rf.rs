// SPDX-License-Identifier: LGPL-2.1-or-later
//! Removing a directory with all it holds: `rm_rf()` of systemd v263's
//! `src/shared/rm-rf.c` with the flags `REMOVE_ROOT|REMOVE_PHYSICAL`, as
//! `systemctl revert` calls it.
//!
//! What holds for upstream holds here:
//!
//! - The root directory is never removed, by whatever path it is named.
//! - Symlinks are removed and not followed.
//! - What is mounted somewhere below the directory is left alone, and so
//!   is the directory it is mounted on. That one, and those above it, then
//!   cannot be removed either, which is the error: `ENOTEMPTY`.
//! - An error does not end the work. What can be removed is, and the first
//!   error is returned.
//! - The directory itself may be a mount point. It is then emptied, and
//!   removing it fails with `EBUSY`.
//!
//! The standard library has no `openat()` and `unlinkat()`. A directory is
//! held open here, and what is in it is named through that descriptor, as
//! `/proc/self/fd/N/NAME`, which is the same for the kernel: a directory
//! above that is renamed or replaced meanwhile leads nowhere else. The
//! descriptor is also what tells which mount a directory is in, by the
//! `mnt_id` of `/proc/self/fdinfo/N`: a directory in another mount than the
//! one it was found in is a mount point, on the same device (a bind mount)
//! or not.
//!
//! What differs from upstream:
//!
//! - Without `/proc` a directory that is not empty is not touched, and the
//!   error is `ENOSYS`. Upstream asks `statx()` for the mount point and needs
//!   no `/proc`.
//! - A directory on another device than the one it is in is left alone too
//!   when it is no mount point. That is a btrfs subvolume, which upstream
//!   empties and removes.
//! - A bind mount of the root directory is refused as the root directory
//!   (`EPERM`). Upstream compares the mounts too and would empty it.
//! - Between the look at an entry and its removal there is a moment, as
//!   upstream has: a file that takes the place of another one there is
//!   removed in its stead, and mounting over a directory just after it was
//!   opened comes too late to be seen. Upstream has a moment more to be
//!   mounted over, between `statx()` and `openat()`, and we have one more to
//!   be replaced by another directory, between `lstat()` and `open()`; the
//!   two are compared and a directory that is not the same is left alone.
//! - The names in a directory are read before the first is removed, so what
//!   is added meanwhile is not removed with the rest.
//!
//! Errors are `errno` values.

use crate::install::errno;
use crate::lookup::to_path;
use std::collections::VecDeque;
use std::ffi::{OsStr, OsString};
use std::fs::{self, File, Metadata};
use std::os::fd::AsRawFd;
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};

const EPERM: i32 = 1;
const ENOENT: i32 = 2;
const ENOTDIR: i32 = 20;
const ENOSYS: i32 = 38;
const ELOOP: i32 = 40;

fn same_inode(a: &Metadata, b: &Metadata) -> bool {
    a.dev() == b.dev() && a.ino() == b.ino()
}

/// The ID of the mount that `/proc/self/fdinfo/N` names.
fn mount_id(fdinfo: &str) -> Option<u64> {
    fdinfo.lines().find_map(|l| l.strip_prefix("mnt_id:"))?.trim().parse().ok()
}

/// A directory that is being emptied.
struct OpenDir {
    file: File,
    /// The device it is on.
    device: u64,
    /// The mount it was opened in.
    mount: u64,
    /// The names in it that are still to be looked at.
    names: VecDeque<OsString>,
}

impl OpenDir {
    /// Open the directory at `path`, of which `meta` is what `lstat()`
    /// said. `ELOOP` when something else is there by now, a symlink for
    /// instance, and `ENOSYS` when there is no telling which mount it is in.
    fn open(path: &Path, meta: &Metadata) -> Result<OpenDir, i32> {
        // With "." at the end nothing but a directory can be opened.
        let file = File::open(path.join(".")).map_err(|e| errno(&e))?;
        let opened = file.metadata().map_err(|e| errno(&e))?;
        if !same_inode(&opened, meta) {
            return Err(ELOOP);
        }
        let mount = fs::read_to_string(format!("/proc/self/fdinfo/{}", file.as_raw_fd()))
            .ok()
            .and_then(|text| mount_id(&text))
            .ok_or(ENOSYS)?;
        Ok(OpenDir { file, device: opened.dev(), mount, names: VecDeque::new() })
    }

    /// The directory itself, by its descriptor.
    fn path(&self) -> PathBuf {
        PathBuf::from(format!("/proc/self/fd/{}", self.file.as_raw_fd()))
    }

    /// What is called `name` in it.
    fn entry(&self, name: &OsStr) -> PathBuf {
        self.path().join(name)
    }

    /// Read the names in it. Those read before an error are kept.
    fn read_names(&mut self) -> Result<(), i32> {
        for entry in fs::read_dir(self.path()).map_err(|e| errno(&e))? {
            self.names.push_back(entry.map_err(|e| errno(&e))?.file_name());
        }
        Ok(())
    }

    /// `rm_rf_inner_child()` for `name`: remove it, or hand it back opened
    /// if it is a directory whose contents have to go first.
    // port: src/shared/rm-rf.c rm_rf_inner_child partial
    // port: src/basic/mountpoint-util.c is_mount_point_at partial
    fn remove_entry(&self, name: &OsStr, root: &Metadata) -> Result<Option<OpenDir>, i32> {
        let path = self.entry(name);
        let meta = fs::symlink_metadata(&path).map_err(|e| errno(&e))?;
        if !meta.is_dir() {
            fs::remove_file(&path).map_err(|e| errno(&e))?;
            return Ok(None);
        }
        // Mount points stay, and are no error by themselves. Upstream
        // takes the root directory for one wherever it is met.
        if meta.dev() != self.device || same_inode(&meta, root) {
            return Ok(None);
        }
        let dir = OpenDir::open(&path, &meta)?;
        Ok(if dir.mount == self.mount { Some(dir) } else { None })
    }
}

/// `rm_rf_children()`: remove what is in the directory `top`, but not what
/// is mounted there. The first error, after everything was tried.
// port: src/shared/rm-rf.c rm_rf_children partial
// port: src/shared/rm-rf.c rm_rf_children_impl partial
fn remove_children(mut top: OpenDir, root: &Metadata) -> Result<(), i32> {
    let mut ret = Ok(());
    let mut note = |r: Result<(), i32>| {
        // What is gone already is as good as removed.
        if ret.is_ok() && r != Err(ENOENT) {
            ret = r;
        }
    };
    note(top.read_names());
    // The directories above the one that is being emptied, with its name in
    // the last of them. A list and not a recursion, so that no tree is too
    // deep for the stack.
    let mut above: Vec<(OpenDir, OsString)> = Vec::new();
    let mut dir = top;
    loop {
        if let Some(name) = dir.names.pop_front() {
            match dir.remove_entry(&name, root) {
                Ok(None) => {}
                Ok(Some(mut child)) => {
                    note(child.read_names());
                    above.push((std::mem::replace(&mut dir, child), name));
                }
                Err(e) => note(Err(e)),
            }
            continue;
        }
        let Some((parent, name)) = above.pop() else {
            break;
        };
        dir = parent;
        note(fs::remove_dir(dir.entry(&name)).map_err(|e| errno(&e)));
    }
    ret
}

/// `path_is_root_at()`: whether `path` is, or leads to, the root directory
/// `root`. A symlink that cannot be followed for another reason than its
/// target missing is an error.
// port: src/basic/fd-util.c path_is_root_at partial
fn is_root(path: &Path, root: &Metadata) -> Result<bool, i32> {
    match fs::metadata(path) {
        Ok(m) => Ok(m.is_dir() && same_inode(&m, root)),
        // What is no directory is not the root directory, and a symlink to
        // nothing leads nowhere.
        Err(e) if matches!(errno(&e), ENOTDIR | ENOENT) => Ok(false),
        Err(e) => Err(errno(&e)),
    }
}

/// `rm_rf()` with `REMOVE_ROOT|REMOVE_PHYSICAL`: remove a file, a symlink
/// or a directory with all it holds; see the head of this file.
// port: src/shared/rm-rf.c rm_rf_at partial
pub(crate) fn remove_tree(path: &[u8]) -> Result<(), i32> {
    let path = to_path(path);
    let root = fs::metadata("/").map_err(|e| errno(&e))?;
    if is_root(path, &root)? {
        return Err(EPERM);
    }
    // An empty directory can go without being opened.
    if fs::remove_dir(path).is_ok() {
        return Ok(());
    }
    let meta = fs::symlink_metadata(path).map_err(|e| errno(&e))?;
    if !meta.is_dir() {
        return fs::remove_file(path).map_err(|e| errno(&e));
    }
    let emptied = remove_children(OpenDir::open(path, &meta)?, &root);
    let removed = fs::remove_dir(path).map_err(|e| errno(&e));
    emptied.and(removed)
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]
mod tests {
    use super::*;
    use std::os::unix::ffi::OsStrExt;
    use std::os::unix::fs::{symlink, PermissionsExt};
    use std::process::Command;

    const EBUSY: i32 = 16;
    const ENOTEMPTY: i32 = 39;

    /// A directory for one test, removed with it by `rmdir` and `unlink` of
    /// the standard library.
    struct Scratch(PathBuf);

    impl Scratch {
        fn new(tag: &str) -> Scratch {
            let dir = std::env::temp_dir().join(format!("sdox-{}-rmrf-{tag}", std::process::id()));
            let _ = fs::remove_dir_all(&dir);
            fs::create_dir_all(&dir).unwrap();
            Scratch(dir)
        }

        fn file(&self, name: &str) -> PathBuf {
            let path = self.0.join(name);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(&path, name).unwrap();
            path
        }

        fn dir(&self, name: &str) -> PathBuf {
            let path = self.0.join(name);
            fs::create_dir_all(&path).unwrap();
            path
        }

        fn remove(&self, name: &str) -> Result<(), i32> {
            remove_tree(self.0.join(name).as_os_str().as_bytes())
        }

        fn has(&self, name: &str) -> bool {
            self.0.join(name).symlink_metadata().is_ok()
        }
    }

    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    #[test]
    fn removes_files_symlinks_and_trees() {
        let s = Scratch::new("tree");
        s.file("keep/file");
        s.file("t/a");
        s.file("t/b/c/d");
        s.file("t/b/e");
        s.dir("t/empty/empty");
        symlink("../keep", s.0.join("t/link")).unwrap();
        symlink("../../keep/file", s.0.join("t/b/link")).unwrap();
        symlink("missing", s.0.join("t/dangling")).unwrap();
        symlink("circle", s.0.join("t/circle")).unwrap();
        assert_eq!(s.remove("t"), Ok(()));
        assert!(!s.has("t") && s.has("keep/file"));

        s.file("plain");
        assert_eq!(s.remove("plain"), Ok(()));
        s.dir("nothing");
        assert_eq!(s.remove("nothing"), Ok(()));
        // The symlink and not what is behind it.
        symlink("keep", s.0.join("to-dir")).unwrap();
        symlink("missing", s.0.join("to-nothing")).unwrap();
        assert_eq!((s.remove("to-dir"), s.remove("to-nothing")), (Ok(()), Ok(())));
        assert!(s.has("keep/file"));
        assert_eq!(fs::read_dir(&s.0).unwrap().count(), 1);
        assert_eq!((s.remove("missing"), s.remove("keep/file/x")), (Err(ENOENT), Err(ENOTDIR)));
    }

    #[test]
    fn a_tree_deeper_than_any_path() {
        let s = Scratch::new("deep");
        let mut dir = s.dir("t");
        // 20 directories at a time, each time from where the last ended:
        // 300 levels with names of 20 bytes, over PATH_MAX as one path.
        let part = [&*"d".repeat(20); 20].join("/");
        for _ in 0..15 {
            fs::create_dir_all(dir.join(&part)).unwrap();
            fs::write(dir.join("file"), "").unwrap();
            let next = File::open(dir.join(&part)).unwrap();
            // By the descriptor, which stays open, so the path stays short.
            dir = PathBuf::from(format!("/proc/self/fd/{}", next.as_raw_fd()));
            std::mem::forget(next);
        }
        assert_eq!(s.remove("t"), Ok(()));
        assert!(!s.has("t"));
    }

    /// Only the check, and not `remove_tree()` itself: a test that fails
    /// must not remove the machine it runs on.
    #[test]
    fn the_root_directory_is_recognised() {
        let s = Scratch::new("root");
        let root = fs::metadata("/").unwrap();
        symlink("/", s.0.join("root")).unwrap();
        for path in ["/", "//", "/usr/..", "/proc/self/root", s.0.join("root").to_str().unwrap()] {
            assert_eq!(is_root(Path::new(path), &root), Ok(true), "{path}");
        }
        s.file("dir/file");
        symlink("missing", s.0.join("dangling")).unwrap();
        for name in ["", "dir", "dir/file", "dir/file/x", "dangling", "missing"] {
            assert_eq!(is_root(&s.0.join(name), &root), Ok(false), "{name}");
        }
        symlink("circle", s.0.join("circle")).unwrap();
        assert_eq!(is_root(&s.0.join("circle"), &root), Err(ELOOP));
        assert_eq!(s.remove("circle"), Err(ELOOP));
        assert!(s.has("circle"));
    }

    #[test]
    fn an_opened_directory_is_the_one_that_was_looked_at() {
        let s = Scratch::new("swap");
        s.file("a/file");
        s.file("b/file");
        let meta = fs::symlink_metadata(s.0.join("a")).unwrap();
        assert!(OpenDir::open(&s.0.join("a"), &meta).is_ok());
        assert_eq!(OpenDir::open(&s.0.join("b"), &meta).map(|_| ()), Err(ELOOP));
        let file = fs::symlink_metadata(s.0.join("a/file")).unwrap();
        assert_eq!(OpenDir::open(&s.0.join("a/file"), &file).map(|_| ()), Err(ENOTDIR));
        // It stays that one when another takes its name.
        let dir = OpenDir::open(&s.0.join("a"), &meta).unwrap();
        fs::rename(s.0.join("a"), s.0.join("c")).unwrap();
        fs::rename(s.0.join("b"), s.0.join("a")).unwrap();
        assert_eq!(dir.remove_entry(OsStr::new("file"), &fs::metadata("/").unwrap()).map(|d| d.is_some()), Ok(false));
        assert!(s.has("a/file") && !s.has("c/file"));
    }

    #[test]
    fn mount_ids() {
        assert_eq!(mount_id("pos:\t0\nflags:\t0100000\nmnt_id:\t29\nino:\t7\n"), Some(29));
        assert_eq!(mount_id("pos:\t0\nflags:\t0100000\n"), None);
        assert_eq!(mount_id("mnt_id:\tx\n"), None);
        assert_eq!(mount_id(""), None);
    }

    /// Run the test `name` again in a mount namespace of its own. False
    /// where that cannot be made.
    fn in_a_mount_namespace(name: &str) -> bool {
        for flags in [["--mount", "--propagation=private"].as_slice(), &["--user", "--map-root-user", "--mount"]] {
            let works = |c: &mut Command| c.output().is_ok_and(|o| o.status.success());
            if works(Command::new("unshare").args(flags).args(["mount", "-t", "tmpfs", "tmpfs", "/tmp"])) {
                let status = Command::new("unshare")
                    .args(flags)
                    .arg(std::env::current_exe().unwrap())
                    .args(["--exact", &format!("rm_rf::tests::{name}"), "--nocapture"])
                    .env("SD_TEST_MOUNT_NAMESPACE", "1")
                    .status()
                    .unwrap();
                assert!(status.success(), "{name} fails in a mount namespace");
                return true;
            }
        }
        false
    }

    fn mount(args: &[&OsStr]) {
        let out = Command::new("mount").args(args).output().unwrap();
        assert!(out.status.success(), "mount {args:?}: {}", String::from_utf8_lossy(&out.stderr));
    }

    fn bind(from: &Path, to: &Path) {
        mount(&[OsStr::new("--bind"), from.as_os_str(), to.as_os_str()]);
    }

    /// Bind mounts of the same file system and a tmpfs below the directory
    /// keep all they hold, the rest goes.
    #[test]
    fn mounts_are_left_alone() {
        if std::env::var_os("SD_TEST_MOUNT_NAMESPACE").is_none() {
            if !in_a_mount_namespace("mounts_are_left_alone") {
                eprintln!("no mount namespace can be made here, not removing a tree with mounts in it");
            }
            return;
        }
        let s = Scratch::new("mounts");
        // The directory for all of this is a file system of its own, so that
        // whatever goes wrong stays in it and goes with the namespace.
        mount(&["-t", "tmpfs", "tmpfs"].map(OsStr::new).iter().copied().chain([s.0.as_os_str()]).collect::<Vec<_>>());
        s.file("keep/sub/file");
        s.file("keep/file");
        let one_file = s.file("one-file");
        for name in ["t/a", "t/bind/hidden", "t/x/y/tmpfs/hidden", "t/x/y/z", "t/x/w", "t/f/file", "t/zz/zz"] {
            s.file(name);
        }
        bind(&s.0.join("keep"), &s.0.join("t/bind"));
        mount(&[OsStr::new("-t"), OsStr::new("tmpfs"), OsStr::new("tmpfs"), s.0.join("t/x/y/tmpfs").as_os_str()]);
        s.file("t/x/y/tmpfs/precious/file");
        bind(&one_file, &s.0.join("t/f/file"));
        // A directory of the tree mounted in the tree itself.
        s.dir("t/zz/again");
        bind(&s.0.join("t/bind/sub"), &s.0.join("t/zz/again"));

        let e = s.remove("t").unwrap_err();
        assert!(e == ENOTEMPTY || e == EBUSY, "{e}");
        for name in ["keep/file", "keep/sub/file", "one-file", "t/bind/file", "t/bind/sub/file", "t/zz/again/file", "t/x/y/tmpfs/precious/file", "t/f/file"] {
            assert!(s.has(name), "{name} is gone");
        }
        for name in ["t/a", "t/x/y/z", "t/x/w", "t/zz/zz"] {
            assert!(!s.has(name), "{name} is still there");
        }

        // The directory itself as a mount point: emptied, and busy.
        s.file("top/file");
        s.file("behind/file");
        bind(&s.0.join("behind"), &s.0.join("top"));
        assert_eq!(s.remove("top"), Err(EBUSY));
        assert!(s.has("top") && !s.has("behind/file"));

        // Unmounted, all of it can go.
        let umount = |name: &str| assert!(Command::new("umount").arg(s.0.join(name)).status().unwrap().success());
        for name in ["t/zz/again", "t/f/file", "t/x/y/tmpfs", "t/bind", "top"] {
            umount(name);
        }
        assert_eq!(s.remove("t"), Ok(()));
        assert!(s.has("keep/sub/file") && s.has("one-file"));

        // Without /proc nothing can be told, and nothing is touched.
        s.file("p/sub/file");
        mount(&["-t", "tmpfs", "tmpfs", "/proc"].map(OsStr::new));
        assert_eq!(s.remove("p"), Err(ENOSYS));
        assert!(s.has("p/sub/file"));
        s.dir("e");
        assert_eq!((s.remove("p/sub/file"), s.remove("e")), (Ok(()), Ok(())));
        umount("/proc");
        umount("");
    }

    /// An entry that cannot be removed does not keep the others from going.
    #[test]
    fn carries_on_after_an_error() {
        let s = Scratch::new("error");
        if fs::metadata(&s.0).unwrap().uid() == 0 {
            eprintln!("root may remove everything, not checking what an error stops");
            return;
        }
        for name in ["t/a", "t/m/locked", "t/z", "t/x/y"] {
            s.file(name);
        }
        fs::set_permissions(s.0.join("t/m"), fs::Permissions::from_mode(0o500)).unwrap();
        let r = s.remove("t");
        fs::set_permissions(s.0.join("t/m"), fs::Permissions::from_mode(0o700)).unwrap();
        assert_eq!(r, Err(13));
        assert!(s.has("t/m/locked") && !s.has("t/a") && !s.has("t/z") && !s.has("t/x"));
    }
}
