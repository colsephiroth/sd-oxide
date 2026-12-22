// SPDX-License-Identifier: LGPL-2.1-or-later
//! A directory that is held open, and what is in it.
//!
//! The standard library has no `openat()` and `unlinkat()`. What is in an
//! open directory is named through its descriptor here, as
//! `/proc/self/fd/N/NAME`, which is the same for the kernel: when the
//! directory is renamed meanwhile, or a symlink takes its place, the name
//! still leads into the directory that was opened.
//!
//! This needs `/proc`. Where it is missing opening a directory fails with
//! `ENOSYS`, before anything in it is touched, and nothing is looked up by
//! the directory's own path in its stead. Upstream needs no `/proc` for it.
//!
//! Errors are `errno` values.

use crate::install::errno;
use std::ffi::{OsStr, OsString};
use std::fs::{self, File, FileType, Metadata, OpenOptions, Permissions};
use std::os::fd::AsRawFd;
use std::os::unix::fs::{MetadataExt, OpenOptionsExt, PermissionsExt};
use std::path::{Path, PathBuf};

const ENOENT: i32 = 2;
const ENOSYS: i32 = 38;
const ELOOP: i32 = 40;

/// From `asm-generic/fcntl.h`; Alpha, PA-RISC and SPARC have other values.
const O_PATH: i32 = 0o10000000;

pub(crate) fn same_inode(a: &Metadata, b: &Metadata) -> bool {
    a.dev() == b.dev() && a.ino() == b.ino()
}

/// `open()` with `O_DIRECTORY` and `flags`: symlinks are followed.
fn open(path: &Path, flags: i32) -> Result<File, i32> {
    // With a slash at the end nothing but a directory can be opened. Unlike
    // "/." it asks for no more than the right to read it, and with `O_PATH`
    // for no right at all.
    OpenOptions::new().read(true).custom_flags(flags).open(path.join("")).map_err(|e| errno(&e))
}

/// `open()` with `O_DIRECTORY|O_NOFOLLOW` for a path of which `meta` is
/// what `lstat()` said: `ELOOP` for a symlink. What is opened has to be what
/// was looked at, so a symlink or another directory that has taken its place
/// gives `ELOOP` too.
fn open_seen(path: &Path, meta: &Metadata, flags: i32) -> Result<File, i32> {
    if meta.is_symlink() {
        return Err(ELOOP);
    }
    let file = open(path, flags)?;
    if same_inode(&file.metadata().map_err(|e| errno(&e))?, meta) {
        Ok(file)
    } else {
        Err(ELOOP)
    }
}

/// An open directory whose entries can be named.
pub(crate) struct DirFd(File);

impl DirFd {
    fn new(file: File) -> Result<DirFd, i32> {
        let dir = DirFd(file);
        let opened = dir.0.metadata().map_err(|e| errno(&e))?;
        match fs::metadata(dir.path()) {
            Ok(m) if same_inode(&m, &opened) => Ok(dir),
            _ => Err(ENOSYS),
        }
    }

    /// Open the directory at `path`. Symlinks are followed.
    pub(crate) fn open(path: &Path) -> Result<DirFd, i32> {
        DirFd::new(open(path, 0)?)
    }

    /// Open the directory at `path`, and `ELOOP` for a symlink.
    pub(crate) fn open_nofollow(path: &Path) -> Result<DirFd, i32> {
        let meta = fs::symlink_metadata(path).map_err(|e| errno(&e))?;
        DirFd::open_seen(path, &meta)
    }

    /// As `open_nofollow()`, for a path of which `meta` is what `lstat()`
    /// said.
    pub(crate) fn open_seen(path: &Path, meta: &Metadata) -> Result<DirFd, i32> {
        DirFd::new(open_seen(path, meta, 0)?)
    }

    /// `fchmod_opath()` for the directory at `path`, of which `meta` is
    /// what `lstat()` said. The descriptor is an `O_PATH` one: a directory
    /// whose mode is to be put right may be one that cannot be read yet.
    // port: src/basic/fs-util.c fchmod_opath partial
    pub(crate) fn chmod_seen(path: &Path, meta: &Metadata, mode: u32) -> Result<(), i32> {
        let dir = DirFd::new(open_seen(path, meta, O_PATH)?)?;
        fs::set_permissions(dir.path(), Permissions::from_mode(mode)).map_err(|e| errno(&e))
    }

    /// The directory itself, by its descriptor.
    pub(crate) fn path(&self) -> PathBuf {
        PathBuf::from(format!("/proc/self/fd/{}", self.0.as_raw_fd()))
    }

    /// The file in which the kernel says more about the descriptor.
    pub(crate) fn info_path(&self) -> PathBuf {
        PathBuf::from(format!("/proc/self/fdinfo/{}", self.0.as_raw_fd()))
    }

    /// What is called `name` in it.
    pub(crate) fn entry(&self, name: &OsStr) -> PathBuf {
        self.path().join(name)
    }

    /// The names in it and what they are, in the order `readdir()` gives
    /// them, and the error that ended the list if one did. An entry that is
    /// gone before its type was asked for is left out.
    pub(crate) fn list(&self) -> (Vec<(OsString, FileType)>, Result<(), i32>) {
        let mut out = Vec::new();
        let entries = match fs::read_dir(self.path()) {
            Ok(entries) => entries,
            Err(e) => return (out, Err(errno(&e))),
        };
        for entry in entries {
            match entry.and_then(|entry| Ok((entry.file_name(), entry.file_type()?))) {
                Ok(found) => out.push(found),
                Err(e) if errno(&e) == ENOENT => {}
                Err(e) => return (out, Err(errno(&e))),
            }
        }
        (out, Ok(()))
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]
pub(crate) mod tests {
    use super::*;
    use std::os::unix::fs::symlink;
    use std::process::Command;

    const ENOTDIR: i32 = 20;

    /// Run the test `name` of this crate again in a mount namespace of its
    /// own. False where that cannot be made.
    pub(crate) fn in_a_mount_namespace(name: &str) -> bool {
        for flags in [["--mount", "--propagation=private"].as_slice(), &["--user", "--map-root-user", "--mount"]] {
            let works = |c: &mut Command| c.output().is_ok_and(|o| o.status.success());
            if works(Command::new("unshare").args(flags).args(["mount", "-t", "tmpfs", "tmpfs", "/tmp"])) {
                let status = Command::new("unshare")
                    .args(flags)
                    .arg(std::env::current_exe().unwrap())
                    .args(["--exact", name, "--nocapture"])
                    .env("SD_TEST_MOUNT_NAMESPACE", "1")
                    .status()
                    .unwrap();
                assert!(status.success(), "{name} fails in a mount namespace");
                return true;
            }
        }
        false
    }

    struct Scratch(PathBuf);

    impl Scratch {
        fn new(tag: &str) -> Scratch {
            let dir = std::env::temp_dir().join(format!("sdox-{}-dirfd-{tag}", std::process::id()));
            let _ = fs::remove_dir_all(&dir);
            fs::create_dir_all(&dir).unwrap();
            Scratch(dir)
        }
    }

    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn names(dir: &DirFd) -> Vec<OsString> {
        let (entries, end) = dir.list();
        assert_eq!(end, Ok(()));
        entries.into_iter().map(|(name, _)| name).collect()
    }

    #[test]
    fn opens_directories_only() {
        let s = Scratch::new("open");
        let at = |name: &str| s.0.join(name);
        fs::create_dir(at("dir")).unwrap();
        fs::write(at("file"), "").unwrap();
        symlink("dir", at("link")).unwrap();
        symlink("file", at("link-to-file")).unwrap();
        assert!(DirFd::open(&at("dir")).is_ok() && DirFd::open(&at("link")).is_ok());
        assert!(DirFd::open_nofollow(&at("dir")).is_ok());
        let error = |r: Result<DirFd, i32>| r.map(|_| ()).unwrap_err();
        assert_eq!(error(DirFd::open_nofollow(&at("link"))), ELOOP);
        assert_eq!(error(DirFd::open_nofollow(&at("link-to-file"))), ELOOP);
        for name in ["file", "link-to-file"] {
            assert_eq!(error(DirFd::open(&at(name))), ENOTDIR);
        }
        assert_eq!(error(DirFd::open_nofollow(&at("file"))), ENOTDIR);
        assert_eq!((error(DirFd::open(&at("no"))), error(DirFd::open_nofollow(&at("no")))), (ENOENT, ENOENT));
        // One that may be read and not gone into.
        fs::set_permissions(at("dir"), fs::Permissions::from_mode(0o400)).unwrap();
        assert!(DirFd::open_nofollow(&at("dir")).is_ok());
    }

    /// The mode of a directory that nobody may read changes, and that of
    /// what a symlink in its place leads to does not.
    #[test]
    fn changes_the_mode_of_what_was_seen() {
        let s = Scratch::new("chmod");
        let at = |name: &str| s.0.join(name);
        let mode = |name: &str| fs::symlink_metadata(at(name)).unwrap().permissions().mode() & 0o7777;
        fs::create_dir(at("dir")).unwrap();
        fs::set_permissions(at("dir"), Permissions::from_mode(0o000)).unwrap();
        let seen = fs::symlink_metadata(at("dir")).unwrap();
        assert_eq!(DirFd::chmod_seen(&at("dir"), &seen, 0o755), Ok(()));
        assert_eq!(mode("dir"), 0o755);
        fs::rename(at("dir"), at("moved")).unwrap();
        fs::create_dir(at("outside")).unwrap();
        fs::set_permissions(at("outside"), Permissions::from_mode(0o700)).unwrap();
        symlink("outside", at("dir")).unwrap();
        assert_eq!(DirFd::chmod_seen(&at("dir"), &seen, 0o711), Err(ELOOP));
        assert_eq!((mode("outside"), mode("moved")), (0o700, 0o755));
    }

    /// A symlink takes the place of a directory after it was looked at, and
    /// after it was opened.
    #[test]
    fn a_symlink_in_its_place_is_not_gone_through() {
        let s = Scratch::new("swap");
        let at = |name: &str| s.0.join(name);
        for name in ["dir/mine", "outside/theirs"] {
            fs::create_dir(at(name).parent().unwrap()).unwrap();
            fs::write(at(name), "").unwrap();
        }
        let seen = fs::symlink_metadata(at("dir")).unwrap();
        let dir = DirFd::open_seen(&at("dir"), &seen).unwrap();
        fs::rename(at("dir"), at("moved")).unwrap();
        symlink("outside", at("dir")).unwrap();
        assert_eq!(DirFd::open_seen(&at("dir"), &seen).map(|_| ()), Err(ELOOP));
        assert_eq!(names(&dir), ["mine"]);
        assert_eq!(fs::remove_file(dir.entry(OsStr::new("theirs"))).unwrap_err().kind(), std::io::ErrorKind::NotFound);
        fs::remove_file(dir.entry(OsStr::new("mine"))).unwrap();
        assert!(at("outside/theirs").exists() && !at("moved/mine").exists());
    }
    /// Without `/proc` no directory is opened by its path instead.
    #[test]
    fn nothing_is_opened_without_proc() {
        if std::env::var_os("SD_TEST_MOUNT_NAMESPACE").is_none() {
            if !in_a_mount_namespace("dir_fd::tests::nothing_is_opened_without_proc") {
                eprintln!("no mount namespace can be made here, not opening directories without /proc");
            }
            return;
        }
        let s = Scratch::new("proc");
        assert!(DirFd::open(&s.0).is_ok());
        assert!(Command::new("mount").args(["-t", "tmpfs", "tmpfs", "/proc"]).status().unwrap().success());
        assert_eq!(DirFd::open(&s.0).map(|_| ()), Err(ENOSYS));
        assert_eq!(DirFd::open_nofollow(&s.0).map(|_| ()), Err(ENOSYS));
        let seen = fs::symlink_metadata(&s.0).unwrap();
        assert_eq!(DirFd::chmod_seen(&s.0, &seen, 0o700), Err(ENOSYS));
        assert_eq!(fs::symlink_metadata(&s.0).unwrap().mode(), seen.mode());
        assert!(Command::new("umount").arg("/proc").status().unwrap().success());
    }
}
