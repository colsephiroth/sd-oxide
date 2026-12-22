// SPDX-License-Identifier: LGPL-2.1-or-later
//! A device of systemd v263's `src/libsystemd/sd-device/sd-device.c`: made
//! from its path under `/sys`, with what its `uevent` file, its links and
//! its attributes say. [`crate::device`] has the decisions that need no
//! file; this module reads the files and keeps the device's state.
//!
//! A [`Device`] is upstream's `sd_device` as far as it is ported: the
//! syspath, the values of the uevent file, subsystem, driver, name and
//! number, the id, the parent, the cache of attribute values, and what
//! udev's database under `/run/udev/data` says about the device: its
//! properties, tags and device links, and when it was set up. Not there
//! yet: a device from its node under `/dev` or from a network interface, enumeration, the monitor, and
//! the C interface. Until that is there, nothing of this is exported from
//! `libsystemd.so.0`.
//!
//! Upstream keeps tags and device links in hash sets, whose order changes
//! from one process to the next. Here they are sorted, and so are the
//! lists in the properties `TAGS`, `CURRENT_TAGS` and `DEVLINKS`.
//!
//! The names of a device's attributes and its child devices are found
//! by reading its directory. They are kept sorted too.
//!
//! Besides its path, a device can be named by its device number, by
//! subsystem and name, and by its id; the id of a network interface is
//! not resolved yet.
//!
//! Paths are resolved by [`chase`], which follows upstream's `chase()`
//! step by step but by path, where upstream keeps a descriptor on each
//! directory it passes. The results are the same on a tree that nobody
//! changes meanwhile; a tree that changes under it can lead this code
//! somewhere upstream would not go.
//!
//! A [`Tree`] says where `/` is. The system's is the real one. A test
//! names a directory instead, which then stands for `/` as in a chroot;
//! everything in it counts as sysfs.
#![forbid(unsafe_code)]

use crate::device::{
    self, c_str, cache_key, make_relative, path_join, path_startswith, stripped, Implicit, Key, CHASE_MAX, E2BIG,
    EBADF, EBUSY, EFBIG, EINVAL, ELOOP, ENOANO, ENODATA, ENODEV, ENOENT, ENOMEM, ENOTDIR, ENXIO, EREMOTE, ESTALE,
    ETOOMANYREFS, READ_FULL_BYTES_MAX, READ_VIRTUAL_BYTES_MAX,
};
use crate::sys;
use sd_unit_file::parse::parse_boolean;
use sd_unit_file::path::{is_normalized, is_safe, extract_directory, extract_filename, find_first_component, simplify, Component};
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::fs::{DirEntry, ReadDir};
use std::io::{Read, Seek, SeekFrom};
use std::os::fd::AsRawFd;
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::os::unix::fs::{MetadataExt, OpenOptionsExt};
use std::path::PathBuf;

const EIO: i32 = 5;
const EACCES: i32 = 13;
const EPERM: i32 = 1;
const EINTR: i32 = 4;
const SYSFS_MAGIC: u64 = 0x6265_6572;
const AUTOFS_SUPER_MAGIC: u64 = 0x0187;
const O_PATH: i32 = 0o10000000;
const O_NOCTTY: i32 = 0o400;
const O_NOFOLLOW: i32 = 0o400000;

fn errno(e: &std::io::Error) -> i32 {
    e.raw_os_error().unwrap_or(EIO)
}

/// Where `/` is.
#[derive(Clone, Debug, Default)]
pub struct Tree {
    root: Option<PathBuf>,
}

impl Tree {
    /// The system's files.
    pub fn system() -> Tree {
        Tree { root: None }
    }

    /// A directory that stands for `/`, for tests: `/sys/x` is its
    /// `sys/x`, a link to `/y` leads to its `y`, and all of it counts as
    /// sysfs.
    pub fn at(root: PathBuf) -> Tree {
        Tree { root: Some(root) }
    }

    /// The file an absolute path names.
    fn real(&self, path: &[u8]) -> PathBuf {
        match &self.root {
            None => PathBuf::from(OsString::from_vec(path.to_vec())),
            Some(root) => {
                let mut p = root.clone().into_os_string().into_vec();
                p.extend_from_slice(path);
                PathBuf::from(OsString::from_vec(p))
            },
        }
    }

    /// `f_type` of the file system a path is on; of a link, where the
    /// link itself is.
    fn fs_type(&self, path: &[u8]) -> Result<u64, i32> {
        if self.root.is_some() {
            return Ok(SYSFS_MAGIC);
        }
        let file = std::fs::OpenOptions::new()
            .read(true)
            .custom_flags(O_PATH | O_NOFOLLOW)
            .open(self.real(path))
            .map_err(|e| errno(&e))?;
        let fd = sys::Fd::new(file.as_raw_fd()).ok_or(EBADF)?;
        sys::fstatfs_type(&fd)
    }
}

/// What [`chase`] found.
#[derive(Debug, PartialEq, Eq)]
pub struct Chased {
    /// The path without links, `.` and `..` in it.
    pub path: Vec<u8>,
    pub is_dir: bool,
}

/// `chase(path, NULL, flags, &ret_path, &fd)` with no flag or with
/// `CHASE_NO_AUTOFS` (`no_autofs`): the path that `path` leads to when
/// every link on the way is followed, which has to exist. A relative path
/// starts at the working directory. After `CHASE_MAX` steps it gives up
/// with `ELOOP`.
// port: src/basic/chase.c chase partial
// port: src/basic/chase.c chaseat partial
pub fn chase(tree: &Tree, path: &[u8], no_autofs: bool) -> Result<Chased, i32> {
    if path.is_empty() {
        return Err(EINVAL);
    }
    let absolute;
    let path = if path.first() == Some(&b'/') {
        path
    } else {
        // path_make_absolute_cwd()
        let cwd = std::env::current_dir().map_err(|e| errno(&e))?;
        absolute = path_join(cwd.as_os_str().as_bytes(), path);
        &absolute
    };
    // What chaseat() is given: the path after the root directory.
    let start = path.iter().position(|&c| c != b'/').unwrap_or(path.len());
    let rest = path.get(start..).unwrap_or_default();
    let must_be_dir = rest.ends_with(b"/")
        || rest.ends_with(b"/.")
        || rest == b"."
        || rest == b".."
        || rest.ends_with(b"/..");

    let mut todo = rest.to_vec();
    let mut done = b"/".to_vec();
    let mut is_dir = true;
    let mut steps = 0usize;
    loop {
        if steps > CHASE_MAX {
            return Err(ELOOP);
        }
        steps += 1;
        let (first, next) = match find_first_component(&todo, 0, true) {
            Component::Invalid => return Err(EINVAL),
            Component::End { .. } => break,
            Component::Found { start, len, next } => {
                (todo.get(start..start + len).unwrap_or_default().to_vec(), next)
            },
        };
        todo = todo.get(next..).unwrap_or_default().to_vec();

        // The directory the component is looked up in was opened as
        // whatever it is; a lookup in something else fails.
        if !is_dir {
            return Err(ENOTDIR);
        }
        if first == b".." {
            // At the top, going up changes nothing.
            if done != b"/" {
                // Upstream opens ".." in the directory, which needs the
                // permission to search it, like any other name in it.
                std::fs::symlink_metadata(tree.real(&path_join(&done, b".."))).map_err(|e| errno(&e))?;
                done = extract_directory(&done)?;
            }
            continue;
        }

        let child = path_join(&done, &first);
        let meta = std::fs::symlink_metadata(tree.real(&child)).map_err(|e| errno(&e))?;
        if no_autofs && tree.fs_type(&child) == Ok(AUTOFS_SUPER_MAGIC) {
            return Err(EREMOTE);
        }
        if meta.file_type().is_symlink() {
            let destination = std::fs::read_link(tree.real(&child)).map_err(|e| errno(&e))?.into_os_string().into_vec();
            if destination.is_empty() {
                return Err(EINVAL);
            }
            if destination.first() == Some(&b'/') {
                // An absolute destination: go on from the root.
                done = b"/".to_vec();
            }
            // What is left to do follows what the link says, from the
            // directory the link is in.
            todo = path_join(&destination, &todo);
            continue;
        }
        done = child;
        is_dir = meta.is_dir();
    }
    if must_be_dir && !is_dir {
        return Err(ENOTDIR);
    }
    Ok(Chased { path: done, is_dir })
}

/// `readlink_value()`: the last component of what a link points to.
/// `EINVAL` for a file that is no link.
// port: src/basic/fs-util.c readlink_value tested=device_differential
fn readlink_value(tree: &Tree, path: &[u8]) -> Result<Vec<u8>, i32> {
    let link = std::fs::read_link(tree.real(path)).map_err(|e| errno(&e))?.into_os_string().into_vec();
    let (start, len) = extract_filename(&link)?;
    if start + len < link.len() {
        // O_DIRECTORY: a slash, or a slash and a dot, after the name.
        return Err(EINVAL);
    }
    Ok(link.get(start..start + len).unwrap_or_default().to_vec())
}

/// `read_virtual_file_fd(fd, SIZE_MAX, &value, &size)`: what one `read()`
/// of a file of sysfs gives. A kernel attribute may answer a second
/// `read()` with a new value in place of the end of the file, so there is
/// one for the whole content, in a buffer of the size the file claims.
/// `EBADF` for anything but a regular file, `EFBIG` above
/// `READ_VIRTUAL_BYTES_MAX`.
// port: src/basic/fileio.c read_virtual_file_at partial
fn read_virtual_file(tree: &Tree, path: &[u8]) -> Result<Vec<u8>, i32> {
    let mut file = std::fs::OpenOptions::new()
        .read(true)
        .custom_flags(O_NOCTTY)
        .open(tree.real(path))
        .map_err(|e| errno(&e))?;
    let mut retries = 3;
    loop {
        let meta = file.metadata().map_err(|e| errno(&e))?;
        if !meta.is_file() {
            return Err(EBADF);
        }
        let size = if meta.len() > 0 && retries > 1 {
            if meta.len() > READ_VIRTUAL_BYTES_MAX {
                return Err(EFBIG);
            }
            retries -= 1;
            meta.len()
        } else if retries > 1 {
            // Small files say 0: a page first, the largest size at the
            // last try.
            retries = 1;
            4095
        } else {
            retries = 0;
            READ_VIRTUAL_BYTES_MAX
        };
        let size = usize::try_from(size).map_err(|_| EFBIG)?;
        // One byte more, to see whether there was more than expected.
        let mut buf = vec![0u8; size + 1];
        let n = loop {
            match file.read(&mut buf) {
                Ok(n) => break n,
                Err(e) if errno(&e) == EINTR => {},
                Err(e) => return Err(errno(&e)),
            }
        };
        if n <= size {
            buf.truncate(n);
            return Ok(buf);
        }
        if retries <= 0 {
            return Err(EFBIG);
        }
        file.seek(SeekFrom::Start(0)).map_err(|e| errno(&e))?;
    }
}

/// An attribute that was looked at: its content, or why there is none.
#[derive(Debug)]
struct Attr {
    value: Option<Vec<u8>>,
    error: i32,
}

/// `sd_device`
#[derive(Debug)]
pub struct Device {
    tree: Tree,
    /// Starts with `/sys/`.
    syspath: Vec<u8>,
    /// Name, and how many of its last characters are its number.
    sysname: Option<(Vec<u8>, usize)>,
    parent: Option<Box<Device>>,
    parent_set: bool,
    uevent_loaded: bool,
    subsystem: Option<Vec<u8>>,
    subsystem_set: bool,
    driver_subsystem: Option<Vec<u8>>,
    driver: Option<Vec<u8>>,
    driver_set: bool,
    devtype: Option<Vec<u8>>,
    devname: Option<Vec<u8>>,
    ifindex: i32,
    devnum: Option<(u32, u32)>,
    diskseq: u64,
    devmode: Option<u32>,
    devuid: Option<u32>,
    devgid: Option<u32>,
    device_id: Option<Vec<u8>>,
    /// In the order they were first set.
    properties: Vec<(Vec<u8>, Vec<u8>)>,
    /// By [`cache_key`].
    sysattrs: BTreeMap<Vec<u8>, Attr>,
    /// Counts the changes, so that an iteration notices one.
    properties_generation: u64,
    properties_iterator: (u64, usize),
    db_loaded: bool,
    is_initialized: bool,
    usec_initialized: u64,
    /// Sorted.
    all_tags: Vec<Vec<u8>>,
    current_tags: Vec<Vec<u8>>,
    tags_generation: u64,
    tags_outdated: bool,
    all_tags_iterator: (u64, usize),
    current_tags_iterator: (u64, usize),
    /// Sorted.
    devlinks: Vec<Vec<u8>>,
    devlinks_generation: u64,
    devlinks_outdated: bool,
    devlinks_iterator: (u64, usize),
    /// The names of the attributes, sorted.
    sysattr_names: Vec<Vec<u8>>,
    sysattrs_read: bool,
    sysattrs_iterator: usize,
    /// The devices below this one, by their path from it, sorted.
    children: Vec<(Vec<u8>, Device)>,
    children_enumerated: bool,
    children_iterator: usize,
}

impl Device {
    /// `sd_device_new_from_syspath()`: the device a path under `/sys`
    /// names, also through links. `EINVAL` for a path elsewhere,
    /// `ENODEV` where there is no device.
    // port: src/libsystemd/sd-device/sd-device.c sd_device_new_from_syspath tested=device_differential
    // port: src/libsystemd/sd-device/sd-device.c device_new_from_syspath partial
    // port: src/libsystemd/sd-device/sd-device.c device_new_aux tested=device_differential
    pub fn new_from_syspath(tree: &Tree, syspath: &[u8]) -> Result<Device, i32> {
        if path_startswith(syspath, b"/sys/").is_none() {
            return Err(EINVAL);
        }
        let mut device = Device {
            tree: tree.clone(),
            syspath: Vec::new(),
            sysname: None,
            parent: None,
            parent_set: false,
            uevent_loaded: false,
            subsystem: None,
            subsystem_set: false,
            driver_subsystem: None,
            driver: None,
            driver_set: false,
            devtype: None,
            devname: None,
            ifindex: 0,
            devnum: None,
            diskseq: 0,
            devmode: None,
            devuid: None,
            devgid: None,
            device_id: None,
            properties: Vec::new(),
            sysattrs: BTreeMap::new(),
            properties_generation: 0,
            properties_iterator: (0, 0),
            db_loaded: false,
            is_initialized: false,
            usec_initialized: 0,
            all_tags: Vec::new(),
            current_tags: Vec::new(),
            tags_generation: 0,
            tags_outdated: false,
            all_tags_iterator: (0, 0),
            current_tags_iterator: (0, 0),
            devlinks: Vec::new(),
            devlinks_generation: 0,
            devlinks_outdated: false,
            devlinks_iterator: (0, 0),
            sysattr_names: Vec::new(),
            sysattrs_read: false,
            sysattrs_iterator: 0,
            children: Vec::new(),
            children_enumerated: false,
            children_iterator: 0,
        };
        device.set_syspath(syspath)?;
        Ok(device)
    }

    /// `sd_device_new_from_devnum()`: the block (`b`) or character (`c`)
    /// device with this major and minor number.
    // port: src/libsystemd/sd-device/sd-device.c sd_device_new_from_devnum tested=device_differential
    pub fn new_from_devnum(tree: &Tree, kind: u8, devnum: (u32, u32)) -> Result<Device, i32> {
        match kind {
            b'b' => Device::new_from_mode_and_devnum(tree, true, devnum),
            b'c' => Device::new_from_mode_and_devnum(tree, false, devnum),
            _ => Err(EINVAL),
        }
    }

    /// `device_new_from_mode_and_devnum()`, for the two kinds of device
    /// node: what `/sys/dev/block` or `/sys/dev/char` names, if it has
    /// this number and is a block device or not as asked.
    // port: src/libsystemd/sd-device/sd-device.c device_new_from_mode_and_devnum partial
    fn new_from_mode_and_devnum(tree: &Tree, block: bool, devnum: (u32, u32)) -> Result<Device, i32> {
        if devnum.0 == 0 {
            return Err(ENODEV);
        }
        let kind = if block { "block" } else { "char" };
        let syspath = format!("/sys/dev/{kind}/{}:{}", devnum.0, devnum.1);
        let mut device = Device::new_from_syspath(tree, syspath.as_bytes())?;
        match device.devnum() {
            Err(ENOENT) => return Err(ENXIO),
            Err(e) => return Err(e),
            Ok(n) if n != devnum => return Err(ENXIO),
            Ok(_) => {},
        }
        if device.in_subsystem(b"block")? != block {
            return Err(ENXIO);
        }
        Ok(device)
    }

    /// `device_new_from_path_join()`: the device at a path made of
    /// `parts`, if there is one and it has this subsystem and name. A
    /// second device found for the same pair must be the first one.
    // port: src/libsystemd/sd-device/sd-device.c device_new_from_path_join tested=device_differential
    fn new_from_path_join(
        found: &mut Option<Device>,
        tree: &Tree,
        subsystem: Option<&[u8]>,
        driver_subsystem: Option<&[u8]>,
        sysname: &[u8],
        parts: &[&[u8]],
    ) -> Result<(), i32> {
        let mut path: Vec<u8> = Vec::new();
        for part in parts {
            path = if path.is_empty() { part.to_vec() } else { path_join(&path, part) };
        }
        let mut new = match Device::new_from_syspath(tree, &path) {
            Err(ENODEV) => return Ok(()),
            Err(e) => return Err(e),
            Ok(d) => d,
        };
        if !new.in_subsystem_or_none(subsystem)? {
            return Ok(());
        }
        if new.driver_subsystem().ok() != driver_subsystem {
            return Ok(());
        }
        if new.sysname()? != sysname {
            return Ok(());
        }
        match found {
            None => *found = Some(new),
            Some(first) => {
                if first.devpath() != new.devpath() {
                    return Err(ETOOMANYREFS);
                }
            },
        }
        Ok(())
    }

    /// `sd_device_new_from_subsystem_sysname()`: the device of this name
    /// in this subsystem, looked for under `/sys/bus`, `/sys/class` and
    /// `/sys/firmware`; and the subsystems, modules and drivers
    /// themselves, as `subsystem`, `module` and `drivers`. `ENODEV` if
    /// there is none.
    // port: src/libsystemd/sd-device/sd-device.c sd_device_new_from_subsystem_sysname tested=device_differential
    pub fn new_from_subsystem_sysname(tree: &Tree, subsystem: &[u8], sysname: &[u8]) -> Result<Device, i32> {
        if !is_normalized(subsystem) || !is_normalized(sysname) {
            return Err(EINVAL);
        }
        let name = device::replace_char(sysname, b'/', b'!');
        let mut found: Option<Device> = None;
        if subsystem == b"subsystem" {
            for dir in [&b"/sys/bus/"[..], b"/sys/class/"] {
                Device::new_from_path_join(&mut found, tree, Some(subsystem), None, sysname, &[dir, &name])?;
            }
        } else if subsystem == b"module" {
            Device::new_from_path_join(&mut found, tree, Some(subsystem), None, sysname, &[b"/sys/module/", &name])?;
        } else if subsystem == b"drivers" {
            // "SUBSYSTEM:DRIVER"
            if let Some((colon, rest)) = device::split_colon(&name) {
                let of = name.get(..colon).unwrap_or_default();
                let driver = name.get(rest..).unwrap_or_default();
                if driver == b"drivers" {
                    // The directory of the drivers itself.
                    let parts: [&[u8]; 3] = [b"/sys/bus/", of, b"/drivers"];
                    Device::new_from_path_join(&mut found, tree, Some(subsystem), Some(of), b"drivers", &parts)?;
                } else {
                    let parts: [&[u8]; 4] = [b"/sys/bus/", of, b"/drivers/", driver];
                    let wanted = sysname.get(rest..).unwrap_or_default();
                    Device::new_from_path_join(&mut found, tree, Some(subsystem), Some(of), wanted, &parts)?;
                }
            }
        }
        let parts: [&[u8]; 4] = [b"/sys/bus/", subsystem, b"/devices/", &name];
        Device::new_from_path_join(&mut found, tree, Some(subsystem), None, sysname, &parts)?;
        let parts: [&[u8]; 3] = [b"/sys/class/", subsystem, &name];
        Device::new_from_path_join(&mut found, tree, Some(subsystem), None, sysname, &parts)?;
        // Devices under /sys/firmware have no subsystem.
        let parts: [&[u8]; 3] = [b"/sys/firmware/", subsystem, &name];
        Device::new_from_path_join(&mut found, tree, None, None, sysname, &parts)?;
        found.ok_or(ENODEV)
    }

    /// `sd_device_new_from_device_id()`: the device an id of
    /// `sd_device_get_device_id()` names: `b8:1`, `c4:64`,
    /// `+SUBSYSTEM:NAME`.
    ///
    /// Not there yet: `n3`, the id of a network interface, which is
    /// resolved by asking the kernel for the interface's name. A
    /// well-formed, in-range index gives `EOPNOTSUPP` here; a malformed
    /// or out-of-range one is `EINVAL` or `ERANGE`, as in 263, because
    /// `parse_ifindex()` runs before the kernel would be asked.
    // port: src/libsystemd/sd-device/sd-device.c sd_device_new_from_device_id partial
    pub fn new_from_device_id(tree: &Tree, id: &[u8]) -> Result<Device, i32> {
        let rest = id.get(1..).unwrap_or_default();
        match id.first() {
            Some(&kind @ (b'b' | b'c')) => {
                let devnum = device::parse_devnum_pair(rest)?;
                Device::new_from_devnum(tree, kind, devnum)
            },
            Some(b'n') => {
                // 263 parses the index, then resolves it with
                // sd_device_new_from_ifindex(). The resolve is not ported,
                // so reject a bad index here and give EOPNOTSUPP for a good
                // one.
                device::parse_ifindex(rest)?;
                Err(EOPNOTSUPP)
            },
            Some(b'+') => {
                let (colon, name) = device::split_colon(rest).ok_or(EINVAL)?;
                let subsystem = rest.get(..colon).unwrap_or_default();
                // The id has the directory's name; the name of the
                // device has slashes where that has "!".
                let sysname = device::replace_char(rest.get(name..).unwrap_or_default(), b'!', b'/');
                Device::new_from_subsystem_sysname(tree, subsystem, &sysname)
            },
            _ => Err(EINVAL),
        }
    }

    /// `device_set_syspath(device, syspath, verify = true)`
    // port: src/libsystemd/sd-device/sd-device.c device_set_syspath partial
    fn set_syspath(&mut self, given: &[u8]) -> Result<(), i32> {
        // The path may be a link from outside of /sys, so links are
        // followed first.
        let chased = match chase(&self.tree, given, false) {
            Err(ENOENT) => return Err(ENODEV),
            Err(e) => return Err(e),
            Ok(c) => c,
        };
        let mut syspath = chased.path;
        if path_startswith(&syspath, b"/sys").is_none() {
            // /sys may itself be a link to where sysfs is mounted.
            let real_sys = chase(&self.tree, b"/sys", false)?.path;
            let Some(rest) = path_startswith(&syspath, &real_sys) else {
                return Err(ENODEV);
            };
            syspath = simplify(&path_join(b"/sys", rest));
        }

        if path_startswith(&syspath, b"/sys/devices/").is_some() {
            // A proper device has a uevent file.
            match std::fs::metadata(self.tree.real(&path_join(&syspath, b"uevent"))) {
                Ok(_) => {},
                Err(e) if errno(&e) == ENOENT || errno(&e) == ENOTDIR => return Err(ENODEV),
                Err(e) => return Err(errno(&e)),
            }
        } else if !chased.is_dir {
            // Anything else only has to be a directory.
            return Err(ENODEV);
        }

        // Only sysfs has devices: not /sys/fs/cgroup and the like.
        let verify = match sys::secure_env(c"SYSTEMD_DEVICE_VERIFY_SYSFS") {
            None => true,
            Some(v) => parse_boolean(&v) != Some(false),
        };
        if verify && self.tree.fs_type(&syspath)? != SYSFS_MAGIC {
            return Err(ENODEV);
        }

        let devpath = syspath.get(4..).unwrap_or_default().to_vec();
        if devpath.first() != Some(&b'/') {
            // "/sys" alone is no device.
            return Err(ENODEV);
        }
        self.add_property(b"DEVPATH", Some(&devpath))?;
        self.syspath = syspath;
        self.sysname = None;
        Ok(())
    }

    /// `device_add_property_internal()`: sets a property, or removes it
    /// with no value or an empty one. `EINVAL` for a name or value the
    /// database could not hold.
    // port: src/libsystemd/sd-device/sd-device.c device_add_property_aux partial
    fn add_property(&mut self, key: &[u8], value: Option<&[u8]>) -> Result<(), i32> {
        let value = value.unwrap_or_default();
        if !device::property_is_valid(key, value) {
            return Err(EINVAL);
        }
        let at = self.properties.iter().position(|(k, _)| k == key);
        match (at, value.is_empty()) {
            (Some(i), true) => {
                self.properties.remove(i);
            },
            (Some(i), false) => {
                if let Some(p) = self.properties.get_mut(i) {
                    p.1 = value.to_vec();
                }
            },
            (None, true) => {},
            (None, false) => self.properties.push((key.to_vec(), value.to_vec())),
        }
        self.properties_generation += 1;
        Ok(())
    }

    /// `sd_device_get_syspath()`
    // port: src/libsystemd/sd-device/sd-device.c sd_device_get_syspath tested=device_differential
    pub fn syspath(&self) -> &[u8] {
        &self.syspath
    }

    /// `sd_device_get_devpath()`: the syspath without `/sys`.
    // port: src/libsystemd/sd-device/sd-device.c sd_device_get_devpath tested=device_differential
    pub fn devpath(&self) -> &[u8] {
        self.syspath.get(4..).unwrap_or_default()
    }

    // -----------------------------------------------------------------
    // Attributes.
    // -----------------------------------------------------------------

    /// `device_cache_sysattr_value_full()`
    // port: src/libsystemd/sd-device/sd-device.c device_cache_sysattr_value_full partial
    fn cache(&mut self, key: &[u8], value: Option<Vec<u8>>, error: i32) {
        // ENOANO says "not read yet" here, so it cannot be a cached error.
        let error = if error == ENOANO { ESTALE } else { error };
        self.sysattrs.insert(cache_key(key), Attr { value, error });
    }

    /// `device_get_cached_sysattr_value()`: `ENOANO` for an attribute
    /// that was not looked at yet.
    // port: src/libsystemd/sd-device/sd-device.c device_get_cached_sysattr_value tested=device_differential
    fn cached(&self, key: &[u8]) -> Result<&[u8], i32> {
        match self.sysattrs.get(&cache_key(key)) {
            None => Err(ENOANO),
            Some(Attr { value: None, error }) => Err(*error),
            Some(Attr { value: Some(v), .. }) => Ok(v),
        }
    }

    /// `device_chase(device, path, CHASE_PREFIX_ROOT, &resolved, &fd)`:
    /// the file a path under the device names, links followed, and how to
    /// write it relative to the device. `EINVAL` when it leaves `/sys`.
    // port: src/libsystemd/sd-device/sd-device.c device_chase partial
    fn chase_attr(&self, path: &[u8]) -> Result<(Vec<u8>, Vec<u8>), i32> {
        let prefixed = path_join(&self.syspath, path);
        let resolved = chase(&self.tree, &prefixed, true)?.path;
        if path_startswith(&resolved, b"/sys/").is_none() {
            return Err(EINVAL);
        }
        let relative = make_relative(&self.syspath, &resolved)?;
        Ok((resolved, relative))
    }

    /// Reads an attribute into the cache, unless it is there, and returns
    /// the key it is cached under.
    // port: src/libsystemd/sd-device/sd-device.c sd_device_get_sysattr_value_with_size tested=device_differential
    fn load_sysattr(&mut self, sysattr: &[u8]) -> Result<Vec<u8>, i32> {
        match self.cached(sysattr) {
            Err(ENOANO) => {},
            Err(e) => return Err(e),
            Ok(_) => return Ok(sysattr.to_vec()),
        }

        // Some links are values: the last component of where they point
        // is the driver, the subsystem, the module. The path is not shown.
        let mut key = sysattr.to_vec();
        let mut result: Result<Vec<u8>, i32> = Err(EINVAL);
        let mut done = false;
        if sysattr == b"driver" || sysattr == b"subsystem" || sysattr == b"module" {
            result = readlink_value(&self.tree, &path_join(&self.syspath, sysattr));
            // EINVAL: no link.
            done = result != Err(EINVAL);
        }
        if !done {
            result = match self.chase_attr(sysattr) {
                Err(e) => Err(e),
                Ok((resolved, relative)) => {
                    // The same file may have been read under another name.
                    match self.cached(&relative) {
                        Err(ENOANO) => {},
                        Err(e) => return Err(e),
                        Ok(_) => return Ok(relative),
                    }
                    key = relative;
                    read_virtual_file(&self.tree, &resolved)
                },
            };
        }
        match result {
            // Running out of memory may pass; it is not remembered.
            Err(ENOMEM) => Err(ENOMEM),
            Err(e) => {
                self.cache(&key, None, e);
                Err(e)
            },
            Ok(value) => {
                self.cache(&key, Some(value), 0);
                Ok(key)
            },
        }
    }

    /// `sd_device_get_sysattr_value_with_size()`: the content of an
    /// attribute, which is a file under the device, as it is. An error is
    /// remembered like a value: the file is not looked at again.
    pub fn sysattr_value_with_size(&mut self, sysattr: &[u8]) -> Result<&[u8], i32> {
        let key = self.load_sysattr(sysattr)?;
        self.cached(&key)
    }

    /// `sd_device_get_sysattr_value()`: the content of an attribute as a
    /// string, without the line ends after it.
    // port: src/libsystemd/sd-device/sd-device.c sd_device_get_sysattr_value tested=device_differential
    pub fn sysattr_value(&mut self, sysattr: &[u8]) -> Result<&[u8], i32> {
        let key = self.load_sysattr(sysattr)?;
        self.cached(&key).map(stripped)
    }

    /// `device_get_sysattr_safe_string()`: an attribute that is used as a
    /// name. `ENXIO` when it has control characters or is not UTF-8.
    // port: src/libsystemd/sd-device/sd-device.c device_get_sysattr_safe_string tested=device_differential
    fn sysattr_safe_string(&mut self, sysattr: &[u8]) -> Result<Vec<u8>, i32> {
        let value = self.sysattr_value(sysattr)?;
        if !device::string_is_safe(value, true, true) {
            return Err(ENXIO);
        }
        Ok(value.to_vec())
    }

    // -----------------------------------------------------------------
    // The uevent file.
    // -----------------------------------------------------------------

    /// `device_set_subsystem()`
    // port: src/libsystemd/sd-device/sd-device.c device_set_subsystem tested=device_differential
    fn set_subsystem(&mut self, subsystem: Option<&[u8]>) -> Result<(), i32> {
        self.add_property(b"SUBSYSTEM", subsystem)?;
        self.subsystem_set = true;
        self.subsystem = subsystem.map(<[u8]>::to_vec);
        Ok(())
    }

    /// `device_set_drivers_subsystem()`
    fn set_drivers_subsystem(&mut self) -> Result<(), i32> {
        let subsystem = device::drivers_subsystem(self.devpath())?;
        self.set_subsystem(Some(b"drivers"))?;
        self.driver_subsystem = Some(subsystem);
        Ok(())
    }

    /// `device_set_driver()`
    // port: src/libsystemd/sd-device/sd-device.c device_set_driver tested=device_differential
    fn set_driver(&mut self, driver: Option<&[u8]>) -> Result<(), i32> {
        self.add_property(b"DRIVER", driver)?;
        self.driver_set = true;
        self.driver = driver.map(<[u8]>::to_vec);
        Ok(())
    }

    /// `device_set_devtype()`
    // port: src/libsystemd/sd-device/sd-device.c device_set_devtype tested=device_differential
    fn set_devtype(&mut self, value: &[u8]) -> Result<(), i32> {
        self.add_property(b"DEVTYPE", Some(value))?;
        self.devtype = Some(value.to_vec());
        Ok(())
    }

    /// `device_set_ifindex()`
    // port: src/libsystemd/sd-device/sd-device.c device_set_ifindex tested=device_differential
    fn set_ifindex(&mut self, value: &[u8]) -> Result<(), i32> {
        let ifindex = device::parse_ifindex(value)?;
        self.add_property(b"IFINDEX", Some(value))?;
        self.ifindex = ifindex;
        Ok(())
    }

    /// `device_set_devname()`
    // port: src/libsystemd/sd-device/sd-device.c device_set_devname tested=device_differential
    fn set_devname(&mut self, value: &[u8]) -> Result<(), i32> {
        let name = device::mangle_devname(value)?;
        self.add_property(b"DEVNAME", Some(&name))?;
        self.devname = Some(name);
        Ok(())
    }

    /// One line of the uevent file. An error leaves the line without
    /// effect.
    fn uevent_line(
        &mut self,
        key: &[u8],
        value: &[u8],
        major: &mut Option<Vec<u8>>,
        minor: &mut Option<Vec<u8>>,
    ) -> Result<(), i32> {
        match device::uevent_key(key) {
            Key::Subsystem => self.set_subsystem(Some(value)),
            Key::Devtype => self.set_devtype(value),
            Key::Ifindex => self.set_ifindex(value),
            Key::Devname => self.set_devname(value),
            Key::Devuid => {
                let uid = device::parse_devid(value)?;
                self.add_property(b"DEVUID", Some(value))?;
                self.devuid = Some(uid);
                Ok(())
            },
            Key::Devgid => {
                let gid = device::parse_devid(value)?;
                self.add_property(b"DEVGID", Some(value))?;
                self.devgid = Some(gid);
                Ok(())
            },
            Key::Devmode => {
                let mode = device::parse_devmode(value)?;
                self.add_property(b"DEVMODE", Some(value))?;
                self.devmode = Some(mode);
                Ok(())
            },
            Key::Diskseq => {
                let diskseq = device::parse_diskseq(value)?;
                self.add_property(b"DISKSEQ", Some(value))?;
                self.diskseq = diskseq;
                Ok(())
            },
            Key::Driver => self.set_driver(Some(value)),
            Key::Major => {
                *major = Some(value.to_vec());
                Ok(())
            },
            Key::Minor => {
                *minor = Some(value.to_vec());
                Ok(())
            },
            Key::Other => self.add_property(key, Some(value)),
        }
    }

    /// `device_read_uevent_file()`: reads the uevent file once. A file
    /// that is not there, or may not be read, is like an empty one. Any
    /// other failure is returned, but only the first time: after it the
    /// device goes on without the file's values, as upstream's does.
    // port: src/libsystemd/sd-device/sd-device.c device_read_uevent_file tested=device_differential
    fn read_uevent_file(&mut self) -> Result<(), i32> {
        if self.uevent_loaded {
            return Ok(());
        }
        self.uevent_loaded = true;

        let uevent = match self.sysattr_value(b"uevent") {
            Err(EACCES | EPERM | ENODEV | ENXIO | ENOENT) => return Ok(()),
            Err(e) => return Err(e),
            Ok(v) => v.to_vec(),
        };
        let (mut major, mut minor) = (None, None);
        for (start, end) in device::lines(&uevent) {
            let line = uevent.get(start..end).unwrap_or_default();
            let Some(eq) = device::split_line(line) else {
                continue;
            };
            let (key, value) = (line.get(..eq).unwrap_or_default(), line.get(eq + 1..).unwrap_or_default());
            // A line that cannot be used is left out.
            let _ = self.uevent_line(key, value, &mut major, &mut minor);
        }
        if let Some(major) = major {
            if let Ok(Some(devnum)) = device::parse_devnum(&major, minor.as_deref()) {
                if self.add_property(b"MAJOR", Some(&major)).is_ok()
                    && minor.as_ref().is_none_or(|m| self.add_property(b"MINOR", Some(m)).is_ok())
                {
                    self.devnum = Some(devnum);
                }
            }
        }
        if self.in_subsystem(b"drivers") == Ok(true) {
            let _ = self.set_drivers_subsystem();
        }
        Ok(())
    }

    // -----------------------------------------------------------------
    // What a device is.
    // -----------------------------------------------------------------

    fn load_subsystem(&mut self) -> Result<(), i32> {
        self.read_uevent_file()?;
        if self.subsystem_set {
            return Ok(());
        }
        match self.sysattr_safe_string(b"subsystem") {
            Ok(subsystem) => self.set_subsystem(Some(&subsystem)),
            Err(ENOENT) => match device::implicit_subsystem(self.devpath()) {
                Implicit::Module => self.set_subsystem(Some(b"module")),
                Implicit::Drivers => self.set_drivers_subsystem(),
                Implicit::Subsystem => self.set_subsystem(Some(b"subsystem")),
                Implicit::None => self.set_subsystem(None),
            },
            Err(e) => Err(e),
        }
    }

    /// `sd_device_get_subsystem()`: the last component of where the
    /// `subsystem` link points, or what the uevent file or the path
    /// says. `ENOENT` for a device without one.
    pub fn subsystem(&mut self) -> Result<&[u8], i32> {
        self.load_subsystem()?;
        self.subsystem.as_deref().ok_or(ENOENT)
    }

    /// `device_in_subsystem()`
    fn in_subsystem(&mut self, subsystem: &[u8]) -> Result<bool, i32> {
        self.in_subsystem_or_none(Some(subsystem))
    }

    /// `device_in_subsystem()` with one subsystem, or with none: then it
    /// asks whether the device has no subsystem.
    // port: src/libsystemd/sd-device/device-util.c device_in_subsystem_strv partial
    fn in_subsystem_or_none(&mut self, subsystem: Option<&[u8]>) -> Result<bool, i32> {
        match self.subsystem() {
            Err(ENOENT) => Ok(subsystem.is_none()),
            Err(e) => Err(e),
            Ok(s) => Ok(Some(s) == subsystem),
        }
    }

    /// `sd_device_get_driver_subsystem()`: for a driver, the subsystem it
    /// belongs to. `ENOENT` for any other device.
    ///
    /// `EINVAL` where the device is in `drivers` and no subsystem is
    /// known for it.
    // port: src/libsystemd/sd-device/sd-device.c sd_device_get_driver_subsystem tested=device_differential
    pub fn driver_subsystem(&mut self) -> Result<&[u8], i32> {
        if !self.in_subsystem(b"drivers")? {
            return Err(ENOENT);
        }
        self.driver_subsystem.as_deref().ok_or(EINVAL)
    }

    /// `sd_device_get_devtype()`
    // port: src/libsystemd/sd-device/sd-device.c sd_device_get_devtype tested=device_differential
    pub fn devtype(&mut self) -> Result<&[u8], i32> {
        self.read_uevent_file()?;
        self.devtype.as_deref().ok_or(ENOENT)
    }

    /// `device_is_devtype()`
    // port: src/libsystemd/sd-device/device-util.c device_is_devtype tested=device_differential
    fn is_devtype(&mut self, devtype: Option<&[u8]>) -> Result<bool, i32> {
        match self.devtype() {
            Err(ENOENT) => Ok(devtype.is_none()),
            Err(e) => Err(e),
            Ok(s) => Ok(Some(s) == devtype),
        }
    }

    /// `device_is_subsystem_devtype()`
    // port: src/libsystemd/sd-device/device-util.c device_is_subsystem_devtype tested=device_differential
    fn is_subsystem_devtype(&mut self, subsystem: &[u8], devtype: Option<&[u8]>) -> Result<bool, i32> {
        if !self.in_subsystem(subsystem)? {
            return Ok(false);
        }
        if devtype.is_none() {
            return Ok(true);
        }
        self.is_devtype(devtype)
    }

    /// `sd_device_get_devnum()`: major and minor of the device node.
    // port: src/libsystemd/sd-device/sd-device.c sd_device_get_devnum tested=device_differential
    pub fn devnum(&mut self) -> Result<(u32, u32), i32> {
        self.read_uevent_file()?;
        self.devnum.ok_or(ENOENT)
    }

    /// `sd_device_get_driver()`: the last component of where the `driver`
    /// link points, or what the uevent file says.
    // port: src/libsystemd/sd-device/sd-device.c sd_device_get_driver tested=device_differential
    pub fn driver(&mut self) -> Result<&[u8], i32> {
        self.read_uevent_file()?;
        if !self.driver_set {
            let driver = match self.sysattr_safe_string(b"driver") {
                Ok(d) => Some(d),
                Err(ENOENT) => None,
                Err(e) => return Err(e),
            };
            self.set_driver(driver.as_deref())?;
        }
        self.driver.as_deref().ok_or(ENOENT)
    }

    /// `sd_device_get_devname()`: the device node, under `/dev`.
    // port: src/libsystemd/sd-device/sd-device.c sd_device_get_devname tested=device_differential
    pub fn devname(&mut self) -> Result<&[u8], i32> {
        self.read_uevent_file()?;
        self.devname.as_deref().ok_or(ENOENT)
    }

    /// `sd_device_get_ifindex()`
    // port: src/libsystemd/sd-device/sd-device.c sd_device_get_ifindex tested=device_differential
    pub fn ifindex(&mut self) -> Result<i32, i32> {
        self.read_uevent_file()?;
        if self.ifindex <= 0 {
            return Err(ENOENT);
        }
        Ok(self.ifindex)
    }

    /// `sd_device_get_diskseq()`
    // port: src/libsystemd/sd-device/sd-device.c sd_device_get_diskseq tested=device_differential
    pub fn diskseq(&mut self) -> Result<u64, i32> {
        self.read_uevent_file()?;
        if self.diskseq == 0 {
            return Err(ENOENT);
        }
        Ok(self.diskseq)
    }

    fn load_sysname(&mut self) -> Result<(), i32> {
        if self.sysname.is_none() {
            self.sysname = Some(device::sysname(self.devpath())?);
        }
        Ok(())
    }

    /// `sd_device_get_sysname()`: the last component of the path, with
    /// `/` for each `!`.
    // port: src/libsystemd/sd-device/sd-device.c sd_device_get_sysname tested=device_differential
    pub fn sysname(&mut self) -> Result<&[u8], i32> {
        self.load_sysname()?;
        self.sysname.as_ref().map(|(name, _)| name.as_slice()).ok_or(EINVAL)
    }

    /// `sd_device_get_sysnum()`: the digits the name ends in. `ENOENT`
    /// when there are none, or nothing else.
    // port: src/libsystemd/sd-device/sd-device.c sd_device_get_sysnum tested=device_differential
    pub fn sysnum(&mut self) -> Result<&[u8], i32> {
        self.load_sysname()?;
        match &self.sysname {
            Some((name, digits)) if *digits > 0 => Ok(name.get(name.len() - digits..).unwrap_or_default()),
            _ => Err(ENOENT),
        }
    }

    /// `sd_device_get_device_id()`: the name of the device in the udev
    /// database: `b8:1` or `c4:64` for a device node, `n3` for a network
    /// interface, else `+SUBSYSTEM:NAME`.
    pub fn device_id(&mut self) -> Result<&[u8], i32> {
        if self.device_id.is_none() {
            let id = if let Ok((major, minor)) = self.devnum() {
                let block = self.in_subsystem(b"block")?;
                device::id_of_devnum(block, major, minor)
            } else if let Ok(ifindex) = self.ifindex() {
                device::id_of_ifindex(ifindex)
            } else {
                // Not the sysname: that has its `!` translated.
                let name = device::devpath_filename(self.devpath())?;
                if self.in_subsystem(b"drivers")? {
                    let Some(subsystem) = self.driver_subsystem.as_deref() else {
                        return Err(EINVAL);
                    };
                    device::id_of_name(Some(subsystem), b"", &name)
                } else {
                    let subsystem = self.subsystem()?.to_vec();
                    device::id_of_name(None, &subsystem, &name)
                }
            };
            self.device_id = Some(device::id_checked(id)?);
        }
        self.device_id.as_deref().ok_or(EINVAL)
    }

    /// `device_new_from_child()`: the device of the nearest directory
    /// above that is one.
    // port: src/libsystemd/sd-device/sd-device.c device_new_from_child tested=device_differential
    fn new_from_child(&self) -> Result<Device, i32> {
        let mut path = self.syspath.clone();
        loop {
            path = extract_directory(&path)?;
            if simplify(&path) == b"/sys" {
                return Err(ENODEV);
            }
            match Device::new_from_syspath(&self.tree, &path) {
                Err(ENODEV) => {},
                other => return other,
            }
        }
    }

    /// `sd_device_get_parent()`: `ENOENT` for a device that has none.
    // port: src/libsystemd/sd-device/sd-device.c sd_device_get_parent tested=device_differential
    pub fn parent(&mut self) -> Result<&mut Device, i32> {
        if !self.parent_set {
            match self.new_from_child() {
                Ok(parent) => self.parent = Some(Box::new(parent)),
                Err(ENODEV) => {},
                Err(e) => return Err(e),
            }
            self.parent_set = true;
        }
        self.parent.as_deref_mut().ok_or(ENOENT)
    }

    /// `sd_device_get_parent_with_subsystem_devtype()`: the nearest
    /// device above that is in a subsystem and, when one is given, of a
    /// type.
    // port: src/libsystemd/sd-device/sd-device.c sd_device_get_parent_with_subsystem_devtype tested=device_differential
    pub fn parent_with_subsystem_devtype(&mut self, subsystem: &[u8], devtype: Option<&[u8]>) -> Result<&mut Device, i32> {
        // How far up it is, then the way again: a borrow cannot be both
        // looked at and returned in one loop.
        let mut depth = 0usize;
        {
            let mut device = &mut *self;
            loop {
                device = device.parent()?;
                depth += 1;
                if device.is_subsystem_devtype(subsystem, devtype)? {
                    break;
                }
            }
        }
        let mut device = self;
        for _ in 0..depth {
            device = device.parent()?;
        }
        Ok(device)
    }

    // -----------------------------------------------------------------------
    // The udev database.
    // -----------------------------------------------------------------------

    /// `device_add_tag()`
    // port: src/libsystemd/sd-device/sd-device.c device_add_tag tested=device_differential
    fn add_tag(&mut self, tag: &[u8], both: bool) -> Result<(), i32> {
        if !device::is_valid_tag(tag) {
            return Err(EINVAL);
        }
        insert_sorted(&mut self.all_tags, tag);
        if both {
            insert_sorted(&mut self.current_tags, tag);
        }
        self.tags_generation += 1;
        self.tags_outdated = true;
        Ok(())
    }

    /// `device_add_devlink()`
    // port: src/libsystemd/sd-device/sd-device.c device_add_devlink partial
    fn add_devlink(&mut self, devlink: &[u8]) -> Result<(), i32> {
        let name = device::mangle_devname(devlink)?;
        insert_sorted(&mut self.devlinks, &name);
        self.devlinks_generation += 1;
        self.devlinks_outdated = true;
        Ok(())
    }

    /// `handle_db_line()`: one entry of the database file. The priority
    /// of the device links (`L`) and the version of the database (`V`)
    /// have no reader here yet.
    // port: src/libsystemd/sd-device/sd-device.c handle_db_line partial
    fn db_line(&mut self, key: u8, value: &[u8]) -> Result<(), i32> {
        match key {
            b'G' | b'Q' => self.add_tag(value, key == b'Q'),
            // Put together as they are: a value that starts with a slash
            // makes a name that is refused.
            b'S' => self.add_devlink(&[b"/dev/", value].concat()),
            b'E' => self.add_property_from_string(value),
            b'I' => {
                let when = device::parse_usec(value)?;
                self.set_usec_initialized(when)
            },
            _ => Ok(()),
        }
    }

    /// `device_add_property_internal_from_string()`: `NAME=value`, where
    /// no value takes the property away.
    // port: src/libsystemd/sd-device/sd-device.c device_add_property_internal_from_string partial
    fn add_property_from_string(&mut self, s: &[u8]) -> Result<(), i32> {
        let eq = s.iter().position(|&c| c == b'=').ok_or(EINVAL)?;
        self.add_property(s.get(..eq).unwrap_or_default(), s.get(eq + 1..))
    }

    /// `device_set_usec_initialized()`
    // port: src/libsystemd/sd-device/sd-device.c device_set_usec_initialized tested=device_differential
    fn set_usec_initialized(&mut self, when: u64) -> Result<(), i32> {
        self.add_property(b"USEC_INITIALIZED", Some(when.to_string().as_bytes()))?;
        self.usec_initialized = when;
        Ok(())
    }

    /// `device_read_db()`: reads the device's file under
    /// `/run/udev/data` once. A device without one is not set up yet, and
    /// is asked again the next time.
    // port: src/libsystemd/sd-device/device-private.c device_read_db_internal partial
    // port: src/libsystemd/sd-device/device-private.c device_get_db_path tested=device_differential
    fn read_db(&mut self) -> Result<(), i32> {
        if self.db_loaded {
            return Ok(());
        }
        let path = path_join(b"/run/udev/data/", self.device_id()?);
        // `read_full_file()`: a file larger than READ_FULL_BYTES_MAX is
        // `E2BIG`. Read one byte past the limit to tell a file of exactly
        // the limit from a larger one.
        let db = match std::fs::File::open(self.tree.real(&path)) {
            Err(e) if errno(&e) == ENOENT => return Ok(()),
            Err(e) => return Err(errno(&e)),
            Ok(mut file) => {
                let mut db = Vec::new();
                file.by_ref()
                    .take(READ_FULL_BYTES_MAX + 1)
                    .read_to_end(&mut db)
                    .map_err(|e| errno(&e))?;
                if db.len() as u64 > READ_FULL_BYTES_MAX {
                    return Err(E2BIG);
                }
                db
            },
        };
        self.is_initialized = true;
        self.db_loaded = true;
        for line in device::db_lines(&db) {
            // What C sees of the value: up to a NUL.
            let value = c_str(db.get(line.start..line.end).unwrap_or_default());
            // An entry that cannot be used is left out.
            let _ = self.db_line(line.key, value);
        }
        Ok(())
    }

    /// `device_properties_prepare()`: everything that makes properties
    /// is read, and the lists of tags and device links are properties
    /// too.
    // port: src/libsystemd/sd-device/sd-device.c device_properties_prepare tested=device_differential
    fn properties_prepare(&mut self) -> Result<(), i32> {
        self.read_uevent_file()?;
        self.read_db()?;
        if self.devlinks_outdated {
            let devlinks = device::join(&self.devlinks, b' ', false);
            if !devlinks.is_empty() {
                self.add_property(b"DEVLINKS", Some(&devlinks))?;
            }
            self.devlinks_outdated = false;
        }
        if self.tags_outdated {
            let tags = device::join(&self.all_tags, b':', true);
            if !tags.is_empty() {
                self.add_property(b"TAGS", Some(&tags))?;
            }
            let tags = device::join(&self.current_tags, b':', true);
            if !tags.is_empty() {
                self.add_property(b"CURRENT_TAGS", Some(&tags))?;
            }
            self.tags_outdated = false;
        }
        Ok(())
    }

    /// `sd_device_get_property_value()`: a property from the uevent file
    /// or from udev's database. `ENOENT` if the device has none of that
    /// name.
    // port: src/libsystemd/sd-device/sd-device.c sd_device_get_property_value tested=device_differential
    pub fn property_value(&mut self, key: &[u8]) -> Result<&[u8], i32> {
        self.properties_prepare()?;
        self.properties.iter().find(|(k, _)| k == key).map(|(_, v)| v.as_slice()).ok_or(ENOENT)
    }

    /// `sd_device_get_property_first()`: the first property, name and
    /// value, in the order they were set; `None` for a device without
    /// any, or whose properties cannot be read.
    // port: src/libsystemd/sd-device/sd-device.c sd_device_get_property_first tested=device_differential
    pub fn property_first(&mut self) -> Option<(&[u8], &[u8])> {
        self.properties_prepare().ok()?;
        self.properties_iterator = (self.properties_generation, 0);
        self.property_step()
    }

    /// `sd_device_get_property_next()`: the property after the last one
    /// returned; `None` after the last, and once the properties have
    /// changed since `property_first()`.
    // port: src/libsystemd/sd-device/sd-device.c sd_device_get_property_next tested=device_differential
    pub fn property_next(&mut self) -> Option<(&[u8], &[u8])> {
        self.properties_prepare().ok()?;
        if self.properties_iterator.0 != self.properties_generation {
            return None;
        }
        self.property_step()
    }

    fn property_step(&mut self) -> Option<(&[u8], &[u8])> {
        let (k, v) = self.properties.get(self.properties_iterator.1)?;
        self.properties_iterator.1 += 1;
        Some((k, v))
    }

    /// `sd_device_get_tag_first()`: the first of all tags the device has
    /// or had.
    // port: src/libsystemd/sd-device/sd-device.c sd_device_get_tag_first tested=device_differential
    pub fn tag_first(&mut self) -> Option<&[u8]> {
        let _ = self.read_db();
        self.all_tags_iterator = (self.tags_generation, 0);
        step(&self.all_tags, &mut self.all_tags_iterator)
    }

    /// `sd_device_get_tag_next()`
    // port: src/libsystemd/sd-device/sd-device.c sd_device_get_tag_next tested=device_differential
    pub fn tag_next(&mut self) -> Option<&[u8]> {
        let _ = self.read_db();
        if self.all_tags_iterator.0 != self.tags_generation {
            return None;
        }
        step(&self.all_tags, &mut self.all_tags_iterator)
    }

    /// `sd_device_get_current_tag_first()`: the first of the tags the
    /// device has now.
    // port: src/libsystemd/sd-device/sd-device.c sd_device_get_current_tag_first tested=device_differential
    pub fn current_tag_first(&mut self) -> Option<&[u8]> {
        let _ = self.read_db();
        self.current_tags_iterator = (self.tags_generation, 0);
        step(&self.current_tags, &mut self.current_tags_iterator)
    }

    /// `sd_device_get_current_tag_next()`
    // port: src/libsystemd/sd-device/sd-device.c sd_device_get_current_tag_next tested=device_differential
    pub fn current_tag_next(&mut self) -> Option<&[u8]> {
        let _ = self.read_db();
        if self.current_tags_iterator.0 != self.tags_generation {
            return None;
        }
        step(&self.current_tags, &mut self.current_tags_iterator)
    }

    /// `sd_device_get_devlink_first()`: the first device link, a path
    /// under `/dev`.
    // port: src/libsystemd/sd-device/sd-device.c sd_device_get_devlink_first tested=device_differential
    pub fn devlink_first(&mut self) -> Option<&[u8]> {
        let _ = self.read_db();
        self.devlinks_iterator = (self.devlinks_generation, 0);
        step(&self.devlinks, &mut self.devlinks_iterator)
    }

    /// `sd_device_get_devlink_next()`
    // port: src/libsystemd/sd-device/sd-device.c sd_device_get_devlink_next tested=device_differential
    pub fn devlink_next(&mut self) -> Option<&[u8]> {
        let _ = self.read_db();
        if self.devlinks_iterator.0 != self.devlinks_generation {
            return None;
        }
        step(&self.devlinks, &mut self.devlinks_iterator)
    }

    /// `sd_device_has_tag()`
    // port: src/libsystemd/sd-device/sd-device.c sd_device_has_tag tested=device_differential
    pub fn has_tag(&mut self, tag: &[u8]) -> bool {
        let _ = self.read_db();
        self.all_tags.iter().any(|t| t == tag)
    }

    /// `sd_device_has_current_tag()`
    // port: src/libsystemd/sd-device/sd-device.c sd_device_has_current_tag tested=device_differential
    pub fn has_current_tag(&mut self, tag: &[u8]) -> bool {
        let _ = self.read_db();
        self.current_tags.iter().any(|t| t == tag)
    }

    /// `sd_device_get_is_initialized()`: whether udev has set the device
    /// up, which is whether it has a database file.
    // port: src/libsystemd/sd-device/sd-device.c sd_device_get_is_initialized tested=device_differential
    pub fn is_initialized(&mut self) -> Result<bool, i32> {
        match self.read_db() {
            Err(ENOENT) => Ok(false),
            Err(e) => Err(e),
            Ok(()) => Ok(self.is_initialized),
        }
    }

    /// `sd_device_get_usec_initialized()`: when udev set the device up,
    /// in microseconds of the monotonic clock. `EBUSY` before that, and
    /// `ENODATA` where the database does not say.
    // port: src/libsystemd/sd-device/sd-device.c sd_device_get_usec_initialized tested=device_differential
    pub fn usec_initialized(&mut self) -> Result<u64, i32> {
        if !self.is_initialized()? {
            return Err(EBUSY);
        }
        if self.usec_initialized == 0 {
            return Err(ENODATA);
        }
        Ok(self.usec_initialized)
    }
}

/// What a directory entry is, as `d_type` says it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Dir,
    Link,
    File,
    Other,
}

/// `dirent_ensure_type()`: what an entry is, asked of the file itself
/// where the directory does not say. `None` if it is gone since it was
/// listed; `readdir_ensure_type()` goes on with the next one then.
/// Partial: the callers do the going on, and the entry's inode number is
/// not looked up again, as nothing here uses it.
// port: src/basic/dirent-util.c dirent_ensure_type partial
// port: src/basic/dirent-util.c readdir_ensure_type partial
fn entry_kind(entry: &DirEntry) -> Result<Option<Kind>, i32> {
    match entry.file_type() {
        Ok(t) if t.is_dir() => Ok(Some(Kind::Dir)),
        Ok(t) if t.is_symlink() => Ok(Some(Kind::Link)),
        Ok(t) if t.is_file() => Ok(Some(Kind::File)),
        Ok(_) => Ok(Some(Kind::Other)),
        Err(e) if errno(&e) == ENOENT => Ok(None),
        Err(e) => Err(errno(&e)),
    }
}

/// The path from the device to an entry of its directory, or of `subdir`
/// in it.
fn path_in(subdir: Option<&[u8]>, entry: &DirEntry) -> Vec<u8> {
    let name = entry.file_name().into_vec();
    match subdir {
        None => name,
        Some(subdir) => path_join(subdir, &name),
    }
}

impl Device {
    /// `device_opendir()`: the device's directory, or `subdir` in it.
    // port: src/libsystemd/sd-device/sd-device.c device_opendir tested=device_differential
    fn open_dir(&self, subdir: Option<&[u8]>) -> Result<ReadDir, i32> {
        let path = match subdir {
            None => self.syspath.clone(),
            Some(subdir) => {
                if !is_safe(subdir) {
                    return Err(EINVAL);
                }
                path_join(&self.syspath, subdir)
            },
        };
        std::fs::read_dir(self.tree.real(&path)).map_err(|e| errno(&e))
    }

    /// `device_sysattrs_read_all_internal()`: the attributes in the
    /// device's directory or in `subdir` of it. Directories go to
    /// `stack`; one that is a device of its own is left alone.
    // port: src/libsystemd/sd-device/sd-device.c device_sysattrs_read_all_internal tested=device_differential
    fn sysattrs_read_dir(&mut self, subdir: Option<&[u8]>, stack: &mut BTreeSet<Vec<u8>>) -> Result<(), i32> {
        let dir = match self.open_dir(subdir) {
            // A child device that is gone by now.
            Err(ENOENT) if subdir.is_some() => return Ok(()),
            Err(e) => return Err(e),
            Ok(dir) => dir,
        };
        if let Some(subdir) = subdir {
            let uevent = path_join(&path_join(&self.syspath, subdir), b"uevent");
            match std::fs::metadata(self.tree.real(&uevent)) {
                // A child device.
                Ok(_) => return Ok(()),
                Err(e) if errno(&e) == ENOENT => {},
                Err(_) => return Ok(()),
            }
        }
        for entry in dir {
            let entry = entry.map_err(|e| errno(&e))?;
            let Some(kind) = entry_kind(&entry)? else {
                continue;
            };
            if kind == Kind::Other {
                continue;
            }
            let p = path_in(subdir, &entry);
            if kind == Kind::Dir {
                stack.insert(p);
                continue;
            }
            // Of a link, the link itself, looked up in the open directory.
            let Ok(meta) = entry.metadata() else {
                continue;
            };
            // Neither readable nor writable by its owner.
            if meta.mode() & 0o600 == 0 {
                continue;
            }
            insert_sorted(&mut self.sysattr_names, &p);
        }
        Ok(())
    }

    /// `device_sysattrs_read_all()`
    // port: src/libsystemd/sd-device/sd-device.c device_sysattrs_read_all tested=device_differential
    fn sysattrs_read_all(&mut self) -> Result<(), i32> {
        if self.sysattrs_read {
            return Ok(());
        }
        let mut stack = BTreeSet::new();
        self.sysattrs_read_dir(None, &mut stack)?;
        while let Some(subdir) = stack.pop_first() {
            self.sysattrs_read_dir(Some(&subdir), &mut stack)?;
        }
        self.sysattrs_read = true;
        Ok(())
    }

    /// `sd_device_get_sysattr_first()`: the first of the names of the
    /// device's attributes: the files and links in its directory and in
    /// the directories below that are no devices themselves, without
    /// those that their owner may neither read nor write. `None` if there
    /// is none or a directory cannot be read.
    // port: src/libsystemd/sd-device/sd-device.c sd_device_get_sysattr_first tested=device_differential
    pub fn sysattr_first(&mut self) -> Option<&[u8]> {
        self.sysattrs_read_all().ok()?;
        self.sysattrs_iterator = 0;
        self.sysattr_step()
    }

    /// `sd_device_get_sysattr_next()`: `None` after the last, and before
    /// `sysattr_first()` has read the names.
    // port: src/libsystemd/sd-device/sd-device.c sd_device_get_sysattr_next tested=device_differential
    pub fn sysattr_next(&mut self) -> Option<&[u8]> {
        if !self.sysattrs_read {
            return None;
        }
        self.sysattr_step()
    }

    fn sysattr_step(&mut self) -> Option<&[u8]> {
        let name = self.sysattr_names.get(self.sysattrs_iterator)?;
        self.sysattrs_iterator += 1;
        Some(name)
    }

    /// `sd_device_new_child()`: the device at `suffix` below this one.
    // port: src/libsystemd/sd-device/sd-device.c sd_device_new_child partial
    fn new_child(&self, suffix: &[u8]) -> Result<Device, i32> {
        if !is_safe(suffix) {
            return Err(EINVAL);
        }
        Device::new_from_syspath(&self.tree, &path_join(&self.syspath, suffix))
    }

    /// `device_enumerate_children_internal()`: the devices among the
    /// directories and links of the device's directory or of `subdir`.
    /// A directory that is no device goes to `stack`; a link is not
    /// followed further.
    // port: src/libsystemd/sd-device/sd-device.c device_enumerate_children_internal tested=device_differential
    fn children_read_dir(
        &self,
        subdir: Option<&[u8]>,
        stack: &mut BTreeSet<Vec<u8>>,
        children: &mut Vec<(Vec<u8>, Device)>,
    ) -> Result<(), i32> {
        for entry in self.open_dir(subdir)? {
            let entry = entry.map_err(|e| errno(&e))?;
            let kind = match entry_kind(&entry)? {
                Some(kind @ (Kind::Dir | Kind::Link)) => kind,
                _ => continue,
            };
            let p = path_in(subdir, &entry);
            match self.new_child(&p) {
                Ok(child) => children.push((p, child)),
                Err(ENODEV) => {
                    if kind == Kind::Dir {
                        stack.insert(p);
                    }
                },
                Err(e) => return Err(e),
            }
        }
        Ok(())
    }

    /// `device_enumerate_children()`
    // port: src/libsystemd/sd-device/sd-device.c device_enumerate_children tested=device_differential
    fn enumerate_children(&mut self) -> Result<(), i32> {
        if self.children_enumerated {
            return Ok(());
        }
        let mut stack = BTreeSet::new();
        let mut children = Vec::new();
        self.children_read_dir(None, &mut stack, &mut children)?;
        while let Some(subdir) = stack.pop_first() {
            self.children_read_dir(Some(&subdir), &mut stack, &mut children)?;
        }
        children.sort_by(|a, b| a.0.cmp(&b.0));
        self.children = children;
        self.children_enumerated = true;
        Ok(())
    }

    /// `sd_device_get_child_first()`: the first of the devices below
    /// this one, with its path from here. `None` if there is none or
    /// they cannot be found.
    // port: src/libsystemd/sd-device/sd-device.c sd_device_get_child_first tested=device_differential
    pub fn child_first(&mut self) -> Option<(&[u8], &mut Device)> {
        self.enumerate_children().ok()?;
        self.children_iterator = 0;
        self.child_next()
    }

    /// `sd_device_get_child_next()`
    // port: src/libsystemd/sd-device/sd-device.c sd_device_get_child_next tested=device_differential
    pub fn child_next(&mut self) -> Option<(&[u8], &mut Device)> {
        let (suffix, child) = self.children.get_mut(self.children_iterator)?;
        self.children_iterator += 1;
        Some((suffix, child))
    }
}

/// Adds to a sorted list what it does not have.
fn insert_sorted(list: &mut Vec<Vec<u8>>, item: &[u8]) {
    if let Err(at) = list.binary_search_by(|have| have.as_slice().cmp(item)) {
        list.insert(at, item.to_vec());
    }
}

/// `set_iterate()`: the item an iteration is at, and one step on.
fn step<'a>(list: &'a [Vec<u8>], iterator: &mut (u64, usize)) -> Option<&'a [u8]> {
    let item = list.get(iterator.1)?;
    iterator.1 += 1;
    Some(item)
}

/// `EOPNOTSUPP`
const EOPNOTSUPP: i32 = 95;

/// The bytes of a C string in a buffer, for callers that hold a value
/// with its size.
pub fn as_c_str(value: &[u8]) -> &[u8] {
    c_str(value)
}
