// SPDX-License-Identifier: LGPL-2.1-or-later
//! Differential test of sd-device, as far as it is ported: a device made
//! from its path under `/sys`, what its uevent file, its links and its
//! attributes say, its parent and its id, and what udev's database says:
//! properties, tags, device links and whether the device is set up. A
//! device is also made from its device number, from subsystem and name,
//! and from its id. The names of its attributes and its child devices
//! are listed.
//!
//! Each round builds a directory that stands for `/`, with a generated
//! `sys` in it: devices and plain directories, uevent files with good and
//! bad lines, `subsystem` and `driver` links that are right, dangling,
//! absolute, files or directories, attributes with every kind of
//! content, database files in `run/udev/data` with entries of every
//! kind, links that lead out of `/sys`, in circles, or through chains
//! longer than a path may take, and, in half of the trees, directories
//! and files that the user may not search or read, in a quarter of them
//! in the database. Those make a
//! difference only when the test is not run as root, as in the gate's
//! container. Then the same calls, in the same order,
//! go to systemd v263's library through `tools/oracle/device-oracle.c`
//! and to the Rust, here in the test, and every difference fails. A second
//! test has database files around the size upstream reads, and tags and
//! device links around the length they may have.
//!
//! Environment: `SD_ORACLE_LIBSYSTEMD` (a v263 build directory; without
//! it the test is skipped), `SD_ORACLE_CASES`, `SD_ORACLE_SEED`,
//! `SD_ORACLE_SKIP=1`.
#![forbid(unsafe_code)]
#![cfg(not(miri))]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]

mod common;
use common::{hex, Rng};
use sd_libsystemd::sd_device::{Device, Tree};
use std::collections::BTreeMap;
use std::ffi::OsString;
use std::io::Write;
use std::os::unix::ffi::OsStringExt;
use std::os::unix::fs::{MetadataExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::OnceLock;

fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// `tools/oracle/device-oracle.c`, linked with the library of the build
/// `SD_ORACLE_LIBSYSTEMD` names.
struct Oracle {
    bin: PathBuf,
    cases: usize,
    seed: u64,
}

impl Oracle {
    fn from_env(default_cases: usize) -> Option<Oracle> {
        if std::env::var_os("SD_ORACLE_SKIP").is_some() {
            eprintln!("SD_ORACLE_SKIP set, not comparing against v263's sd-device");
            return None;
        }
        let Some(theirs) = std::env::var_os("SD_ORACLE_LIBSYSTEMD").map(PathBuf::from) else {
            eprintln!("SD_ORACLE_LIBSYSTEMD not set, not comparing against v263's sd-device");
            return None;
        };
        // Once, for the tests of this file run at the same time.
        static BUILT: OnceLock<PathBuf> = OnceLock::new();
        let bin = BUILT
            .get_or_init(|| {
                let bin = repo().join("target/device-oracle/device-oracle");
                let script = "tools/oracle/build-device-oracle.sh";
                let status = Command::new(repo().join(script))
                    .arg(&theirs)
                    .arg(&bin)
                    .stdout(Stdio::null())
                    .status()
                    .unwrap_or_else(|e| panic!("cannot run {script}: {e}"));
                assert!(status.success(), "{script} failed");
                bin
            })
            .clone();
        let cases = std::env::var("SD_ORACLE_CASES").ok().and_then(|s| s.parse().ok()).unwrap_or(default_cases);
        let seed = std::env::var("SD_ORACLE_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(0x5d0c_1de5);
        eprintln!("oracle: {} on the sd-device of {}", bin.display(), theirs.display());
        Some(Oracle { bin, cases, seed })
    }

    /// What the oracle prints for the commands, one line each.
    fn run(&self, commands: &[String]) -> Vec<String> {
        let mut child = Command::new(&self.bin)
            .env_clear()
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap_or_else(|e| panic!("cannot run {}: {e}", self.bin.display()));
        let mut stdin = child.stdin.take().unwrap();
        let text: String = commands.iter().map(|c| format!("{c}\n")).collect();
        let writer = std::thread::spawn(move || {
            let _ = stdin.write_all(text.as_bytes());
        });
        let out = child.wait_with_output().unwrap();
        writer.join().unwrap();
        let lines: Vec<String> = String::from_utf8_lossy(&out.stdout).lines().map(str::to_owned).collect();
        assert!(
            out.status.success(),
            "the oracle failed ({}) at command {:?}: {}",
            out.status,
            commands.get(lines.len()),
            String::from_utf8_lossy(&out.stderr)
        );
        lines
    }
}

fn unhex(s: &str) -> Vec<u8> {
    let s = s.strip_prefix('x').unwrap();
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
}

// ---------------------------------------------------------------------------
// The Rust side: the oracle's commands on a `Device`.
// ---------------------------------------------------------------------------

fn put<T: AsRef<[u8]>>(out: &mut String, call: &str, r: Result<Option<T>, i32>) {
    match r {
        Err(e) => out.push_str(&format!(" {call}=-{e}")),
        Ok(None) => out.push_str(&format!(" {call}=0:null")),
        Ok(Some(v)) => out.push_str(&format!(" {call}=0:{}", hex(v.as_ref()))),
    }
}

fn some<T>(r: Result<T, i32>) -> Result<Option<T>, i32> {
    r.map(Some)
}

/// A property's value as it is compared: the lists that upstream keeps
/// in no order, with their items sorted. As `property_value()` of the
/// oracle program.
fn property_value(key: &[u8], value: &[u8]) -> Vec<u8> {
    let separator = match key {
        b"TAGS" | b"CURRENT_TAGS" => b':',
        b"DEVLINKS" => b' ',
        _ => return value.to_vec(),
    };
    let mut items: Vec<&[u8]> = value.split(|&c| c == separator).collect();
    items.sort();
    items.join(&separator)
}

fn property((key, value): (&[u8], &[u8])) -> String {
    hex(&[key, b"=", &property_value(key, value)].concat())
}

fn sorted(mut items: Vec<Vec<u8>>) -> String {
    items.sort();
    items.iter().map(|i| hex(i)).collect::<Vec<_>>().join(",")
}

fn some_or_null(item: Option<&[u8]>) -> &'static str {
    if item.is_some() {
        "some"
    } else {
        "null"
    }
}

/// The device `depth` parents above `top`. The parents are there: `up`
/// succeeded for each.
fn at(top: &mut Device, depth: usize) -> &mut Device {
    let mut device = top;
    for _ in 0..depth {
        device = device.parent().unwrap();
    }
    device
}

fn ours(tree: &Tree, command: &str) -> String {
    let mut words = command.split(' ');
    let new = match words.next().unwrap() {
        "dev" => Device::new_from_syspath(tree, &unhex(words.next().unwrap())),
        "id" => Device::new_from_device_id(tree, &unhex(words.next().unwrap())),
        "ss" => {
            let subsystem = unhex(words.next().unwrap());
            Device::new_from_subsystem_sysname(tree, &subsystem, &unhex(words.next().unwrap()))
        },
        "num" => {
            let kind = words.next().unwrap().as_bytes()[0];
            let major = words.next().unwrap().parse().unwrap();
            Device::new_from_devnum(tree, kind, (major, words.next().unwrap().parse().unwrap()))
        },
        other => panic!("{other}"),
    };
    let mut top = match new {
        Err(e) => return format!("new=-{e}"),
        Ok(d) => d,
    };
    let mut out = "new=0".to_owned();
    let mut depth = 0;
    for call in words {
        let d = at(&mut top, depth);
        match call {
            "syspath" => put(&mut out, call, Ok(Some(d.syspath()))),
            "devpath" => put(&mut out, call, Ok(Some(d.devpath()))),
            "sysname" => put(&mut out, call, some(d.sysname())),
            "sysnum" => put(&mut out, call, some(d.sysnum())),
            "subsystem" => put(&mut out, call, some(d.subsystem())),
            "drvsub" => put(&mut out, call, some(d.driver_subsystem())),
            "devtype" => put(&mut out, call, some(d.devtype())),
            "driver" => put(&mut out, call, some(d.driver())),
            "devname" => put(&mut out, call, some(d.devname())),
            "devnum" => match d.devnum() {
                Err(e) => out.push_str(&format!(" devnum=-{e}")),
                Ok((major, minor)) => out.push_str(&format!(" devnum=0:{major}:{minor}")),
            },
            "ifindex" => match d.ifindex() {
                Err(e) => out.push_str(&format!(" ifindex=-{e}")),
                Ok(n) => out.push_str(&format!(" ifindex=0:{n}")),
            },
            "diskseq" => match d.diskseq() {
                Err(e) => out.push_str(&format!(" diskseq=-{e}")),
                Ok(n) => out.push_str(&format!(" diskseq=0:{n}")),
            },
            "id" => put(&mut out, call, some(d.device_id())),
            "props" => {
                let mut all = Vec::new();
                let mut next = d.property_first().map(property);
                while let Some(p) = next {
                    all.push(p);
                    next = d.property_next().map(property);
                }
                out.push_str(&format!(" props={}", all.join(",")));
            },
            "pfirst" => out.push_str(&format!(" pfirst={}", d.property_first().map_or("null".to_owned(), property))),
            "pnext" => out.push_str(&format!(" pnext={}", d.property_next().map_or("null".to_owned(), property))),
            "tags" => {
                let mut all = Vec::new();
                let mut next = d.tag_first().map(<[u8]>::to_vec);
                while let Some(t) = next {
                    all.push(t);
                    next = d.tag_next().map(<[u8]>::to_vec);
                }
                out.push_str(&format!(" tags={}", sorted(all)));
            },
            "ctags" => {
                let mut all = Vec::new();
                let mut next = d.current_tag_first().map(<[u8]>::to_vec);
                while let Some(t) = next {
                    all.push(t);
                    next = d.current_tag_next().map(<[u8]>::to_vec);
                }
                out.push_str(&format!(" ctags={}", sorted(all)));
            },
            "links" => {
                let mut all = Vec::new();
                let mut next = d.devlink_first().map(<[u8]>::to_vec);
                while let Some(t) = next {
                    all.push(t);
                    next = d.devlink_next().map(<[u8]>::to_vec);
                }
                out.push_str(&format!(" links={}", sorted(all)));
            },
            "tfirst" => out.push_str(&format!(" tfirst={}", some_or_null(d.tag_first()))),
            "tnext" => out.push_str(&format!(" tnext={}", some_or_null(d.tag_next()))),
            "cfirst" => out.push_str(&format!(" cfirst={}", some_or_null(d.current_tag_first()))),
            "cnext" => out.push_str(&format!(" cnext={}", some_or_null(d.current_tag_next()))),
            "lfirst" => out.push_str(&format!(" lfirst={}", some_or_null(d.devlink_first()))),
            "lnext" => out.push_str(&format!(" lnext={}", some_or_null(d.devlink_next()))),
            "sysattrs" => {
                let mut all = Vec::new();
                let mut next = d.sysattr_first().map(<[u8]>::to_vec);
                while let Some(t) = next {
                    all.push(t);
                    next = d.sysattr_next().map(<[u8]>::to_vec);
                }
                out.push_str(&format!(" sysattrs={}", sorted(all)));
            },
            "sfirst" => out.push_str(&format!(" sfirst={}", some_or_null(d.sysattr_first()))),
            "snext" => out.push_str(&format!(" snext={}", some_or_null(d.sysattr_next()))),
            "kfirst" => out.push_str(&format!(" kfirst={}", if d.child_first().is_some() { "some" } else { "null" })),
            "knext" => out.push_str(&format!(" knext={}", if d.child_next().is_some() { "some" } else { "null" })),
            "children" => {
                let mut all = Vec::new();
                let mut next = d.child_first().map(|(suffix, child)| (suffix.to_vec(), child.syspath().to_vec()));
                while let Some(t) = next {
                    all.push(t);
                    next = d.child_next().map(|(suffix, child)| (suffix.to_vec(), child.syspath().to_vec()));
                }
                // In the order of the printed items, as in the oracle program.
                let mut all: Vec<String> = all.iter().map(|(suffix, path)| format!("{}>{}", hex(suffix), hex(path))).collect();
                all.sort();
                out.push_str(&format!(" children={}", all.join(",")));
            },
            "init" => match d.is_initialized() {
                Err(e) => out.push_str(&format!(" init=-{e}")),
                Ok(yes) => out.push_str(&format!(" init={}", i32::from(yes))),
            },
            "usec" => match d.usec_initialized() {
                Err(e) => out.push_str(&format!(" usec=-{e}")),
                Ok(n) => out.push_str(&format!(" usec=0:{n}")),
            },
            "up" => match d.parent() {
                Err(e) => out.push_str(&format!(" up=-{e}")),
                Ok(_) => {
                    out.push_str(" up=0");
                    depth += 1;
                },
            },
            "top" => {
                out.push_str(" top");
                depth = 0;
            },
            _ => {
                if let Some(name) = call.strip_prefix("prop:") {
                    let name = unhex(name);
                    put(&mut out, "prop", some(d.property_value(&name).map(|v| property_value(&name, v))));
                } else if let Some(tag) = call.strip_prefix("hastag:") {
                    out.push_str(&format!(" hastag={}", i32::from(d.has_tag(&unhex(tag)))));
                } else if let Some(tag) = call.strip_prefix("hasctag:") {
                    out.push_str(&format!(" hasctag={}", i32::from(d.has_current_tag(&unhex(tag)))));
                } else if let Some(name) = call.strip_prefix("attr:") {
                    put(&mut out, "attr", some(d.sysattr_value(&unhex(name))));
                } else if let Some(name) = call.strip_prefix("attrsize:") {
                    put(&mut out, "attrsize", some(d.sysattr_value_with_size(&unhex(name))));
                } else if let Some(args) = call.strip_prefix("pws:") {
                    let (subsystem, devtype) = args.split_once(':').unwrap();
                    let devtype = (devtype != "-").then(|| unhex(devtype));
                    let found = d.parent_with_subsystem_devtype(&unhex(subsystem), devtype.as_deref());
                    put(&mut out, "pws", some(found.map(|f| f.syspath().to_vec())));
                } else {
                    panic!("unknown call {call}");
                }
            },
        }
    }
    out
}

// ---------------------------------------------------------------------------
// A generated tree.
// ---------------------------------------------------------------------------

/// What stands at a path of the tree.
#[derive(Clone, Debug)]
enum Node {
    Dir,
    File(Vec<u8>),
    /// A file of so many NUL bytes that takes no space.
    Sparse(u64),
    Link(Vec<u8>),
}

struct World {
    root: PathBuf,
    /// By path from the root, as bytes, without the leading slash.
    nodes: BTreeMap<Vec<u8>, Node>,
    /// The directories under `sys/devices` that were given a uevent file,
    /// and the links to them.
    devices: Vec<Vec<u8>>,
    /// Directories and files whose mode takes a permission from everybody
    /// but root.
    locked: BTreeMap<Vec<u8>, u32>,
}

impl World {
    fn new(root: PathBuf) -> World {
        World { root, nodes: BTreeMap::new(), devices: Vec::new(), locked: BTreeMap::new() }
    }

    /// Adds a node unless there is one, with the directories above it.
    fn add(&mut self, path: &[u8], node: Node) {
        let path = path.strip_prefix(b"/").unwrap_or(path);
        let mut at = 0;
        while let Some(slash) = path[at..].iter().position(|&c| c == b'/') {
            let dir = &path[..at + slash];
            match self.nodes.get(dir) {
                None => {
                    self.nodes.insert(dir.to_vec(), Node::Dir);
                },
                Some(Node::Dir) => {},
                // Under a file or a link nothing is made.
                Some(_) => return,
            }
            at += slash + 1;
        }
        self.nodes.entry(path.to_vec()).or_insert(node);
    }

    fn real(&self, path: &[u8]) -> PathBuf {
        let mut p = self.root.clone().into_os_string().into_vec();
        p.push(b'/');
        p.extend_from_slice(path);
        PathBuf::from(OsString::from_vec(p))
    }

    fn write(&self) {
        std::fs::create_dir_all(&self.root).unwrap();
        for (path, node) in &self.nodes {
            let real = self.real(path);
            match node {
                Node::Dir => std::fs::create_dir(&real).unwrap(),
                Node::File(content) => {
                    let name = &path[path.iter().rposition(|&c| c == b'/').map_or(0, |i| i + 1)..];
                    if name == b"sock" {
                        // Neither file, link nor directory. Made at the
                        // top, since a socket's address is at most 107
                        // bytes long.
                        let short = self.root.join("s");
                        drop(std::os::unix::net::UnixListener::bind(&short).unwrap());
                        std::fs::rename(&short, &real).unwrap();
                        continue;
                    }
                    std::fs::write(&real, content).unwrap();
                    let mode = match name {
                        b"noperm" => 0o000,
                        b"wonly" => 0o200,
                        b"gronly" => 0o044,
                        _ => continue,
                    };
                    std::fs::set_permissions(&real, std::fs::Permissions::from_mode(mode)).unwrap();
                },
                Node::Sparse(size) => std::fs::File::create(&real).unwrap().set_len(*size).unwrap(),
                Node::Link(target) => {
                    std::os::unix::fs::symlink(PathBuf::from(OsString::from_vec(target.clone())), &real).unwrap();
                },
            }
        }
        // What is inside a directory first, while it can be reached.
        for (path, mode) in self.locked.iter().rev() {
            std::fs::set_permissions(self.real(path), PermissionsExt::from_mode(*mode)).unwrap();
        }
    }

    fn remove(&self) {
        for path in self.locked.keys() {
            std::fs::set_permissions(self.real(path), PermissionsExt::from_mode(0o755)).unwrap();
        }
        std::fs::remove_dir_all(&self.root).unwrap();
    }

    fn dirs(&self) -> Vec<Vec<u8>> {
        self.nodes.iter().filter(|(_, n)| matches!(n, Node::Dir)).map(|(p, _)| p.clone()).collect()
    }

    fn paths(&self) -> Vec<Vec<u8>> {
        self.nodes.keys().cloned().collect()
    }
}

/// How to write `to` from the directory `from`, both paths from the root
/// without a leading slash: what a link of sysfs looks like.
fn relative(from: &[u8], to: &[u8]) -> Vec<u8> {
    let f: Vec<&[u8]> = from.split(|&c| c == b'/').filter(|c| !c.is_empty()).collect();
    let t: Vec<&[u8]> = to.split(|&c| c == b'/').filter(|c| !c.is_empty()).collect();
    let same = f.iter().zip(&t).take_while(|(a, b)| a == b).count();
    let mut out: Vec<&[u8]> = vec![b".."; f.len() - same];
    out.extend(&t[same..]);
    if out.is_empty() {
        // A link cannot say nothing.
        return b".".to_vec();
    }
    out.join(&b'/')
}

fn parent_of(path: &[u8]) -> &[u8] {
    match path.iter().rposition(|&c| c == b'/') {
        Some(i) => &path[..i],
        None => b"",
    }
}

const NAMES: &[&[u8]] = &[
    b"platform", b"pci0000:00", b"0000:00:1f.2", b"virtual", b"net", b"eth0", b"lo", b"block", b"sda", b"sda1",
    b"cciss!c0d0", b"tty", b"ttyS0", b"input", b"input7", b"123", b"a.b", b"usb1", b"1-1", b"drivers", b"ahci",
    b"x y", b"\xc3\xa9", b"\xff\xfe", b"a\nb", b"nvme0n1", b"module", b"class", b"7", b"dm-0", b"*", b"q'\"",
];

const SUBSYSTEMS: &[&[u8]] = &[b"net", b"block", b"pci", b"tty", b"input", b"usb", b"platform"];

const UEVENT_LINES: &[&[u8]] = &[
    b"SUBSYSTEM=net", b"SUBSYSTEM=block", b"SUBSYSTEM=pci", b"SUBSYSTEM=", b"SUBSYSTEM=a b", b"SUBSYSTEM=\x01",
    b"SUBSYSTEM=a/b", b"SUBSYSTEM=..", b"MAJOR=0\nMINOR=3", b"MAJOR=4095\nMINOR=1048575", b"MAJOR=4096\nMINOR=1",
    b"MAJOR=7\nMINOR=1048576",
    b"DEVTYPE=disk", b"DEVTYPE=partition", b"DEVTYPE=", b"DEVTYPE=wlan", b"DEVTYPE=\xff",
    b"IFINDEX=3", b"IFINDEX=0", b"IFINDEX=-1", b"IFINDEX=x", b"IFINDEX=2147483647", b"IFINDEX=2147483648",
    b"IFINDEX= 7", b"IFINDEX=0x10", b"IFINDEX=010",
    b"DEVNAME=sda", b"DEVNAME=/dev/sda", b"DEVNAME=../x", b"DEVNAME=/tmp/x", b"DEVNAME=", b"DEVNAME=/dev/",
    b"DEVNAME=bus/usb/001/002", b"DEVNAME=/dev", b"DEVNAME=a/", b"DEVNAME=a//b", b"DEVNAME=./a", b"DEVNAME=/dev/a b",
    b"DEVNAME=\x7f",
    b"MAJOR=8", b"MAJOR=0", b"MAJOR=4095", b"MAJOR=4096", b"MAJOR=x", b"MAJOR=", b"MAJOR=259", b"MAJOR=0x8",
    b"MAJOR=-1", b"MAJOR=010",
    b"MINOR=1", b"MINOR=0", b"MINOR=1048575", b"MINOR=1048576", b"MINOR=x", b"MINOR=", b"MINOR=131072",
    b"DEVMODE=0660", b"DEVMODE=4095", b"DEVMODE=4096", b"DEVMODE=x",
    b"DEVUID=0", b"DEVUID=65535", b"DEVUID=x", b"DEVGID=6", b"DEVGID=4294967295",
    b"DISKSEQ=12", b"DISKSEQ=0", b"DISKSEQ=x", b"DISKSEQ=18446744073709551615", b"DISKSEQ=18446744073709551616",
    b"DRIVER=ahci", b"DRIVER=", b"DRIVER=a/b", b"DRIVER=\x02",
    b"FOO=bar", b"junk", b"=x", b"A B=c", b"X=\x01", b"KEY=va\xfflue", b"K.1_x=v=w", b"INTERFACE=eth0",
    b"PRODUCT=1d6b/2/602", b"MODALIAS=pci:v00008086d00002922sv", b"E=\\x20", b"Q='\"*?[", b"TAGS=:a:",
];

/// Lines a kernel would write.
const GOOD_LINES: &[&[u8]] = &[
    b"MAJOR=8\nMINOR=1", b"MAJOR=259\nMINOR=131072", b"MAJOR=4\nMINOR=64", b"MINOR=7\nMAJOR=180", b"MAJOR=13",
    b"DEVNAME=sda1", b"DEVNAME=bus/usb/001/002", b"DEVNAME=/dev/ttyS0", b"DEVTYPE=disk", b"DEVTYPE=partition",
    b"DEVTYPE=usb_device", b"IFINDEX=3", b"IFINDEX=17", b"INTERFACE=eth0", b"DRIVER=ahci", b"DRIVER=usb",
    b"DISKSEQ=12", b"DEVMODE=0660", b"DEVUID=0", b"DEVGID=6", b"SUBSYSTEM=block", b"SUBSYSTEM=net",
    b"PRODUCT=1d6b/2/602", b"PARTN=1", b"PARTNAME=EFI System Partition", b"MAJOR=0\nMINOR=3", b"MAJOR=0",
];

/// Values at and beyond what is allowed. A file gets one or two of these
/// and nothing else, so that nothing hides what they do.
const EDGE_LINES: &[&[u8]] = &[
    b"MAJOR=4096\nMINOR=1", b"MAJOR=4095\nMINOR=1048575", b"MAJOR=7\nMINOR=1048576", b"MAJOR=0\nMINOR=3",
    b"MAJOR=1", b"MINOR=5", b"MAJOR=x\nMINOR=1", b"MAJOR=8\nMINOR=x", b"MAJOR=010\nMINOR=0x10",
    b"SUBSYSTEM=a/b", b"SUBSYSTEM=..", b"SUBSYSTEM=", b"SUBSYSTEM=a\tb",
    b"DEVNAME=a/", b"DEVNAME=/dev/", b"DEVNAME=/tmp/x", b"DEVNAME=../x", b"DEVNAME=/dev/x/", b"DEVNAME=x//y",
    b"DEVTYPE=\xff", b"DEVTYPE=", b"DEVTYPE=a\x01", b"DRIVER=", b"DRIVER=\x02", b"DRIVER=a/b",
    b"IFINDEX=0", b"IFINDEX=2147483647", b"IFINDEX=2147483648", b"IFINDEX=-3", b"IFINDEX=+3", b"IFINDEX=3 ",
    b"DISKSEQ=0", b"DISKSEQ=18446744073709551615", b"DISKSEQ=18446744073709551616", b"DISKSEQ=-1",
    b"MAJOR=0b11\nMINOR=0o17", b"MAJOR=+0b11", b"MAJOR=0b0b1", b"MAJOR=0b +11\nMINOR=0b -1", b"MAJOR=0b -0", b"MAJOR=0x0", b"MAJOR=00",
    b"IFINDEX=0b11", b"IFINDEX=+0b11", b"IFINDEX=-0b11", b"IFINDEX=0b -11", b"DEVMODE=0b0b1", b"DEVMODE=0b11",
    b"DISKSEQ=0b11", b"DISKSEQ=+0b11", b"DISKSEQ=0b -1", b"DISKSEQ=0b 1",
    b"DISKSEQ=0b -1111111111111111111111111111111111111111111111111111111111111111",
    b"MAJOR=0b -1111111111111111111111111111111111111111111111111111111111111111",
];

fn gen_uevent(rng: &mut Rng) -> Vec<u8> {
    let mut out = Vec::new();
    if rng.chance(4) {
        for _ in 0..1 + rng.below(2) {
            out.extend_from_slice(EDGE_LINES[rng.below(EDGE_LINES.len())]);
            out.push(b'\n');
        }
        return out;
    }
    let strict = !rng.chance(3);
    for _ in 0..rng.below(7) {
        if strict || rng.chance(2) {
            out.extend_from_slice(GOOD_LINES[rng.below(GOOD_LINES.len())]);
        } else {
            out.extend_from_slice(UEVENT_LINES[rng.below(UEVENT_LINES.len())]);
        }
        if strict {
            out.push(b'\n');
            continue;
        }
        out.extend_from_slice(match rng.below(12) {
            0 => b"\r\n",
            1 => b"\n\n",
            2 => b"\r",
            3 => b"",
            _ => b"\n",
        });
    }
    if !strict && rng.chance(8) {
        let at = rng.below(out.len() + 1);
        out.insert(at, 0);
    }
    out
}

/// Device numbers that get a link under `/sys/dev`.
const DEVNUMS: &[&[u8]] = &[b"8:1", b"259:131072", b"4:64", b"180:7", b"13:0", b"4095:1048575", b"1:0", b"7:1048576", b"0:5", b"8:2", b"4:65"];

/// Subsystems with something that is no directory where a directory of
/// theirs should be: a file, or a link that leads to itself.
/// `mixed` is one under `/sys/bus` and leads through a file under
/// `/sys/class`, or the other way round: the first of the two is reported.
const BROKEN: &[&[u8]] = &[b"file", b"loop", b"file-in", b"loop-in", b"mixed", b"mixed"];

/// Ids of a network interface that no kernel has to be asked about.
const BAD_IFINDEX: &[&[u8]] = &[b"n", b"nx", b"n0", b"n-1", b"n00", b"n-0", b"n2147483648", b"n-2147483649", b"n1x", b"n 0"];

/// A device looked for where a file or a looping link is in the way.
fn gen_broken(rng: &mut Rng) -> (&'static [u8], Vec<u8>) {
    let broken = BROKEN[rng.below(BROKEN.len())];
    match rng.below(3) {
        0 => (broken, [&b"sda"[..], b"ahci", b"drivers"][rng.below(3)].to_vec()),
        1 => ([&b"subsystem"[..], b"subsystem", b"module"][rng.below(3)], broken.to_vec()),
        _ => (b"drivers", [broken, [&b":"[..], b":ahci", b":drivers", b""][rng.below(4)]].concat()),
    }
}

/// A device named in one of the other ways: the command up to the calls.
fn gen_other(rng: &mut Rng, world: &World) -> String {
    const SUBS: &[&[u8]] = &[b"subsystem", b"module", b"drivers", b"nope", b"", b"a/b", b"..", b"/abs", b"net/", b"."];
    const SYSNAMES: &[&[u8]] = &[
        b"pci:ahci", b"pci:drivers", b"net:", b":x", b"loop", b"cciss/c0d0", b"usb:ahci", b"nope:ahci", b"pci:nope",
        b"", b"..", b"a//b", b"/abs", b"x/", b"pci:ahci:x", b"block:cciss!c0d0",
    ];
    const PAIRS: &[&[u8]] = &[
        b"8:1", b"259:131072", b"4:64", b"180:7", b"13:0", b"4095:1048575", b"1:0", b"7:1048576", b"0:5", b"4096:1",
        b"8", b"8:", b":1", b"x", b"", b"010:1", b"8: 1", b"8:0x1", b"8:+1", b"8:-1", b"08:1", b"8:1x", b"4096:x", b"4096:1048576",
        b"9999999999999999999999:1", b"4294967296:1", b"8:4294967296", b"00000000000000000001:0",
        b"000000000000000000001:0", b"0000000000000000000001:0", b"8:2", b"4:65", b"0:5",
    ];
    // Subsystem and name of what the tree has links or directories for.
    let mut pairs: Vec<(Vec<u8>, Vec<u8>)> = vec![
        (b"module".to_vec(), b"loop".to_vec()),
        (b"drivers".to_vec(), b"pci:a!b".to_vec()),
        (b"drivers".to_vec(), b"pci:a!b".to_vec()),
    ];
    for s in SUBSYSTEMS {
        pairs.push((b"subsystem".to_vec(), s.to_vec()));
        pairs.push((b"drivers".to_vec(), [*s, b":ahci"].concat()));
        pairs.push((b"drivers".to_vec(), [*s, b":drivers"].concat()));
    }
    for path in world.nodes.keys() {
        let parts: Vec<&[u8]> = path.split(|&c| c == b'/').collect();
        match parts[..] {
            [b"sys", b"class" | b"firmware", s, name] => pairs.push((s.to_vec(), name.to_vec())),
            [b"sys", b"bus", s, b"devices", name] => pairs.push((s.to_vec(), name.to_vec())),
            _ => {},
        }
    }
    let pair = |rng: &mut Rng| {
        let (s, name) = &pairs[rng.below(pairs.len())];
        (s.clone(), name.iter().map(|&c| if c == b'!' { b'/' } else { c }).collect::<Vec<u8>>())
    };
    let subsystem = |rng: &mut Rng| match rng.below(4) {
        0 => SUBS[rng.below(SUBS.len())],
        _ => SUBSYSTEMS[rng.below(SUBSYSTEMS.len())],
    };
    let sysname = |rng: &mut Rng| -> Vec<u8> {
        match rng.below(8) {
            0 | 1 => SYSNAMES[rng.below(SYSNAMES.len())].to_vec(),
            2 => SUBSYSTEMS[rng.below(SUBSYSTEMS.len())].to_vec(),
            3 => NAMES[rng.below(NAMES.len())].to_vec(),
            _ => {
                // The name of a device that is there.
                let d = &world.devices[rng.below(world.devices.len())];
                d[d.iter().rposition(|&c| c == b'/').map_or(0, |i| i + 1)..].to_vec()
            },
        }
    };
    if rng.chance(12) {
        return format!("id {}", hex(BAD_IFINDEX[rng.below(BAD_IFINDEX.len())]));
    }
    if rng.chance(8) {
        let (s, name) = gen_broken(rng);
        return if rng.chance(2) {
            format!("ss {} {}", hex(s), hex(&name))
        } else {
            format!("id {}", hex(&[b"+", s, b":", &name[..]].concat()))
        };
    }
    match rng.below(8) {
        0 | 1 => {
            let pair = DEVNUMS[rng.below(DEVNUMS.len())];
            let colon = pair.iter().position(|&c| c == b':').unwrap();
            let kind = ["b", "c", "b", "c", "x"][rng.below(5)];
            let (major, minor) = (String::from_utf8_lossy(&pair[..colon]), String::from_utf8_lossy(&pair[colon + 1..]));
            if rng.chance(12) {
                format!("num {kind} 0 {minor}")
            } else {
                format!("num {kind} {major} {minor}")
            }
        },
        2 | 3 => {
            let pair = PAIRS[rng.below(PAIRS.len())];
            let kind = [&b"b"[..], b"c", b"b", b"c", b"x", b"B"][rng.below(6)];
            format!("id {}", hex(&[kind, pair].concat()))
        },
        4 if rng.chance(2) => {
            let (s, name) = pair(rng);
            let name: Vec<u8> = name.iter().map(|&c| if c == b'/' { b'!' } else { c }).collect();
            format!("id {}", hex(&[b"+", &s[..], b":", &name[..]].concat()))
        },
        5 | 6 => {
            let (s, name) = pair(rng);
            format!("ss {} {}", hex(&s), hex(&name))
        },
        4 => {
            let name = sysname(rng).iter().map(|&c| if c == b'/' { b'!' } else { c }).collect::<Vec<u8>>();
            let id: Vec<u8> = match rng.below(12) {
                0 => [b"+", subsystem(rng)].concat(),
                1 => Vec::new(),
                2 => b"+".to_vec(),
                3 => [b"+drivers:", subsystem(rng), b":", &name[..]].concat(),
                _ => [b"+", subsystem(rng), b":", &name[..]].concat(),
            };
            format!("id {}", hex(&id))
        },
        _ => {
            let s = subsystem(rng);
            let mut name = sysname(rng);
            if rng.chance(6) {
                name = [SUBSYSTEMS[rng.below(SUBSYSTEMS.len())], b":", &name[..]].concat();
            }
            format!("ss {} {}", hex(s), hex(&name))
        },
    }
}

/// Entries of a database file.
const DB_LINES: &[&[u8]] = &[
    b"E:ID_MODEL=Disk", b"E:ID_SERIAL=abc 123", b"E:ID_MODEL=", b"E:ID_MODEL=Other", b"E:.HIDDEN=1", b"E:NOVALUE",
    b"E:=x", b"E:A B=c", b"E:KEY=va\xfflue", b"E:KEY=ctl\x01", b"E:SUBSYSTEM=fake", b"E:DEVNAME=/dev/fake",
    b"E:TAGS=:mine:", b"E:CURRENT_TAGS=:zz:aa:", b"E:DEVLINKS=/dev/b /dev/a", b"E:USEC_INITIALIZED=7",
    b"E:ID_PATH=pci-0000:00:1f.2-ata-1", b"E:K=a=b", b"E:MAJOR=9", b"E:DRIVER=", b"E:IFINDEX=",
    b"G:systemd", b"G:seat", b"G:uaccess", b"G:bad tag", b"G:", b"G:a/b", b"G:x_y-9", b"G:\xc3\xa9", b"G:.",
    b"Q:systemd", b"Q:seat", b"Q:power-switch", b"Q:bad:tag", b"Q:", b"Q:master-of-seat",
    b"S:disk/by-id/ata-1", b"S:disk/by-path/pci-0000", b"S:cdrom", b"S:", b"S:../x", b"S:a//b", b"S:a/", b"S:/abs",
    b"S:with space", b"S:disk/by-id/ata-1", b"S:./x", b"S:\xff",
    b"I:12345678", b"I:0", b"I:x", b"I:", b"I:18446744073709551615", b"I:18446744073709551616", b"I:-1", b"I: 5",
    b"I:0x10", b"I:99",
    b"L:10", b"L:-100", b"L:x", b"W:3", b"V:1", b"V:x", b"X:what", b"x", b"EID=1", b"E", b":", b"::", b"E:",
    b"G", b" G:lead", b"E :x=1",
];

fn gen_db(rng: &mut Rng) -> Vec<u8> {
    let mut out = Vec::new();
    let strict = !rng.chance(3);
    for _ in 0..rng.below(14) {
        let line = DB_LINES[rng.below(DB_LINES.len())];
        if strict && (line.len() < 3 || line[1] != b':') {
            continue;
        }
        out.extend_from_slice(line);
        if strict {
            out.push(b'\n');
            continue;
        }
        out.extend_from_slice(match rng.below(14) {
            0 => b"\r\n",
            1 => b"\n\n",
            2 => b"\r",
            3 => b"\0",
            4 => b"\0\n",
            _ => b"\n",
        });
    }
    if !strict && rng.chance(3) {
        // The last entry without its line end.
        out.extend_from_slice(DB_LINES[rng.below(DB_LINES.len())]);
    }
    out
}

fn gen_content(rng: &mut Rng) -> Vec<u8> {
    let choices: &[&[u8]] = &[
        b"1500\n", b"", b"\n", b"value", b"two\nlines\n", b"x\n\n\r\n", b"a\0b\n", b"\0", b"\xff\xfe\n", b"net\n",
        b"ahci", b"a b\n", b"ctl\x01\n", b" 12 \n", b"0x1f\n", b"\r\n",
    ];
    if rng.chance(40) {
        // Larger than a page, to make the reader take the size the file
        // claims.
        return vec![b'z'; 5000 + rng.below(4000)];
    }
    choices[rng.below(choices.len())].to_vec()
}

/// The target of a link that stands in `dir`: mostly where sysfs would
/// point, sometimes somewhere else.
fn gen_link(rng: &mut Rng, world: &World, dir: &[u8], wanted: &[u8]) -> Vec<u8> {
    let paths = world.paths();
    match rng.below(44) {
        0 => {
            let mut t = b"/".to_vec();
            t.extend_from_slice(wanted);
            t
        },
        1 => b"nowhere/at/all".to_vec(),
        2 => b"/other/dir".to_vec(),
        3 => b"/other/file".to_vec(),
        4 => relative(dir, b"other/dir"),
        5 => {
            let mut t = relative(dir, wanted);
            t.push(b'/');
            t
        },
        6 => b"/".to_vec(),
        7 => b".".to_vec(),
        8 => {
            let to = &paths[rng.below(paths.len())];
            if to.ends_with(b"drivers") {
                // The directory of a bus's drivers is where drivers are,
                // not what a device links to.
                return relative(dir, wanted);
            }
            relative(dir, to)
        },
        9 => b"/sys".to_vec(),
        10..=12 => {
            // The name is not the last thing the link says.
            let mut t = if rng.chance(3) { b"a".to_vec() } else { relative(dir, wanted) };
            t.extend_from_slice(rng.pick(&[&b"/."[..], b"/./", b"//.", b"//", b"/.//."]));
            t
        },
        _ => relative(dir, wanted),
    }
}

fn gen_world(rng: &mut Rng, root: PathBuf) -> World {
    let mut world = World::new(root);
    world.add(b"other/dir/uevent", Node::File(b"SUBSYSTEM=other\n".to_vec()));
    world.add(b"other/file", Node::File(b"secret\n".to_vec()));
    world.add(b"sys/devices", Node::Dir);
    for dir in [&b"sys/class"[..], b"sys/bus", b"sys/module", b"sys/block", b"sys/firmware"] {
        world.add(dir, Node::Dir);
    }
    for s in SUBSYSTEMS {
        world.add(&[b"sys/class/", *s].concat(), Node::Dir);
        if rng.chance(2) {
            world.add(&[b"sys/bus/", *s, b"/drivers/ahci"].concat(), Node::Dir);
            world.add(&[b"sys/bus/", *s, b"/devices"].concat(), Node::Dir);
        }
    }
    world.add(b"sys/module/loop/parameters/max_loop", Node::File(b"8\n".to_vec()));
    // Drivers: by their path alone, or with a uevent file that says so,
    // or says something else.
    for s in SUBSYSTEMS {
        let driver = [b"sys/bus/", *s, b"/drivers/ahci"].concat();
        if !world.nodes.contains_key(&driver[..]) {
            continue;
        }
        world.devices.push(driver.clone());
        match rng.below(4) {
            0 => {},
            1 => world.add(&[&driver[..], b"/uevent"].concat(), Node::File(b"SUBSYSTEM=drivers\n".to_vec())),
            _ => world.add(&[&driver[..], b"/uevent"].concat(), Node::File(gen_uevent(rng))),
        }
    }
    world.add(b"sys/drivers/top/uevent", Node::File(b"DRIVER=top\n".to_vec()));

    // Devices and plain directories under /sys/devices, some inside others.
    let mut devices: Vec<Vec<u8>> = vec![b"sys/devices".to_vec()];
    for _ in 0..4 + rng.below(10) {
        let above = devices[rng.below(devices.len())].clone();
        let name = NAMES[rng.below(NAMES.len())];
        let path = [&above[..], b"/", name].concat();
        if world.nodes.contains_key(&path[..]) {
            continue;
        }
        world.add(&path, Node::Dir);
        devices.push(path.clone());

        // The uevent file, which makes the directory a device.
        world.devices.push(path.clone());
        match rng.below(24) {
            0 | 1 => {},
            2 => world.add(&[&path[..], b"/uevent"].concat(), Node::Dir),
            3 => world.add(&[&path[..], b"/uevent"].concat(), Node::Link(b"/other/file".to_vec())),
            4 => world.add(&[&path[..], b"/uevent"].concat(), Node::Link(b"nowhere".to_vec())),
            5 => world.add(&[&path[..], b"/uevent"].concat(), Node::Link(b"uevent".to_vec())),
            6 => {
                world.add(&[&path[..], b"/real-uevent"].concat(), Node::File(gen_uevent(rng)));
                world.add(&[&path[..], b"/uevent"].concat(), Node::Link(b"real-uevent".to_vec()));
            },
            _ => world.add(&[&path[..], b"/uevent"].concat(), Node::File(gen_uevent(rng))),
        }

        // subsystem and driver: links, mostly.
        // Mostly one of a few, so that a device and those above it are
        // often in the same.
        let subsystem = SUBSYSTEMS[if rng.chance(3) { rng.below(SUBSYSTEMS.len()) } else { rng.below(3) }];
        let class = [if rng.chance(2) { &b"sys/class/"[..] } else { b"sys/bus/" }, subsystem].concat();
        match rng.below(16) {
            0 | 1 => {},
            2 => world.add(&[&path[..], b"/subsystem"].concat(), Node::File(gen_content(rng))),
            3 => world.add(&[&path[..], b"/subsystem"].concat(), Node::Dir),
            _ => {
                let target = gen_link(rng, &world, &path, &class);
                world.add(&[&path[..], b"/subsystem"].concat(), Node::Link(target));
            },
        }
        match rng.below(8) {
            0..=3 => {},
            4 => world.add(&[&path[..], b"/driver"].concat(), Node::File(gen_content(rng))),
            _ => {
                let wanted = [b"sys/bus/", subsystem, b"/drivers/ahci"].concat();
                let target = gen_link(rng, &world, &path, &wanted);
                world.add(&[&path[..], b"/driver"].concat(), Node::Link(target));
            },
        }
        // The class directory's link to the device.
        if rng.chance(2) {
            let link = [&class[..], b"/", name].concat();
            let target = relative(&class, &path);
            world.devices.push(link.clone());
            world.add(&link, Node::Link(target));
        }

        // A directory in it whose uevent decides whether it is listed
        // with the device: a file, a link in a circle, a dangling one,
        // one further down only, or none.
        if rng.chance(3) {
            let sub = [&path[..], b"/sub"].concat();
            world.add(&sub, Node::Dir);
            world.add(&[&sub[..], b"/inner"].concat(), Node::File(b"1\n".to_vec()));
            world.add(&[&sub[..], b"/deep/er/value"].concat(), Node::File(b"2\n".to_vec()));
            match rng.below(5) {
                0 => world.add(&[&sub[..], b"/uevent"].concat(), Node::File(Vec::new())),
                1 => world.add(&[&sub[..], b"/uevent"].concat(), Node::Link(b"uevent".to_vec())),
                2 => world.add(&[&sub[..], b"/uevent"].concat(), Node::Link(b"nowhere".to_vec())),
                3 => world.add(&[&sub[..], b"/deep/uevent"].concat(), Node::File(b"SUBSYSTEM=deep\n".to_vec())),
                _ => {},
            }
        }
        // Attributes.
        for attr in [
            &b"mtu"[..], b"size", b"name with space", b"power/control", b"dev", b"module", b"\xff", b"noperm", b"wonly",
            b"gronly", b"queue/iosched/quantum", b"sock",
        ] {
            let file = [&path[..], b"/", attr].concat();
            match rng.below(16) {
                0..=3 => {},
                4 => world.add(&file, Node::Dir),
                5 => {
                    let target = gen_link(rng, &world, parent_of(&file), b"sys/module/loop/parameters/max_loop");
                    world.add(&file, Node::Link(target));
                },
                _ => world.add(&file, Node::File(gen_content(rng))),
            }
        }
        // Around READ_VIRTUAL_BYTES_MAX, which is two bytes less than 4 MiB.
        if rng.chance(12) {
            world.add(&[&path[..], b"/rom"].concat(), Node::Sparse(4 * 1024 * 1024 - 4 + rng.below(5) as u64));
        }
    }

    // What the other ways to name a device look at: the device numbers
    // under /sys/dev, the devices of a bus, and /sys/firmware.
    world.add(b"sys/dev/block", Node::Dir);
    world.add(b"sys/dev/char", Node::Dir);
    let known = world.devices.clone();
    for number in DEVNUMS {
        let major = [b"MAJOR=", &number[..number.iter().position(|&c| c == b':').unwrap()], b"\n"].concat();
        // The devices whose uevent file has this major number.
        let with: Vec<&Vec<u8>> = known
            .iter()
            .filter(|d| match world.nodes.get(&[&d[..], b"/uevent"].concat()) {
                Some(Node::File(content)) => content.windows(major.len()).any(|w| w == major),
                _ => false,
            })
            .collect();
        for kind in [&b"block"[..], b"char"] {
            let dir = [b"sys/dev/", kind].concat();
            let link = [&dir[..], b"/", number].concat();
            let device = match rng.below(8) {
                0 | 1 => continue,
                2 => &known[rng.below(known.len())],
                _ if with.is_empty() => continue,
                _ => with[rng.below(with.len())],
            };
            if device.starts_with(b"sys/devices/") {
                world.add(&link, Node::Link(relative(&dir, device)));
            }
        }
    }
    // Files and looping links in the way.
    for dir in [&b"sys/bus/"[..], b"sys/class/", b"sys/firmware/", b"sys/module/"] {
        if rng.chance(2) {
            world.add(&[dir, b"file"].concat(), Node::File(b"no directory\n".to_vec()));
        }
        if rng.chance(2) {
            world.add(&[dir, b"loop"].concat(), Node::Link(b"loop".to_vec()));
        }
    }
    for below in [&b"drivers"[..], b"devices"] {
        world.add(&[b"sys/bus/file-in/", below].concat(), Node::File(Vec::new()));
        world.add(&[b"sys/bus/loop-in/", below].concat(), Node::Link(below.to_vec()));
    }
    let (itself, through): (&[u8], &[u8]) = (b"mixed", b"../../other/file/x");
    let (first, second) = if rng.chance(2) { (itself, through) } else { (through, itself) };
    world.add(b"sys/bus/mixed", Node::Link(first.to_vec()));
    world.add(b"sys/class/mixed", Node::Link(second.to_vec()));
    if rng.chance(2) {
        // A driver whose directory has another name than the driver.
        world.add(b"sys/bus/pci/drivers/a!b", Node::Dir);
    }
    // A module and a subsystem that are found, and a second device of the
    // same name in a directory looked into later.
    if rng.chance(3) {
        world.add(b"sys/firmware/module/loop/uevent", Node::File(b"DRIVER=other\n".to_vec()));
    }
    if rng.chance(3) {
        let s = SUBSYSTEMS[rng.below(3)];
        world.add(&[b"sys/firmware/subsystem/", s, b"/uevent"].concat(), Node::File(b"DRIVER=other\n".to_vec()));
    }
    // A driver, listed where devices are.
    if rng.chance(2) {
        world.add(b"sys/class/drivers", Node::Dir);
        world.add(b"sys/class/drivers/ahci", Node::Link(b"../../bus/pci/drivers/ahci".to_vec()));
    }
    // A disk and a terminal as they should be, most of the time.
    for (name, kind, subsystem, number) in
        [(&b"disk0"[..], &b"block"[..], &b"block"[..], &b"8:1"[..]), (b"term0", b"char", b"tty", b"4:64"), (b"odd0", b"char", b"block", b"13:0")]
    {
        if rng.chance(3) {
            continue;
        }
        let device = [b"sys/devices/", name].concat();
        let colon = number.iter().position(|&c| c == b':').unwrap();
        let uevent = [b"MAJOR=", &number[..colon], b"\nMINOR=", &number[colon + 1..], b"\n"].concat();
        world.add(&device, Node::Dir);
        world.add(&[&device[..], b"/uevent"].concat(), Node::File(uevent));
        world.add(&[&device[..], b"/subsystem"].concat(), Node::Link([b"../../class/", subsystem].concat()));
        world.add(&[b"sys/dev/", kind, b"/", number].concat(), Node::Link([b"../../devices/", name].concat()));
        if rng.chance(2) {
            // And under a number next to its own.
            let next: &[u8] = if number == b"8:1" { b"8:2" } else { b"4:65" };
            world.add(&[b"sys/dev/", kind, b"/", next].concat(), Node::Link([b"../../devices/", name].concat()));
        }
        world.add(&[b"sys/class/", subsystem, b"/", name].concat(), Node::Link([b"../../devices/", name].concat()));
        world.devices.push(device);
    }
    for device in &known {
        if !device.starts_with(b"sys/devices/") {
            continue;
        }
        let name = &device[device.iter().rposition(|&c| c == b'/').unwrap() + 1..];
        let s = SUBSYSTEMS[rng.below(SUBSYSTEMS.len())];
        if s != b"net" && rng.chance(3) {
            let dir = [b"sys/bus/", s, b"/devices"].concat();
            world.add(&[&dir[..], b"/", name].concat(), Node::Link(relative(&dir, device)));
            // And the same name in the class, for this device or another.
            if rng.chance(2) {
                let dir = [b"sys/class/", s].concat();
                let other = if rng.chance(2) { device } else { &known[rng.below(known.len())] };
                if other.starts_with(b"sys/devices/") {
                    world.add(&[&dir[..], b"/", name].concat(), Node::Link(relative(&dir, other)));
                }
            }
        }
        if rng.chance(4) {
            let dir = [b"sys/firmware/", s].concat();
            world.add(&[&dir[..], b"/", name].concat(), Node::Dir);
            match rng.below(4) {
                0 => world.add(&[&dir[..], b"/", name, b"/uevent"].concat(), Node::File(gen_uevent(rng))),
                // With the subsystem it is asked for by, which it must not have.
                1 => world.add(&[&dir[..], b"/", name, b"/uevent"].concat(), Node::File([b"SUBSYSTEM=", s, b"\n"].concat())),
                _ => {},
            }
        }
        // Under another name in a class.
        if rng.chance(6) {
            let dir = [b"sys/class/", s].concat();
            world.add(&[&dir[..], b"/alias"].concat(), Node::Link(relative(&dir, device)));
        }
    }

    // udev's database: a file for some of the ids a device here can
    // have.
    world.add(b"run/udev/data", Node::Dir);
    let mut ids: Vec<Vec<u8>> = Vec::new();
    for devnum in ["8:1", "259:131072", "4:64", "180:7", "13:0", "4095:1048575"] {
        ids.push(format!("b{devnum}").into_bytes());
        ids.push(format!("c{devnum}").into_bytes());
    }
    ids.push(b"n3".to_vec());
    ids.push(b"n17".to_vec());
    for s in SUBSYSTEMS {
        ids.push([b"+drivers:", *s, b":ahci"].concat());
        for name in NAMES {
            ids.push([b"+", *s, b":", *name].concat());
        }
    }
    for id in ids {
        let file = [b"run/udev/data/", &id[..]].concat();
        match rng.below(24) {
            0..=3 => {},
            7 => world.add(&file, Node::Dir),
            8 => world.add(&file, Node::Link(b"nowhere".to_vec())),
            9 => world.add(&file, Node::Link(b"n3".to_vec())),
            10 => world.add(&file, Node::File(Vec::new())),
            _ => world.add(&file, Node::File(gen_db(rng))),
        }
    }

    // A chain of links, shorter or longer than a path may take to resolve.
    {
        let length = 118 + rng.below(14);
        let target = devices[rng.below(devices.len())].clone();
        world.add(b"sys/chain", Node::Dir);
        world.add(b"sys/chain/l0", Node::Link(relative(b"sys/chain", &target)));
        for i in 1..=length {
            world.add(format!("sys/chain/l{i}").as_bytes(), Node::Link(format!("l{}", i - 1).into_bytes()));
        }
        world.add(b"sys/chain/end", Node::Link(format!("l{length}").into_bytes()));
    }
    world.add(b"sys/loop-a", Node::Link(b"loop-b".to_vec()));
    world.add(b"sys/loop-b", Node::Link(b"loop-a".to_vec()));

    // Take permissions from some of what is below /sys/devices.
    if rng.chance(2) {
        let below: Vec<Vec<u8>> = world
            .nodes
            .iter()
            .filter(|(p, n)| p.starts_with(b"sys/devices/") && !matches!(n, Node::Link(_)))
            .map(|(p, _)| p.clone())
            .collect();
        let dirs: Vec<Vec<u8>> =
            below.iter().filter(|p| matches!(world.nodes.get(&p[..]), Some(Node::Dir))).cloned().collect();
        for _ in 0..1 + rng.below(4) {
            let among = if rng.chance(3) || dirs.is_empty() { &below } else { &dirs };
            if !among.is_empty() {
                let path = among[rng.below(among.len())].clone();
                world.locked.insert(path, [0o000, 0o100, 0o200, 0o300, 0o400, 0o600][rng.below(6)]);
            }
        }
    }
    // And from udev's database.
    if rng.chance(4) {
        let files: Vec<Vec<u8>> = world
            .nodes
            .iter()
            .filter(|(p, n)| p.starts_with(b"run/udev/data/") && !matches!(n, Node::Link(_)))
            .map(|(p, _)| p.clone())
            .collect();
        for path in files {
            if rng.chance(4) {
                world.locked.insert(path, [0o000, 0o200][rng.below(2)]);
            }
        }
        if rng.chance(4) {
            world.locked.insert(b"run/udev/data".to_vec(), [0o000, 0o400, 0o600][rng.below(3)]);
        }
    }
    world
}

/// A path to ask for: one of the tree's, written this way or that, or
/// one that is not there.
fn gen_path(rng: &mut Rng, world: &World) -> Vec<u8> {
    let paths = world.paths();
    let dirs = world.dirs();
    let pick = match rng.below(10) {
        0 => &paths[rng.below(paths.len())],
        1 | 2 => &dirs[rng.below(dirs.len())],
        _ => &world.devices[rng.below(world.devices.len())],
    };
    let mut path = [b"/", &pick[..]].concat();
    match rng.below(64) {
        0 => path.push(b'/'),
        1 => path.extend_from_slice(b"/."),
        2 if matches!(world.nodes.get(&pick[..]), Some(Node::Dir)) => {
            // Up and down again, from a directory: from a link that
            // leads to the root this would go above the root, which is
            // not the tree.
            let name = path[path.iter().rposition(|&c| c == b'/').unwrap() + 1..].to_vec();
            path.extend_from_slice(b"/../");
            path.extend_from_slice(&name);
        },
        3 => path = path.split(|&c| c == b'/').collect::<Vec<_>>().join(&b"//"[..]),
        4 => path.extend_from_slice(b"/nope"),
        5 => path = [b"/sys/./", &path[5.min(path.len())..]].concat(),
        6 => path = b"/sys".to_vec(),
        7 => path = b"/sys/".to_vec(),
        8 => path = b"/sysfoo".to_vec(),
        9 => path = path[1..].to_vec(),
        10 => path = Vec::new(),
        11 => path.extend_from_slice(&[b"/", &vec![b'a'; 255 + rng.below(2)][..]].concat()),
        12 | 16 | 17 => path = b"/sys/chain/end".to_vec(),
        18 | 19 => {
            // Through a file: nothing is under one, not even "..".
            let files: Vec<&Vec<u8>> = world.nodes.iter().filter(|(_, n)| matches!(n, Node::File(_))).map(|(p, _)| p).collect();
            let file = files[rng.below(files.len())];
            let name = [b"/../", &file[file.iter().rposition(|&c| c == b'/').map_or(0, |i| i + 1)..]].concat();
            let tail: &[u8] = match rng.below(3) {
                0 => b"/..",
                1 => b"/x",
                // Back to the file itself, by way of itself.
                _ => &name,
            };
            path = [b"/", &file[..], tail].concat();
        },
        13 => path = b"/sys/loop-a".to_vec(),
        14 => path = b"/other/dir".to_vec(),
        15 => path = b"/sys/class/../devices".to_vec(),
        20..=23 => {
            // Up from a directory that may not let the user do that.
            let locked: Vec<&Vec<u8>> =
                world.locked.keys().filter(|p| p.starts_with(b"sys/") && matches!(world.nodes.get(&p[..]), Some(Node::Dir))).collect();
            if !locked.is_empty() {
                let dir = locked[rng.below(locked.len())];
                let name = dir[dir.iter().rposition(|&c| c == b'/').map_or(0, |i| i + 1)..].to_vec();
                let tail: &[u8] = match rng.below(4) {
                    0 => b"",
                    1 => b"/",
                    2 => b"/uevent/..",
                    _ => &[b"/", &name[..]].concat(),
                };
                path = [b"/", &dir[..], b"/..", tail].concat();
            }
        },
        _ => {},
    }
    path
}

fn gen_calls(rng: &mut Rng) -> String {
    const PLAIN: &[&str] = &[
        "syspath", "devpath", "sysname", "sysnum", "subsystem", "drvsub", "devtype", "devnum", "driver", "devname",
        "ifindex", "diskseq", "id", "up", "up", "top",
    ];
    const ATTRS: &[&[u8]] = &[
        b"mtu", b"size", b"name with space", b"power/control", b"dev", b"mtu", b"size", b"power/control", b"uevent",
        b"mtu", b"size", b"name with space", b"power/control", b"dev", b"mtu", b"size", b"power/control", b"uevent",
        b"uevent", b"subsystem", b"driver", b"module", b"mtu", b"size", b"name with space", b"power/control", b"dev",
        b"\xff", b"", b".", b"..", b"../uevent", b"/uevent", b"//mtu", b"./mtu", b"mtu/", b"nope", b"power",
        b"power/../mtu", b"subsystem/uevent", b"driver/module", b"real-uevent", b"mtu/x", b"../../sys/module",
        b"./size", b"size/", b"power//control", b"power/./control", b"uevent/../uevent", b"uevent/../mtu",
        b"device/../size", b"/../size", b"/size", b"/../mtu", b"/mtu", b"..//size", b"/../", b"/", b"/.",
    ];
    // Ways to write the name of one attribute, or of the one with the same
    // name a directory further up: which of them are the same name to the
    // cache, and which are not.
    const WAYS: &[(&[u8], &[u8])] = &[
        (b"/../", b""), (b"/", b""), (b"", b""), (b"../", b""), (b"./", b""), (b"//", b""), (b"/./", b""), (b"/.//../", b""),
        (b"/./../", b""), (b"..//./", b""), (b"", b"/"), (b"", b"/."), (b"/", b"//"), (b"power/../", b""), (b"/power/../", b""),
        (b"/../", b"/"), (b"./../", b"/."),
    ];
    // No name goes up more than two directories, and none goes up after
    // a component that may be a link to the root: every device is at
    // least that far below the root, and above the root is not the tree.
    const DB: &[&str] = &[
        "props", "pfirst", "pnext", "pnext", "tags", "ctags", "links", "tfirst", "tnext", "cfirst", "cnext", "lfirst",
        "lnext", "init", "usec", "props", "tags", "init", "usec", "init", "sysattrs", "sysattrs", "sfirst", "snext",
        "snext", "children", "children", "kfirst", "knext", "knext",
    ];
    const PROPS: &[&[u8]] = &[
        b"ID_MODEL", b"ID_SERIAL", b"SUBSYSTEM", b"DEVNAME", b"TAGS", b"CURRENT_TAGS", b"DEVLINKS",
        b"USEC_INITIALIZED", b"DEVPATH", b"MAJOR", b"MINOR", b"DRIVER", b"IFINDEX", b"DEVTYPE", b".HIDDEN", b"K",
        b"NOPE", b"", b"KEY", b"ID_PATH", b"DISKSEQ", b"INTERFACE",
    ];
    const TAGS: &[&[u8]] = &[b"systemd", b"seat", b"uaccess", b"power-switch", b"x_y-9", b"nope", b"", b"bad tag"];
    let mut out = String::new();
    for _ in 0..2 + rng.below(12) {
        if rng.chance(16) {
            let name = [&b"size"[..], b"mtu", b"dev", b"nope"][rng.below(4)];
            for _ in 0..2 + rng.below(3) {
                let (before, after) = WAYS[rng.below(WAYS.len())];
                out.push_str(&format!(" attr:{}", hex(&[before, name, after].concat())));
            }
        }
        if rng.chance(40) {
            // By its value as a string only, which is empty: the content is
            // long.
            out.push_str(&format!(" attr:{}", hex(b"rom")));
        }
        out.push(' ');
        if rng.chance(3) {
            match rng.below(6) {
                0 | 1 => out.push_str(&format!("prop:{}", hex(PROPS[rng.below(PROPS.len())]))),
                2 => {
                    let which = if rng.chance(2) { "hastag" } else { "hasctag" };
                    out.push_str(&format!("{which}:{}", hex(TAGS[rng.below(TAGS.len())])));
                },
                _ => out.push_str(DB[rng.below(DB.len())]),
            }
            continue;
        }
        match rng.below(10) {
            0 | 1 => out.push_str(&format!("attr:{}", hex(ATTRS[rng.below(ATTRS.len())]))),
            2 => out.push_str(&format!("attrsize:{}", hex(ATTRS[rng.below(ATTRS.len())]))),
            3 => {
                let subsystem = hex(SUBSYSTEMS[rng.below(3)]);
                let devtype = match rng.below(4) {
                    0 => hex(b"disk"),
                    1 => hex(b""),
                    _ => "-".to_owned(),
                };
                out.push_str(&format!("pws:{subsystem}:{devtype}"));
            },
            _ => out.push_str(PLAIN[rng.below(PLAIN.len())]),
        }
    }
    out
}

/// What a line says happened, for the tally: the result of making the
/// device.
fn outcome(line: &str) -> String {
    line.split(' ').next().unwrap_or_default().to_owned()
}

#[test]
fn matches_upstream_on_generated_trees() {
    let Some(oracle) = Oracle::from_env(6000) else {
        return;
    };
    let mut rng = Rng(oracle.seed);
    let base = std::env::temp_dir().join(format!("sd-oxide-device-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let per_world = 60;
    let mut cases = 0;
    let mut differences = 0;
    let mut tally: BTreeMap<String, usize> = BTreeMap::new();
    let mut calls: BTreeMap<String, (usize, usize)> = BTreeMap::new();
    let mut seen: BTreeMap<&str, usize> = BTreeMap::new();
    let mut world_number = 0;
    std::fs::create_dir_all(&base).unwrap();
    if std::fs::metadata(&base).unwrap().uid() == 0 {
        eprintln!("root may search and read everything, not comparing what other users may not");
    }
    while cases < oracle.cases {
        world_number += 1;
        let root = base.join(format!("w{world_number}"));
        let world = gen_world(&mut rng, root.clone());
        world.write();
        let tree = Tree::at(root.clone());

        let commands: Vec<String> =
            (0..per_world)
                .map(|_| {
                    if rng.chance(4) {
                        format!("{}{}", gen_other(&mut rng, &world), gen_calls(&mut rng))
                    } else {
                        format!("dev {}{}", hex(&gen_path(&mut rng, &world)), gen_calls(&mut rng))
                    }
                })
                .collect();
        let mut script = vec![format!("root {}", hex(root.as_os_str().as_encoded_bytes()))];
        script.extend(commands.iter().cloned());
        let theirs = oracle.run(&script);
        assert_eq!(theirs.len(), script.len(), "the oracle answered {} of {} commands", theirs.len(), script.len());

        for (command, their) in commands.iter().zip(&theirs[1..]) {
            let our = ours(&tree, command);
            cases += 1;
            *tally.entry(format!("{} {}", command.split(' ').next().unwrap(), outcome(their))).or_default() += 1;
            for word in their.split(' ').skip(1) {
                let (call, result) = word.split_once('=').unwrap_or((word, ""));
                for (what, found) in [
                    ("devices with a database", word == "init=1"),
                    ("lists of tags", word.starts_with("tags=x")),
                    ("lists of current tags", word.starts_with("ctags=x")),
                    ("lists of device links", word.starts_with("links=x")),
                    ("property iterations at their end or cut short", word == "pnext=null"),
                    ("lists of attributes", word.starts_with("sysattrs=x")),
                    ("lists of children", word.starts_with("children=x")),
                    ("children in a directory below", result.split(',').any(|i| call == "children" && i.split('>').next().is_some_and(|p| p.contains("2f")))),
                    ("attributes in a directory below", result.split(',').any(|i| call == "sysattrs" && i.contains("2f"))),
                ] {
                    *seen.entry(what).or_default() += usize::from(found);
                }
                let entry = calls.entry(call.to_owned()).or_default();
                if result.starts_with('-') {
                    entry.1 += 1;
                } else {
                    entry.0 += 1;
                }
            }
            if &our != their {
                differences += 1;
                if differences <= 10 {
                    let words: Vec<&str> = command.split(' ').collect();
                    eprintln!(
                        "tree:     {}\nnamed:    {}\ncommand:  {command}\nupstream: {their}\nours:     {our}",
                        root.display(),
                        words
                            .iter()
                            .take(4)
                            .take_while(|w| !w.contains(':') && !w.chars().all(|c| c.is_ascii_lowercase()) || **w == words[0])
                            .map(|w| if w.starts_with('x') { format!("{:?}", String::from_utf8_lossy(&unhex(w))) } else { (*w).to_owned() })
                            .collect::<Vec<_>>()
                            .join(" ")
                    );
                }
            }
        }
        if differences == 0 {
            world.remove();
        }
    }
    if differences == 0 {
        let _ = std::fs::remove_dir_all(&base);
    }
    eprintln!("  devices: {}", tally.iter().map(|(k, v)| format!("{k} {v}")).collect::<Vec<_>>().join(", "));
    for (call, (ok, failed)) in &calls {
        eprintln!("  {call}: {ok} ok, {failed} errors");
    }
    eprintln!("  seen: {}", seen.iter().map(|(k, v)| format!("{v} {k}")).collect::<Vec<_>>().join(", "));
    eprintln!("sd-device, generated trees: compared {cases} cases, {differences} differences");
    assert!(differences == 0, "{differences} differences");
    // A generator that no longer makes one of these would compare less
    // without a word.
    let never: Vec<&str> = seen.iter().filter(|(_, n)| **n == 0).map(|(k, _)| *k).collect();
    if oracle.cases >= 6000 {
        assert!(!seen.is_empty(), "no call was answered");
        assert!(never.is_empty(), "never seen: {}", never.join(", "));
    }
}

/// Database files about as large as upstream reads, and tags and device
/// links about as long as they may be. The large files are holes: one that
/// is read has no entries but makes the device initialized, and one that
/// is too large is `E2BIG` each time it is asked for.
#[test]
fn matches_upstream_on_the_limits_of_a_database() {
    let Some(oracle) = Oracle::from_env(6000) else {
        return;
    };
    const MIB: u64 = 1024 * 1024;
    let base = std::env::temp_dir().join(format!("sd-oxide-device-{}-large", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    // Not the very byte where it turns: that is up to malloc().
    let sizes = [MIB, 64 * MIB - 2, 64 * MIB - 1, 64 * MIB, 64 * MIB + 1, 64 * MIB + 8192, 65 * MIB, 200 * MIB];
    // Each with whether the device is initialized: 1, or -7 for E2BIG.
    let mut files: Vec<(String, Node, &str)> = Vec::new();
    for size in sizes {
        files.push((format!("{size} bytes"), Node::Sparse(size), if size <= 64 * MIB + 1 { "1" } else { "-7" }));
    }
    for length in 254..=257 {
        for key in ["G:", "Q:", "S:", "S:by/"] {
            let line = format!("{key}{}\n", "t".repeat(length));
            files.push((format!("{key} and {length} characters"), Node::File(line.into_bytes()), "1"));
        }
    }
    // PATH_MAX is 4096, with the NUL, and "/dev/" goes in front.
    for length in 4086..=4095 {
        let mut link = format!("{}/", "p".repeat(99)).repeat(41);
        link.truncate(length);
        files.push((format!("a link of {length} characters"), Node::File(format!("S:{link}\n").into_bytes()), "1"));
    }
    let mut world = World::new(base.clone());
    let mut commands = Vec::new();
    let mut expected = Vec::new();
    for (i, (what, node, init)) in files.into_iter().enumerate() {
        let n = i + 1;
        world.add(format!("sys/devices/eth{n}/uevent").as_bytes(), Node::File(format!("IFINDEX={n}\n").into_bytes()));
        world.add(format!("run/udev/data/n{n}").as_bytes(), node);
        commands.push(format!("dev {} tags ctags links props init", hex(format!("/sys/devices/eth{n}").as_bytes())));
        expected.push((what, format!(" init={init}")));
    }
    world.write();
    let mut script = vec![format!("root {}", hex(base.as_os_str().as_encoded_bytes()))];
    script.extend(commands.iter().cloned());
    let theirs = oracle.run(&script);
    let tree = Tree::at(base);
    let mut differences = 0;
    for ((command, their), (what, init)) in commands.iter().zip(&theirs[1..]).zip(&expected) {
        let our = ours(&tree, command);
        if &our != their {
            differences += 1;
            eprintln!("{what}\nupstream: {their}\nours:     {our}");
        }
        assert!(their.ends_with(init), "{what}: {their}");
    }
    world.remove();
    eprintln!("sd-device, limits of a database: compared {} cases, {differences} differences", commands.len());
    assert!(differences == 0, "{differences} differences");
}
