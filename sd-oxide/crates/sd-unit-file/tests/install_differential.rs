// SPDX-License-Identifier: LGPL-2.1-or-later
//! Differential test for the state of unit files: random trees of unit
//! files, masks, aliases, linked unit files, drop-ins and enablement
//! symlinks are given to systemd v263's `systemctl --root=DIR is-enabled`
//! and to `install::unit_file_state()`, and the two must say the same of
//! every name: the state, "not-found", or the same error.
//!
//! Half of the trees are asked about as the system manager's, half as the
//! units of all users (`--global`). A third test asks about the unit
//! files this machine has, without a root directory, where no systemd
//! runs. In every other pair of trees `--root=` names the root directory
//! by a symlink or by a path with ".." in it. `states_without_permission`
//! does something only when it is not run as root.
//!
//! Environment:
//! - `SD_ORACLE_SYSTEMCTL`: v263's `systemctl`. Skipped when unset.
//! - `SD_ORACLE_CASES`: names to ask about (default 12000).
//! - `SD_ORACLE_SEED`: PRNG seed.
//! - `SD_ORACLE_SKIP=1`: skip.
//! - `SD_INSTALL_KEEP=1`: keep the trees.
//!
//! `matches_upstream_on_changes` makes each tree twice and runs a few
//! random `mask`, `unmask`, `link`, `disable`, `enable`, `reenable`,
//! `add-wants`, `add-requires`, `set-default`, `get-default` and `revert`
//! operations, v263's
//! `systemctl` on one copy and `install::mask()` and the others on the
//! other. After each
//! one the lines with which `systemctl` reports a change or a failure,
//! whether it failed, and every file, directory and symlink of the two
//! trees, with its mode, must be the same. The config-parse /
//! `unit_file_load` diagnostics it logs while reading the unit files
//! (`is_parse_warning`) are compared too, against the install path's
//! warning channel, and so are the symlink-resolution warnings
//! (`is_symlink_warning`, #421) and the chase/`rm_rf` warnings
//! (`is_chase_warning`, #422). The remaining lines it logs, such as the
//! world-writability notices under a permissive umask, are only counted.
//! The lines are
//! compared as a set: the order of removals is the order in which the
//! file system lists a directory. `changes_under_other_umasks` runs that
//! test again with umasks other than the one it was started with, and
//! `directories_under_umasks_that_lock_them` makes directories under umasks
//! that take a right from their owner until their mode is set.
//! `directories_without_permission` does something only when it is not run
//! as root.
//!
//! Everything a tree holds is made below its root directory by
//! `World::place()`, which makes no file through a symlink: the kernel
//! would follow an absolute one to this machine's own directories. Before
//! an operation that changes a tree `World::assert_contained()` fails the
//! test if a symlink that a directory may be looked for behind leads out.
//!
//! `planted_bugs_are_noticed` changes our answer in one way at a time and
//! fails unless each change shows up as a difference.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]

mod common;

use common::{report, Rng};
use sd_unit_file::install::{self, unit_file_state, Change, Dependency, Flags, InstallPaths};
use sd_unit_file::lookup::LookupPaths;
use sd_unit_file::resolve::Scope;
use std::collections::BTreeMap;
use std::ffi::OsString;
use std::fmt::Write as _;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::{MetadataExt, PermissionsExt};
use std::path::{Component, Path, PathBuf};
use std::process::Command;

fn systemctl() -> Option<OsString> {
    if std::env::var_os("SD_ORACLE_SKIP").is_some() {
        eprintln!("SD_ORACLE_SKIP set, not comparing unit file states");
        return None;
    }
    let v = std::env::var_os("SD_ORACLE_SYSTEMCTL");
    if v.is_none() {
        eprintln!("SD_ORACLE_SYSTEMCTL not set, not comparing unit file states");
    }
    v
}

/// Whether a line `systemctl` logs to stderr is one of the config-parse /
/// `unit_file_load` diagnostics this test compares (U6.12a, issue #420):
/// the warnings and errors raised in `src/shared/conf-parser.c` and in
/// `unit_file_load()` / `config_parse_alias()` /
/// `config_parse_default_instance()` of `src/shared/install.c`. The
/// symlink-resolution (#421) and chase/`rm_rf` (#422) families are matched
/// by `is_symlink_warning` and `is_chase_warning`. The line is already
/// root-neutralized; only its message tail is matched here, which is
/// root-independent.
fn is_parse_warning(l: &str) -> bool {
    l.ends_with(" cannot be templated, ignoring.")
        || (l.contains(": Unknown section '") && l.ends_with("'. Ignoring."))
        || (l.contains("Alias= is not allowed for ") && l.ends_with(" units, ignoring."))
        || l.ends_with(": DefaultInstance= only makes sense for template units, ignoring.")
        || l.ends_with(": Missing '=', ignoring line.")
        || l.ends_with(": Missing key name before '=', ignoring line.")
        || l.ends_with(": Assignment outside of section. Ignoring.")
        || l.contains(": Invalid section header '")
        || l.contains(": Section header invalid '")
        || (l.contains(": Unknown key '") && l.ends_with("' in section [Install], ignoring."))
        || l.contains(": String is not UTF-8 clean, ignoring assignment")
        || l.contains(": Invalid DefaultInstance= value \"")
        || l.contains(": Failed to resolve instance name in DefaultInstance=\"")
        || l.contains(": Failed to resolve unit name in Also=\"")
}

/// Whether a line is one of the symlink-resolution warnings this test now
/// compares (U6.12b, issue #421): the diagnostics
/// `unit_file_resolve_symlink()` and `unit_validate_alias_symlink_or_warn()`
/// log in `src/shared/unit-file.c`. The chase/`rm_rf` family (#422) — the
/// "Failed to determine whether ... is the root file system" and "Attempted
/// to remove entire root file system" lines of `src/shared/rm-rf.c` — is
/// matched by `is_chase_warning`. The line is already root-neutralized.
fn is_symlink_warning(l: &str) -> bool {
    (l.contains(": symlink target name type \"") && l.ends_with(" does not match source, rejecting."))
        || (l.contains(": symlink target \"") && l.ends_with(" has incompatible suffix, rejecting."))
        || l.ends_with(": symlinks are not allowed for units of this type, rejecting.")
        || (l.contains(": unit symlink target \"") && l.ends_with(" instance name doesn't match, rejecting."))
        || (l.contains(": templates not allowed for ") && l.ends_with(" units, rejecting."))
        || (l.contains(": not a valid unit name \"") && !l.contains(" points to \""))
        || (l.contains(" points to \"") && l.contains("\" which is not a valid unit name: "))
        || (l.starts_with("Suspicious symlink ") && l.ends_with(", treating as alias."))
        || (l.starts_with("Failed to resolve symlink ") && l.contains(" pointing to "))
}

/// Whether a line is one of the chase / `rm_rf` warnings this test now
/// compares (U6.12c, issue #422): the two diagnostics `rm_rf_at()` logs in
/// `src/shared/rm-rf.c` when it reaches, and refuses to remove, the root
/// file system (through the symlink chase of `path_is_root_at()`). They
/// surface while `systemctl revert` removes unit-file symlinks and drop-in
/// directories. The line is already root-neutralized; the path in the first
/// is inside the message and root-independent after that.
fn is_chase_warning(l: &str) -> bool {
    (l.starts_with("Failed to determine whether '") && l.contains("' is the root file system: "))
        || l == "Attempted to remove entire root file system, and we can't allow that."
}

struct Scratch {
    dir: PathBuf,
}

impl Drop for Scratch {
    fn drop(&mut self) {
        if std::env::var_os("SD_INSTALL_KEEP").is_none() {
            let _ = std::fs::remove_dir_all(&self.dir);
        }
    }
}

impl Scratch {
    fn new(tag: &str) -> Scratch {
        let dir = std::env::temp_dir().join(format!("sdox-{}-inst-{tag}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        Scratch { dir: dir.canonicalize().unwrap() }
    }
}

/// A root directory.
struct World {
    root: PathBuf,
    /// What `--root=` and our port are given for it.
    given: PathBuf,
    scope: Scope,
    /// For `Scope::User`: the environment `systemctl --user` and our port
    /// read the home and runtime directories from, so the whole user search
    /// path lies below the sandbox. Empty for the system and `--global`
    /// scopes, which `--root=` sandboxes instead.
    env: Vec<(OsString, OsString)>,
    /// Lines of `systemctl` that were not compared.
    other_lines: std::sync::atomic::AtomicUsize,
}

const SYSTEM_DIRS: &[&str] = &[
    "/etc/systemd/system",
    "/etc/systemd/system",
    "/run/systemd/system",
    "/usr/lib/systemd/system",
    "/usr/lib/systemd/system",
    "/usr/local/lib/systemd/system",
    "/run/systemd/generator",
    "/run/systemd/generator.late",
    "/run/systemd/transient",
    "/etc/systemd/system.control",
    "/run/systemd/system.control",
    "/etc/systemd/system.attached",
];

const GLOBAL_DIRS: &[&str] = &[
    "/etc/systemd/user",
    "/etc/systemd/user",
    "/run/systemd/user",
    "/usr/lib/systemd/user",
    "/usr/lib/systemd/user",
    "/usr/local/lib/systemd/user",
    "/usr/share/systemd/user",
    "/etc/xdg/systemd/user",
];

/// The sandboxable directories of one user's manager (`--user`), all below
/// the sandbox once `$HOME` and `$XDG_RUNTIME_DIR` point into it: the
/// persistent config (where enabling writes), the runtime config, the data
/// directory, the control directory, and the generator and transient
/// directories. The hard-coded system-wide user directories (`/etc/systemd/
/// user`, `/usr/lib/systemd/user`, …) are read by `systemctl` and by our
/// port alike and stay off this list, since nothing is written to them. The
/// indices carry the roles `gen_world` gives them: 0 is the config directory
/// and 3 the "vendor" slot (here a plain search directory, since a user
/// manager has no vendor directory).
const USER_DIRS: &[&str] = &[
    "/home/.config/systemd/user",
    "/home/.config/systemd/user",
    "/run/systemd/user",
    "/home/.local/share/systemd/user",
    "/home/.local/share/systemd/user",
    "/home/.config/systemd/user.control",
    "/run/systemd/generator",
    "/run/systemd/transient",
];

/// The environment that puts a user manager's search path below `root`:
/// `$HOME` at `root/home`, `$XDG_RUNTIME_DIR` at `root/run`. `$XDG_CONFIG_HOME`
/// and `$XDG_DATA_HOME` are left unset, so they default to `$HOME/.config`
/// and `$HOME/.local/share`, which is what `USER_DIRS` assumes.
fn user_env(root: &Path) -> Vec<(OsString, OsString)> {
    vec![
        (OsString::from("HOME"), root.join("home").into_os_string()),
        (OsString::from("XDG_RUNTIME_DIR"), root.join("run").into_os_string()),
    ]
}

impl World {
    fn new(root: PathBuf, scope: Scope) -> World {
        std::fs::create_dir_all(&root).unwrap();
        // A user manager has no root directory; its search path is placed
        // below the sandbox through the environment instead.
        let env = if scope == Scope::User { user_env(&root) } else { Vec::new() };
        World { given: root.clone(), root, scope, env, other_lines: Default::default() }
    }

    /// The same tree, and `--root=` names it by another path in every
    /// other of the trees `n`: by a symlink, or with ".." in it.
    fn named_otherwise(mut self, n: usize) -> World {
        let name = self.root.file_name().unwrap().to_str().unwrap().to_owned();
        match n % 8 {
            2 | 3 => {
                self.given = self.root.with_file_name(format!("{name}-link"));
                let _ = std::fs::remove_file(&self.given);
                std::os::unix::fs::symlink(&name, &self.given).unwrap();
            }
            6 | 7 => self.given = self.root.join("..").join(&name),
            _ => {}
        }
        self
    }

    /// The names in the unit directories, files and symlinks alike.
    fn present(&self) -> Vec<String> {
        let mut names = std::collections::BTreeSet::new();
        for dir in self.dirs() {
            for entry in std::fs::read_dir(self.at(dir)).into_iter().flatten().filter_map(Result::ok) {
                let name = entry.file_name().to_string_lossy().into_owned();
                if NAMES.contains(&name.as_str()) {
                    names.insert(name);
                }
            }
        }
        names.into_iter().collect()
    }

    /// This machine as it is.
    fn host(scope: Scope) -> World {
        World { root: PathBuf::new(), given: PathBuf::new(), scope, env: Vec::new(), other_lines: Default::default() }
    }

    fn dirs(&self) -> &'static [&'static str] {
        match self.scope {
            Scope::System => SYSTEM_DIRS,
            Scope::Global => GLOBAL_DIRS,
            Scope::User => USER_DIRS,
        }
    }

    fn at(&self, path: &str) -> PathBuf {
        self.root.join(path.trim_start_matches('/'))
    }

    /// Where `path` is below the root directory, with the directories above
    /// it made. `None` when something is there already, or when one of the
    /// directories is a file or a symlink. The kernel knows nothing of the
    /// root directory: through a symlink such as `d.target.wants ->
    /// /usr/lib/systemd/system/d.target.wants` it would write to this
    /// machine's own unit files.
    fn place(&self, path: &str) -> Option<PathBuf> {
        assert!(self.root.is_absolute() && self.root != Path::new("/"), "no root directory to write {path} to");
        let parts: Vec<&str> = path.split('/').filter(|c| !c.is_empty()).collect();
        assert!(!parts.iter().any(|c| *c == ".." || *c == "."), "{path} may be outside of the root directory");
        let (last, dirs) = parts.split_last().unwrap();
        let mut at = self.root.clone();
        for dir in dirs {
            at.push(dir);
            match at.symlink_metadata() {
                Ok(meta) if meta.is_dir() => {}
                Ok(_) => return None,
                Err(_) => std::fs::create_dir(&at).unwrap(),
            }
        }
        at.push(last);
        at.symlink_metadata().is_err().then_some(at)
    }

    /// Fail unless what is written to this tree stays in it. Upstream and
    /// our port go through the directories of the search path and through
    /// those below them that are not named after a unit, such as
    /// `d.target.wants` and `a.service.d`. A symlink in the place of one of
    /// these must lead to somewhere below the root directory for the
    /// kernel, too. A symlink named after a unit is replaced or removed and
    /// never gone through.
    fn assert_contained(&self) {
        assert!(self.root.is_absolute() && self.root != Path::new("/"), "no root directory");
        let mut todo = vec![self.root.clone()];
        while let Some(dir) = todo.pop() {
            for entry in std::fs::read_dir(&dir).unwrap() {
                let path = entry.unwrap().path();
                let meta = path.symlink_metadata().unwrap();
                if meta.is_dir() {
                    todo.push(path);
                } else if meta.is_symlink() && !named_after_a_unit(&path) {
                    let target = std::fs::read_link(&path).unwrap();
                    // Never a directory.
                    if target == Path::new("/dev/null") {
                        continue;
                    }
                    let mut at = dir.clone();
                    for part in target.components() {
                        match part {
                            Component::Normal(c) => at.push(c),
                            Component::ParentDir => assert!(at.pop()),
                            Component::CurDir => {}
                            Component::RootDir | Component::Prefix(_) => at = PathBuf::from("/"),
                        }
                        let leads_out = |p: &Path| !p.starts_with(&self.root);
                        let out = leads_out(&at) || at.canonicalize().is_ok_and(|p| leads_out(&p));
                        assert!(!out, "{} -> {} leads out of the root directory", path.display(), target.display());
                    }
                }
            }
        }
    }

    /// Write a file unless something is there.
    fn write(&self, path: &str, contents: &str) {
        if let Some(p) = self.place(path) {
            std::fs::write(p, contents).unwrap();
        }
    }

    fn symlink(&self, path: &str, target: &str) {
        if let Some(p) = self.place(path) {
            std::os::unix::fs::symlink(target, p).unwrap();
        }
    }

    /// A symlink to a directory. Unless it may be absolute, it is one that
    /// stays below the root directory for the kernel too.
    fn symlink_to_dir(&self, path: &str, target: &str, absolute: bool) {
        if absolute {
            return self.symlink(path, target);
        }
        let above = path.split('/').filter(|c| !c.is_empty()).count() - 1;
        self.symlink(path, &format!("{}{}", "../".repeat(above), target.trim_start_matches('/')));
    }

    /// Set the scope flag and the sandboxing on a `systemctl` command whose
    /// environment was cleared: `--root=` for the system and `--global`
    /// scopes, or `--user` with the home and runtime environment for a user
    /// manager, which `--root=` cannot sandbox (upstream refuses the two
    /// together).
    fn configure(&self, cmd: &mut Command) {
        match self.scope {
            Scope::System => {}
            Scope::Global => {
                cmd.arg("--global");
            }
            Scope::User => {
                cmd.arg("--user");
                cmd.envs(self.env.iter().map(|(k, v)| (k, v)));
                return;
            }
        }
        if !self.root.as_os_str().is_empty() {
            cmd.arg("--root").arg(&self.given);
        }
    }

    /// The environment our port reads, matching what [`World::configure`]
    /// gives `systemctl`.
    fn getenv(&self) -> impl Fn(&str) -> Option<Vec<u8>> + '_ {
        move |name: &str| self.env.iter().find(|(k, _)| k == name).map(|(_, v)| v.as_os_str().as_bytes().to_vec())
    }

    /// What our port is given for the root directory: none for a user
    /// manager (its search path comes from the environment instead).
    fn root_arg(&self) -> Option<&Path> {
        (self.scope != Scope::User).then_some(self.given.as_path())
    }

    /// What v263 says of `name`.
    fn upstream(&self, systemctl: &OsString, name: &str) -> String {
        let mut cmd = Command::new(systemctl);
        cmd.env_clear();
        self.configure(&mut cmd);
        let out = cmd.arg("is-enabled").arg("--").arg(name).output().expect("systemctl does not run");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stdout = stdout.trim();
        if !stdout.is_empty() {
            return stdout.to_owned();
        }
        let stderr = String::from_utf8_lossy(&out.stderr);
        let prefix = format!("Failed to get unit file state for {name}: ");
        match stderr.lines().find_map(|l| l.strip_prefix(prefix.as_str())) {
            Some(message) => format!("error: {message}"),
            None => format!("unexpected: {stderr:?}"),
        }
    }

    /// What we say of `name`.
    fn ours(&self, name: &str) -> String {
        let getenv = self.getenv();
        let input = LookupPaths::input_with(self.scope, self.root_arg(), &getenv).unwrap();
        let paths = InstallPaths::new(&input).unwrap();
        match unit_file_state(&paths, name.as_bytes(), &getenv) {
            Ok(state) => state.as_str().to_owned(),
            Err(2) => "not-found".to_owned(),
            Err(e) => {
                let text = std::io::Error::from_raw_os_error(e).to_string();
                format!("error: {}", text.split(" (os error").next().unwrap_or_default())
            }
        }
    }
}

fn named_after_a_unit(path: &Path) -> bool {
    sd_unit_file::name::classify(path.file_name().unwrap().as_encoded_bytes()).is_some()
}

/// The names asked about. Files, symlinks and `[Install]` sections are
/// made from the same pool, so that they meet.
const NAMES: &[&str] = &[
    "a.service",
    "b.service",
    "c.socket",
    "d.target",
    "e.timer",
    "f.path",
    "g.mount",
    "h.slice",
    "t@.service",
    "t@i.service",
    "t@j.service",
    "u@.target",
    "u@i.target",
    "w@.mount",
    "al.service",
    "a-al.service",
    "t@def.service",
    "default.target",
];

const TARGETS: &[&str] =
    &["d.target", "multi-user.target", "%p.target", "u@%i.target", "b.service", "d.target d.target", "u@.target", "%j.target", "%z.target", ""];

const ALIASES: &[&str] = &[
    "al.service",
    "%p-al.service",
    "b.service",
    "a.service",
    "c.socket",
    "t@.service",
    "t@def.service",
    "d.target.wants/%n",
    "d.target.requires/a.service",
    "d.target.upholds/%n",
    "d.target.requires/%n",
    "u@.target.wants/%n",
    "multi-user.target.wants/%n",
    "u@.target.wants/t@.service",
    "al.socket",
    "tt@.service",
    "/d.target.wants/%n",
    "/etc/systemd/system/d.target.wants/%n",
    "not a name",
    "%q.service",
    "",
];

const ALSO: &[&str] = &["b.service", "c.socket", "%p.socket", "t@%i.service", "bad name", "", "%q.service", "b.service c.socket"];

const INSTANCES: &[&str] = &["def", "i", "%p", "a/b", "", "%q", "j"];

const DEP_SUFFIXES: &[&str] = &[".wants", ".wants", ".requires", ".upholds"];

const DEP_DIRS: &[&str] = &["d.target", "multi-user.target", "a.target", "t.target", "u@i.target", "u@.target", "b.service", "target", "u@def.target"];

fn gen_install(rng: &mut Rng, out: &mut String) {
    for _ in 0..rng.below(4) {
        match rng.below(12) {
            0..=3 => {
                let key = rng.pick(&["WantedBy", "WantedBy", "RequiredBy", "UpheldBy"]);
                let _ = writeln!(out, "{key}={}", rng.pick(TARGETS));
            }
            4..=6 => {
                let _ = writeln!(out, "Alias={}", rng.pick(ALIASES));
            }
            7..=8 => {
                let _ = writeln!(out, "Also={}", rng.pick(ALSO));
            }
            9 => {
                let _ = writeln!(out, "DefaultInstance={}", rng.pick(INSTANCES));
            }
            10 => {
                let _ = writeln!(out, "{}", rng.pick(&["Bogus=1", "no assignment", "# comment", "WantedBy=d.target \\", "Alias=\"al.service\" 'b.service'"]));
            }
            _ => {
                let _ = writeln!(out, "WantedBy=d.target\nAlias=al.service");
            }
        }
    }
}

fn gen_file(rng: &mut Rng) -> String {
    let mut out = String::new();
    if rng.below(4) != 0 {
        out.push_str("[Unit]\nDescription=x\n");
    }
    if rng.below(3) != 0 {
        out.push_str("[Service]\nExecStart=/bin/true\nAlias=in-the-wrong-section.service\n");
    }
    match rng.below(10) {
        0 => {}
        1 => out.push_str("[Install]\n"),
        2 => {
            out.push_str("[Nonsense]\nWantedBy=d.target\n");
        }
        _ => {
            out.push_str("[Install]\n");
            gen_install(rng, &mut out);
        }
    }
    if rng.below(40) == 0 {
        out.push_str("[Install\nWantedBy=d.target\n");
    }
    out
}

/// A symlink outside of the search path, which a unit may be linked to.
fn gen_link_in_opt(rng: &mut Rng, world: &World, name: &str) {
    let other = rng.pick(NAMES);
    let dirs = world.dirs();
    let target = match rng.below(9) {
        0..=2 => format!("{}/{other}", dirs[3]),
        3 => format!("{}/{name}", dirs[3]),
        4 => format!("{}/{other}", dirs[0]),
        5 => format!("/opt/{other}"),
        6 => {
            world.write(&format!("/srv/{other}"), &gen_file(rng));
            format!("/srv/{other}")
        }
        7 => (*other).to_owned(),
        _ => rng.pick(&["/dev/null", "missing.service", name]).to_owned(),
    };
    world.symlink(&format!("/opt/{name}"), &target);
}

/// Fill a tree. `absolute`: symlinks to directories may be absolute, which
/// is only for trees that nothing is written to afterwards.
fn gen_world(rng: &mut Rng, world: &World, absolute: bool) {
    let dirs = world.dirs();
    let vendor = dirs[3];
    for _ in 0..4 + rng.below(36) {
        let dir = rng.pick(dirs);
        let name = rng.pick(NAMES);
        match rng.below(33) {
            // A unit file, most often where the vendor puts it.
            0..=6 => {
                let dir = if rng.below(2) == 0 { vendor } else { dir };
                world.write(&format!("{dir}/{name}"), &gen_file(rng));
            }
            // Masks.
            7 => world.write(&format!("{dir}/{name}"), ""),
            8 => world.symlink(&format!("{dir}/{name}"), rng.pick(&["/dev/null", "/dev/null", "../../../dev/null", "/dev//null"])),
            // Another name for a unit, or a unit file linked in.
            9..=11 => {
                let other = rng.pick(NAMES);
                let target = match rng.below(11) {
                    0..=2 => (*other).to_owned(),
                    3 => format!("{vendor}/{other}"),
                    4 => format!("../../../{}/{other}", vendor.trim_start_matches('/')),
                    5 => {
                        world.write(&format!("/opt/{other}"), &gen_file(rng));
                        format!("/opt/{other}")
                    }
                    6 => {
                        world.write(&format!("/opt/{name}"), &gen_file(rng));
                        format!("/opt/{name}")
                    }
                    // A symlink that leads to another one.
                    7..=9 => {
                        let there = if rng.below(2) == 0 { name } else { other };
                        gen_link_in_opt(rng, world, there);
                        if rng.below(2) == 0 {
                            world.write(&format!("{vendor}/{there}"), &gen_file(rng));
                        }
                        format!("/opt/{there}")
                    }
                    _ => rng.pick(&["/opt/missing.service", "missing.service", "sub/a.service", name, "/", "..", "../..", "."]).to_string(),
                };
                world.symlink(&format!("{dir}/{name}"), &target);
            }
            // What enabling makes, and what looks like it.
            12..=17 => {
                let holder = format!("{}{}", rng.pick(DEP_DIRS), rng.pick(DEP_SUFFIXES));
                let path = format!("{dir}/{holder}/{name}");
                match rng.below(10) {
                    0..=4 => world.symlink(&path, &format!("../{}", name)),
                    5 => world.symlink(&path, &format!("{vendor}/{}", rng.pick(NAMES))),
                    6 => world.symlink(&path, "/dev/null"),
                    7 => world.write(&path, if rng.below(2) == 0 { "" } else { "[Unit]\n" }),
                    8 => world.symlink(&path, "/opt/missing"),
                    _ => {
                        let absolute = absolute && rng.below(2) == 0;
                        world.symlink_to_dir(&format!("{dir}/{holder}"), &format!("{vendor}/{holder}"), absolute);
                    }
                }
            }
            // Drop-ins.
            18..=20 => {
                let mut text = String::from("[Install]\n");
                gen_install(rng, &mut text);
                let file = rng.pick(&["10-x.conf", "10-x.conf", "20-y.conf", "z.txt", "old.conf~", ".hidden.conf"]);
                match rng.below(11) {
                    // What reverting has to remove with the directory, or
                    // must not follow.
                    8 => world.write(&format!("{dir}/{name}.d/sub/deeper/{file}"), &text),
                    9 => {
                        world.write(&format!("{dir}/{name}.d/sub/{file}"), &text);
                        world.symlink(&format!("{dir}/{name}.d/sub/up"), "../..");
                    }
                    10 => {
                        world.write("/opt/kept/file", "x");
                        world.symlink_to_dir(&format!("{dir}/{name}.d/link"), "/opt/kept", false);
                    }
                    0 => world.symlink(&format!("{dir}/{name}.d/{file}"), "/dev/null"),
                    1 => world.write(&format!("{dir}/{name}.d/{file}"), ""),
                    2 => world.symlink(&format!("{dir}/{name}.d/{file}"), "missing.conf"),
                    _ => world.write(&format!("{dir}/{name}.d/{file}"), &text),
                }
            }
            // An alias in a dependency directory, and the symlink it asks
            // for, where the vendor puts it or elsewhere.
            21..=23 => {
                let holder = format!("{}{}", rng.pick(DEP_DIRS), rng.pick(DEP_SUFFIXES));
                let alias = if rng.below(4) == 0 { format!("{holder}/{}", rng.pick(NAMES)) } else { format!("{holder}/%n") };
                world.write(&format!("{vendor}/{name}"), &format!("[Install]\nAlias={alias}\n"));
                let place = if rng.below(4) == 0 { dir } else { vendor };
                let entry = if rng.below(4) == 0 { rng.pick(NAMES) } else { name };
                world.symlink(&format!("{place}/{holder}/{entry}"), &format!("../{name}"));
            }
            // A unit the vendor enabled, and what may stand above the
            // vendor's symlink: in the directory that comes first below
            // /usr, or where the administrator's mask of it would go.
            26..=28 => {
                let suffix = rng.pick(DEP_SUFFIXES);
                let target = rng.pick(&["d.target", "multi-user.target"]);
                let key = match suffix {
                    ".wants" => "WantedBy",
                    ".requires" => "RequiredBy",
                    _ => "UpheldBy",
                };
                let (local, etc) = (dirs[5], dirs[0]);
                world.write(&format!("{vendor}/{name}"), &format!("[Install]\n{key}={target}\n"));
                world.symlink(&format!("{vendor}/{target}{suffix}/{name}"), &format!("../{name}"));
                match rng.below(8) {
                    0 => world.symlink(&format!("{local}/{target}{suffix}/{name}"), "/dev/null"),
                    1 => world.write(&format!("{local}/{target}{suffix}/{name}"), ""),
                    2 => world.write(&format!("{local}/{target}{suffix}/{name}"), "x"),
                    3 => world.write(&format!("{etc}/{target}{suffix}/{name}"), "x"),
                    4 => world.write(&format!("{etc}/{target}{suffix}/{name}/file"), "x"),
                    5 => world.symlink(&format!("{etc}/{target}{suffix}/{name}"), "/dev/null"),
                    _ => {}
                }
            }
            // A template the vendor enabled as an instance, and what
            // disabling leaves: a mask of that instance, here or behind a
            // symlink to a directory. Or a mask of its default instance.
            29..=31 => {
                let (template, instance) = [("t@.service", "t@i.service"), ("t@.service", "t@def.service"), ("u@.target", "u@i.target")][rng.below(3)];
                let (suffix, key) = [(".wants", "WantedBy"), (".requires", "RequiredBy"), (".upholds", "UpheldBy")][rng.below(3)];
                let target = rng.pick(&["d.target", "multi-user.target"]);
                let default = if rng.below(2) == 0 { "DefaultInstance=def\n" } else { "" };
                let alias = if rng.below(3) == 0 { "Alias=tt@.service\n" } else { "" };
                world.write(&format!("{vendor}/{template}"), &format!("[Install]\n{key}={target}\n{default}{alias}"));
                world.symlink(&format!("{vendor}/{target}{suffix}/{instance}"), &format!("../{template}"));
                let etc = dirs[0];
                match rng.below(6) {
                    0 | 1 => world.symlink(&format!("{etc}/{target}{suffix}/{instance}"), "/dev/null"),
                    2 => {
                        world.symlink(&format!("/opt/deps/{instance}"), "/dev/null");
                        let absolute = absolute && rng.below(2) == 0;
                        world.symlink_to_dir(&format!("{etc}/{target}{suffix}"), "/opt/deps", absolute);
                    }
                    3 => world.symlink(&format!("{dir}/t@def.service"), "/dev/null"),
                    4 => world.symlink(&format!("{etc}/other.target{suffix}/{instance}"), "/dev/null"),
                    _ => {}
                }
            }
            // Things in the way.
            24 => world.write(&format!("{dir}/{name}/file"), "x"),
            25 => world.symlink(&format!("{dir}/{name}"), name),
            _ => world.write(&format!("{dir}/{}{}", rng.pick(DEP_DIRS), rng.pick(DEP_SUFFIXES)), "not a directory"),
        }
    }
}

const MUTATIONS: &[&str] = &["runtime", "masked", "alias", "indirect", "linked", "generated", "static", "not-found"];

/// A bug of ours: the answer with one distinction lost.
fn mutate(answer: String, what: &str) -> String {
    let to = |from: &[&str], to: &str| if from.contains(&answer.as_str()) { to.to_owned() } else { answer.clone() };
    match what {
        "runtime" => to(&["enabled-runtime"], "enabled"),
        "masked" => to(&["masked-runtime"], "masked"),
        "alias" => to(&["alias"], "static"),
        "indirect" => to(&["indirect"], "disabled"),
        "linked" => to(&["linked", "linked-runtime"], "enabled"),
        "generated" => to(&["generated", "transient"], "static"),
        "static" => to(&["static"], "disabled"),
        "not-found" => {
            if answer.starts_with("error: ") {
                "not-found".to_owned()
            } else {
                answer
            }
        }
        _ => panic!("unknown mutation {what}"),
    }
}

#[derive(Default)]
struct Tally {
    names: usize,
    answers: BTreeMap<String, usize>,
    failures: Vec<String>,
}

impl Tally {
    fn add(&mut self, other: Tally) {
        self.names += other.names;
        for (k, v) in other.answers {
            *self.answers.entry(k).or_default() += v;
        }
        self.failures.extend(other.failures);
    }
}

fn compare(systemctl: &OsString, world: &World, mutation: Option<&str>) -> Tally {
    let mut tally = Tally::default();
    for name in NAMES {
        let theirs = world.upstream(systemctl, name);
        let mut ours = world.ours(name);
        if let Some(m) = mutation {
            ours = mutate(ours, m);
        }
        tally.names += 1;
        *tally.answers.entry(theirs.clone()).or_default() += 1;
        if theirs != ours {
            tally.failures.push(format!(
                "{} {}{name}: upstream {theirs:?}, ours {ours:?}",
                world.given.display(),
                match world.scope {
                    Scope::Global => "--global ",
                    Scope::User => "--user ",
                    Scope::System => "",
                }
            ));
        }
    }
    tally
}

/// The scope of world `w`: with `user`, every world is a user manager;
/// otherwise the worlds alternate between the system and `--global` scopes.
fn scope_of(w: usize, user: bool) -> Scope {
    if user {
        Scope::User
    } else if w % 2 == 0 {
        Scope::System
    } else {
        Scope::Global
    }
}

fn run(systemctl: &OsString, dir: &Path, seed: u64, worlds: usize, mutation: Option<&str>, user: bool) -> Tally {
    let work: Vec<usize> = (0..worlds).collect();
    let total = std::sync::Mutex::new(Tally::default());
    common::parallel(&work, |&w| {
        let mut rng = Rng(seed ^ (w as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        let world = World::new(dir.join(format!("w{w}")), scope_of(w, user));
        // A user manager has no root directory to name otherwise.
        let world = if user { world } else { world.named_otherwise(w) };
        gen_world(&mut rng, &world, true);
        let tally = compare(systemctl, &world, mutation);
        if tally.failures.is_empty() && std::env::var_os("SD_INSTALL_KEEP").is_none() {
            let _ = std::fs::remove_dir_all(&world.root);
        }
        total.lock().unwrap().add(tally);
        None
    });
    total.into_inner().unwrap()
}

#[test]
fn matches_upstream_on_generated_trees() {
    let Some(systemctl) = systemctl() else {
        return;
    };
    let cases: usize = std::env::var("SD_ORACLE_CASES").ok().and_then(|s| s.parse().ok()).unwrap_or(12000);
    let seed: u64 = std::env::var("SD_ORACLE_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(0x1257_a11e);
    let scratch = Scratch::new("gen");
    let total = run(&systemctl, &scratch.dir, seed, cases.div_ceil(NAMES.len()).max(1), None, false);
    eprintln!("unit file states: {:?}", total.answers);
    if std::env::var_os("SD_ORACLE_CASES").is_none() {
        for state in [
            "enabled",
            "enabled-runtime",
            "linked",
            "linked-runtime",
            "alias",
            "masked",
            "masked-runtime",
            "static",
            "disabled",
            "indirect",
            "generated",
            "transient",
            "not-found",
        ] {
            assert!(total.answers.get(state).copied().unwrap_or(0) > 0, "no name that upstream calls {state}");
        }
        assert!(total.answers.keys().any(|k| k.starts_with("error: ")), "no name that upstream fails on");
    }
    assert!(!total.answers.keys().any(|k| k.starts_with("unexpected: ")), "systemctl said something else: {:?}", total.answers);
    report("cases", total.names, &total.failures, "systemd 263");
}

/// The same generated trees for one user's manager (`--user`), issue #423.
/// `$HOME` and `$XDG_RUNTIME_DIR` are placed in the sandbox so the whole
/// user search path lies below it, and the state of each name is compared
/// against v263's `systemctl --user is-enabled`. The system-wide user
/// directories (`/etc/systemd/user`, `/usr/lib/systemd/user`, …) are not
/// sandboxable; `systemctl` and our port read them identically, so they
/// cannot make the two disagree.
#[test]
fn matches_upstream_on_user_scope_states() {
    let Some(systemctl) = systemctl() else {
        return;
    };
    let cases: usize = std::env::var("SD_ORACLE_CASES").ok().and_then(|s| s.parse().ok()).unwrap_or(6000);
    let seed: u64 = std::env::var("SD_ORACLE_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(0x05e5_a11e);
    let scratch = Scratch::new("user-gen");
    let total = run(&systemctl, &scratch.dir, seed, cases.div_ceil(NAMES.len()).max(1), None, true);
    eprintln!("user-scope unit file states: {:?}", total.answers);
    if std::env::var_os("SD_ORACLE_CASES").is_none() {
        // The states the sandboxed user directories can produce. Vendor
        // states need /usr, which cannot be sandboxed for a user manager.
        for state in ["enabled", "enabled-runtime", "alias", "masked", "masked-runtime", "static", "disabled", "indirect", "not-found"] {
            assert!(total.answers.get(state).copied().unwrap_or(0) > 0, "no user-scope name that upstream calls {state}");
        }
    }
    assert!(!total.answers.keys().any(|k| k.starts_with("unexpected: ")), "systemctl said something else: {:?}", total.answers);
    report("cases", total.names, &total.failures, "systemd 263");
}

/// A unit file linked in from `/opt` that is a symlink to a unit of another
/// name: neither that unit nor the one the link in `/opt` is named after.
#[test]
fn a_link_to_a_link_is_not_another_unit() {
    let Some(systemctl) = systemctl() else {
        return;
    };
    let scratch = Scratch::new("opt");
    let world = World::new(scratch.dir.join("w"), Scope::System);
    world.symlink("/etc/systemd/system/l.service", "/opt/x.service");
    world.symlink("/opt/x.service", "/usr/lib/systemd/system/c.socket");
    world.write("/usr/lib/systemd/system/x.service", "[Install]\nWantedBy=d.target\n");
    world.write("/usr/lib/systemd/system/c.socket", "[Install]\nWantedBy=d.target\n");
    let expected = "error: Invalid cross-device link";
    assert_eq!((world.upstream(&systemctl, "l.service"), world.ours("l.service")), (expected.to_owned(), expected.to_owned()));
}

/// The path of a drop-in is resolved with the root directory's in it. Where
/// `--root=` is a symlink or has ".." in it, a unit with a drop-in has
/// therefore no state, only an error, and one without has one.
#[test]
fn dropins_below_a_root_that_is_named_otherwise() {
    let Some(systemctl) = systemctl() else {
        return;
    };
    let scratch = Scratch::new("named");
    let expected = "error: Channel number out of range";
    for (n, state) in [(0, "disabled"), (2, expected), (6, expected)] {
        let world = World::new(scratch.dir.join(format!("w{n}")), Scope::System).named_otherwise(n);
        for name in ["a.service", "b.service"] {
            world.write(&format!("/usr/lib/systemd/system/{name}"), "[Install]\nWantedBy=d.target\n");
        }
        world.write("/etc/systemd/system/a.service.d/10-x.conf", "[Unit]\n");
        for (name, state) in [("a.service", state), ("b.service", "disabled")] {
            let answers = (world.upstream(&systemctl, name), world.ours(name));
            assert_eq!(answers, (state.to_owned(), state.to_owned()), "{name} below {}", world.given.display());
        }
    }
}

/// Directories that the user may not read or search. Root may do both, so
/// this needs another user.
#[test]
fn states_without_permission() {
    let Some(systemctl) = systemctl() else {
        return;
    };
    let scratch = Scratch::new("state");
    if std::fs::metadata(&scratch.dir).unwrap().uid() == 0 {
        eprintln!("root may read every directory, not comparing states without permission");
        return;
    }
    let (etc, vendor) = ("/etc/systemd/system", "/usr/lib/systemd/system");
    let mut total = Tally::default();
    for dir in ["etc/systemd/system", "etc/systemd/system/a.service.d", "etc/systemd/system/d.target.wants", "usr/lib/systemd/system", "usr/lib/systemd/system/d.target.wants"] {
        for mode in [0o000, 0o100, 0o200, 0o300, 0o400, 0o500, 0o600] {
            let world = World::new(scratch.dir.join("w"), Scope::System);
            for name in ["a.service", "b.service", "t@.service"] {
                world.write(&format!("{vendor}/{name}"), "[Install]\nWantedBy=d.target\n");
            }
            world.write(&format!("{etc}/a.service.d/10-x.conf"), "[Install]\nAlias=al.service\n");
            world.symlink(&format!("{etc}/d.target.wants/a.service"), &format!("{vendor}/a.service"));
            world.symlink(&format!("{etc}/al.service"), &format!("{vendor}/b.service"));
            world.symlink(&format!("{etc}/c.socket"), "/dev/null");
            world.symlink(&format!("{vendor}/d.target.wants/t@i.service"), "../t@.service");
            std::fs::set_permissions(world.root.join(dir), std::fs::Permissions::from_mode(mode)).unwrap();
            let mut tally = compare(&systemctl, &world, None);
            std::fs::set_permissions(world.root.join(dir), std::fs::Permissions::from_mode(0o755)).unwrap();
            std::fs::remove_dir_all(&world.root).unwrap();
            tally.failures.iter_mut().for_each(|f| f.push_str(&format!(" with {dir} at mode {mode:03o}")));
            total.add(tally);
        }
    }
    eprintln!("states without permission: {:?}", total.answers);
    report("cases", total.names, &total.failures, "systemd 263");
}

/// The names of this machine's own unit files, for both scopes.
fn host_names(dirs: &[&str]) -> Vec<String> {
    let mut names = std::collections::BTreeSet::new();
    for dir in dirs {
        let Ok(entries) = std::fs::read_dir(dir) else {
            continue;
        };
        for entry in entries.filter_map(Result::ok) {
            let Ok(name) = entry.file_name().into_string() else {
                continue;
            };
            if sd_unit_file::name::classify(name.as_bytes()).is_none() {
                continue;
            }
            // An instance of each template too.
            if let Some((prefix, suffix)) = name.split_once("@.") {
                names.insert(format!("{prefix}@tty1.{suffix}"));
            }
            names.insert(name);
        }
    }
    names.into_iter().collect()
}

/// Without a root directory: the unit files this machine has, as they
/// are. Only where no systemd runs, since `systemctl` asks the manager
/// otherwise.
#[test]
fn matches_upstream_on_this_machine() {
    let Some(systemctl) = systemctl() else {
        return;
    };
    if Path::new("/run/systemd/system").exists() {
        eprintln!("systemd runs here, not comparing this machine's unit files");
        return;
    }
    let mut total = Tally::default();
    for scope in [Scope::System, Scope::Global] {
        let world = World::host(scope);
        for name in host_names(world.dirs()) {
            let theirs = world.upstream(&systemctl, &name);
            let ours = world.ours(&name);
            total.names += 1;
            *total.answers.entry(theirs.clone()).or_default() += 1;
            if theirs != ours {
                total.failures.push(format!("{scope:?} {name}: upstream {theirs:?}, ours {ours:?}"));
            }
        }
    }
    eprintln!("this machine's unit file states: {:?}", total.answers);
    report("cases", total.names, &total.failures, "systemd 263");
}

#[test]
fn planted_bugs_are_noticed() {
    let Some(systemctl) = systemctl() else {
        return;
    };
    let scratch = Scratch::new("mut");
    let mut noticed = BTreeMap::new();
    for m in MUTATIONS {
        let tally = run(&systemctl, &scratch.dir.join(m), 0x00C0_FFEE, 120, Some(m), false);
        noticed.insert(*m, tally.failures.len());
    }
    eprintln!("planted bugs: differences per mutation: {noticed:?}");
    for m in MUTATIONS {
        assert!(noticed.get(m).copied().unwrap_or(0) > 0, "the comparison does not notice the planted bug {m:?}");
    }
}

// ---------------------------------------------------------------------------
// What changes the file system.
// ---------------------------------------------------------------------------

/// Every file below `dir`, with what it is.
fn snapshot(dir: &Path, rel: &str, out: &mut Vec<String>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for entry in entries.filter_map(Result::ok) {
        let name = entry.file_name().to_string_lossy().into_owned();
        let rel = format!("{rel}/{name}");
        let path = entry.path();
        let Ok(meta) = path.symlink_metadata() else {
            continue;
        };
        if meta.file_type().is_symlink() {
            out.push(format!("{rel} -> {}", std::fs::read_link(&path).unwrap().display()));
            continue;
        }
        let mode = meta.permissions().mode() & 0o7777;
        if meta.is_dir() {
            out.push(format!("{rel}/ (mode {mode:04o})"));
            snapshot(&path, &rel, out);
        } else {
            out.push(format!("{rel} ({} bytes, mode {mode:04o})", meta.len()));
        }
    }
    out.sort();
}

/// What `systemctl` says when nothing was done for units without an
/// `[Install]` section, and the word the comparison puts in its place.
const NOTICE_TEXT: &str = "The unit files have no installation config (WantedBy=, RequiredBy=, UpheldBy=,\n\
Also=, or Alias= settings in the [Install] section, and DefaultInstance= for\n\
template units). This means they are not meant to be enabled or disabled using systemctl.\n \n\
Possible reasons for having these kinds of units are:\n\
\u{2022} A unit may be statically enabled by being symlinked from another unit's\n  .wants/, .requires/, or .upholds/ directory.\n\
\u{2022} A unit's purpose may be to act as a helper for some other unit which has\n  a requirement dependency on it.\n\
\u{2022} A unit may be started when needed via activation (socket, path, timer,\n  D-Bus, udev, scripted systemctl call, ...).\n\
\u{2022} In case of template units, the unit is meant to be enabled with some\n  instance name specified.\n";
const NOTICE: &str = "(the notice about units without installation config)";

#[derive(Clone, Debug)]
struct Operation {
    verb: &'static str,
    runtime: bool,
    force: bool,
    names: Vec<String>,
}

const LINKABLE: &[&str] = &[
    "/opt/l.service",
    "/opt/l.service",
    "/opt/a.service",
    "/opt/t@.service",
    "/opt/missing.service",
    "/opt/dir.service",
    "/opt/link.service",
    "/opt/not-a-unit",
    "/opt/sub/../l.service",
    "/srv/a.service",
];

/// A unit name of 255 bytes, the longest there is. There is no room in a
/// file name to add anything to it.
fn long_name() -> String {
    format!("{}.service", "n".repeat(247))
}

fn gen_operation(rng: &mut Rng, world: &World) -> Operation {
    let verb = rng.pick(&[
        "mask", "unmask", "unmask", "link", "disable", "disable", "disable", "enable", "enable", "enable", "enable", "enable",
        "reenable", "reenable", "add-wants", "add-wants", "add-requires", "set-default", "set-default", "get-default",
        "revert", "revert", "revert",
    ]);
    if verb == "get-default" {
        return Operation { verb, runtime: false, force: false, names: Vec::new() };
    }
    if verb == "set-default" {
        let name = rng.pick(&["d.target", "multi-user.target", "multi-user.target", "multi-user.target", "u@.target", "u@i.target", "default.target", "a.service", "missing.target"]);
        return Operation { verb, runtime: rng.below(4) == 0, force: false, names: vec![name.to_string()] };
    }
    let mut names = Vec::new();
    let adding = verb == "add-wants" || verb == "add-requires";
    let enabling = verb == "enable" || verb == "reenable" || adding;
    if adding {
        // The unit that gets the dependency comes first.
        // Sometimes one that is there under whatever name, an alias too.
        let present = world.present();
        names.push(if rng.below(3) == 0 && !present.is_empty() {
            present[rng.below(present.len())].clone()
        } else {
            rng.pick(&["d.target", "multi-user.target", "multi-user.target", "multi-user.target", "multi-user.target", "u@.target", "u@i.target", "b.service", "al.service", "missing.target", "t@.service"]).to_string()
        });
    }
    for _ in 0..1 + rng.below(3) {
        names.push(if verb == "link" {
            match rng.below(8) {
                0 => format!("{}/{}", world.dirs()[3], rng.pick(NAMES)),
                1 => format!("{}/sub/x.service", world.dirs()[0]),
                // With a root directory the search path starts with it, so
                // only a path that names the root twice is in or under it.
                2 => format!("{}{}/sub/x.service", world.root.display(), world.dirs()[0]),
                3 => format!("{}{}/y.service", world.root.display(), world.dirs()[0]),
                _ => rng.pick(LINKABLE).to_string(),
            }
        } else if enabling && rng.below(8) == 0 {
            // A unit file by its path below the root directory, outside
            // of the search path or in it.
            match rng.below(4) {
                0 => format!("{}/{}", world.dirs()[rng.below(world.dirs().len())], rng.pick(NAMES)),
                _ => rng.pick(LINKABLE).to_string(),
            }
        } else if (verb == "disable" || verb == "revert" || enabling) && rng.below(4) != 0 {
            // Mostly units that are there.
            let present = world.present();
            if present.is_empty() {
                rng.pick(NAMES).to_string()
            } else {
                present[rng.below(present.len())].clone()
            }
        } else if rng.below(24) == 0 {
            long_name()
        } else {
            rng.pick(NAMES).to_string()
        });
    }
    Operation { verb, runtime: rng.below(4) == 0, force: rng.below(3) == 0, names }
}

/// What both copies of a tree get besides the random part.
fn gen_fixtures(world: &World) {
    // A target that is there, unless the random part put something in
    // its place.
    let target = format!("{}/multi-user.target", world.dirs()[3]);
    if world.at(&target).symlink_metadata().is_err() {
        world.write(&target, "[Unit]\n");
    }
    world.write("/opt/l.service", "[Service]\nExecStart=/bin/true\n");
    world.write("/opt/a.service", "[Install]\nWantedBy=d.target\nAlias=l2.service\nAlso=b.service\n");
    world.write("/opt/t@.service", "[Unit]\n");
    world.write("/srv/a.service", "[Unit]\n");
    world.write("/opt/dir.service/file", "x");
    world.write("/opt/not-a-unit", "x");
    world.symlink(&format!("{}/{}", world.dirs()[0], long_name()), "missing.service");
    world.write("/opt/sub/file", "x");
    world.symlink("/opt/link.service", "l.service");
    world.write(&format!("{}/sub/x.service", world.dirs()[0]), "[Unit]\n");
    world.write(&format!("{}{}/sub/x.service", world.root.display(), world.dirs()[0]), "[Unit]\n");
    world.write(&format!("{}{}/y.service", world.root.display(), world.dirs()[0]), "[Unit]\n");
}

impl World {
    /// The root directory in a line, replaced by a word.
    fn neutral(&self, line: &str) -> String {
        // What it is given as starts with its own path, or is the same.
        line.replace(self.given.to_str().unwrap(), "ROOT").replace(self.root.to_str().unwrap(), "ROOT")
    }

    fn upstream_change(&self, systemctl: &OsString, op: &Operation) -> (Vec<String>, bool) {
        let mut cmd = Command::new(systemctl);
        cmd.env_clear();
        self.configure(&mut cmd);
        if op.runtime {
            cmd.arg("--runtime");
        }
        if op.force {
            cmd.arg("--force");
        }
        let out = cmd.arg(op.verb).arg("--").args(&op.names).output().expect("systemctl does not run");
        let stderr = String::from_utf8_lossy(&out.stderr).replace(NOTICE_TEXT, &format!("{NOTICE}\n"));
        // What `install_changes_dump()` and the notice say is compared, and
        // so are the config-parse / `unit_file_load` diagnostics (U6.12a),
        // the symlink-resolution warnings (U6.12b, #421) and the chase/
        // `rm_rf` warnings (U6.12c, #422). The lines left, such as the
        // world-writability notices under a permissive umask, are counted.
        let failed = format!("Failed to {} unit", dump_verb(op.verb));
        let ours = |l: &str| {
            [
                "Created symlink '",
                "Removed '",
                "Masked dependency '",
                "Unmasked dependency '",
                "Unit ",
                "Failed to enable auxiliary unit ",
                "Failed to get default target",
                "Note: \"",
                failed.as_str(),
                NOTICE,
            ]
                .iter()
                .any(|p| l.starts_with(p))
        };
        let mut lines: Vec<String> = Vec::new();
        let mut other = 0usize;
        for raw in stderr.lines() {
            let line = self.neutral(raw);
            if ours(raw) || is_parse_warning(&line) || is_symlink_warning(&line) || is_chase_warning(&line) {
                lines.push(line);
            } else {
                other += 1;
            }
        }
        lines.extend(String::from_utf8_lossy(&out.stdout).lines().map(|l| format!("stdout: {l}")));
        self.other_lines.fetch_add(other, std::sync::atomic::Ordering::Relaxed);
        lines.sort();
        (lines, out.status.success())
    }

    fn our_change(&self, op: &Operation, mutation: Option<&str>) -> (Vec<String>, bool) {
        let getenv = self.getenv();
        let input = LookupPaths::input_with(self.scope, self.root_arg(), &getenv).unwrap();
        let paths = InstallPaths::new(&input).unwrap();
        let flags = Flags {
            runtime: op.runtime && mutation != Some("flag-runtime"),
            force: op.force && mutation != Some("flag-force"),
            dry_run: mutation == Some("dry-run"),
        };
        let names: Vec<Vec<u8>> = op.names.iter().map(|n| n.clone().into_bytes()).collect();
        let mut changes: Vec<Change> = Vec::new();
        // The diagnostics the install path logs while reading unit files,
        // the counterpart of the warning lines `systemctl` logs to stderr.
        let mut warnings: install::Warnings = Vec::new();
        let mut notice = false;
        let result = match op.verb {
            "mask" => install::mask(&paths, flags, &names, &mut changes),
            "unmask" => install::unmask(&paths, flags, &names, &mut changes, &mut warnings),
            "link" => install::link(&paths, flags, &names, &mut changes),
            "disable" => install::disable(&paths, flags, &names, &getenv, &mut changes, &mut warnings).map(|info| notice = !info),
            "enable" => install::enable(&paths, flags, &names, &getenv, &mut changes, &mut warnings).map(|info| notice = !info),
            "reenable" => install::reenable(&paths, flags, &names, &getenv, &mut changes, &mut warnings).map(|info| notice = !info),
            "add-wants" | "add-requires" => {
                let dependency = if op.verb == "add-wants" { Dependency::Wants } else { Dependency::Requires };
                install::add_dependency(&paths, flags, &names[1..], &names[0], dependency, &getenv, &mut changes, &mut warnings)
            }
            // `systemctl set-default` always forces, and has no --runtime.
            "set-default" => {
                let flags = Flags { runtime: false, force: mutation != Some("flag-force"), dry_run: false };
                install::set_default(&paths, flags, &names[0], &getenv, &mut changes, &mut warnings)
            }
            "get-default" => Ok(()),
            "revert" => install::revert(&paths, &names, &mut changes, &mut warnings),
            other => panic!("unknown verb {other}"),
        };
        if mutation == Some("silent") {
            changes.clear();
        }
        let (lines, mut result) = install::changes_dump(result, dump_verb(op.verb), &changes, false);
        let mut lines: Vec<String> = lines.iter().map(|l| self.neutral(l)).collect();
        // What `systemctl` does around the default target: it prints it,
        // or after setting it says so when another unit is the default.
        if result.is_ok() && (op.verb == "get-default" || op.verb == "set-default") {
            match install::get_default(&paths, &getenv, &mut warnings) {
                Ok(name) if op.verb == "get-default" => lines.push(format!("stdout: {}", String::from_utf8_lossy(&name))),
                Ok(name) if name != names[0] => {
                    lines.push(format!("Note: \"{}\" is the default unit (possibly a runtime override).", String::from_utf8_lossy(&name)));
                }
                Ok(_) => {}
                Err(e) => {
                    lines.push(format!("Failed to get default target: {}", install::strerror(e)));
                    result = Err(e);
                }
            }
        }
        if notice && result.is_ok() && mutation != Some("no-notice") {
            lines.push(NOTICE.to_owned());
        }
        // `systemctl` runs a post-check only after a `--user` `disable`
        // (`verb_enable()` in `src/systemctl/systemctl-enable.c`): for each
        // name it reads the unit's state again in the user scope, and, if it
        // is still enabled, in the global scope, to warn that disabling in
        // user scope leaves a globally enabled unit running. The install
        // library does not do this — it is `systemctl`'s own UI — so the
        // test models it here. The extra `unit_file_get_state` reads are why
        // `systemctl` logs a unit's config-parse warnings a second time.
        if self.scope == Scope::User && op.verb == "disable" && result.is_ok() {
            let global_input = LookupPaths::input_with(Scope::Global, None, &getenv).unwrap();
            let global_paths = InstallPaths::new(&global_input).unwrap();
            let enabled = |s: &str| s == "enabled" || s == "enabled-runtime";
            for name in &names {
                match install::unit_file_state_warn(&paths, name, &getenv, &mut warnings) {
                    // ENOENT: the unit is gone, nothing to warn about.
                    Err(2) => {}
                    Err(e) => {
                        result = Err(e);
                        break;
                    }
                    Ok(state) if enabled(state.as_str()) => {
                        // Still enabled in user scope: is it also enabled globally?
                        match install::unit_file_state_warn(&global_paths, name, &getenv, &mut warnings) {
                            Err(2) | Ok(_) => {}
                            Err(e) => {
                                result = Err(e);
                                break;
                            }
                        }
                    }
                    Ok(_) => {}
                }
            }
        }
        // The diagnostics the install path logged while reading unit files,
        // compared against the matching warning lines of `systemctl`.
        if mutation != Some("drop-warnings") {
            for w in &warnings {
                lines.push(self.neutral(&String::from_utf8_lossy(w)));
            }
        }
        lines.sort();
        (lines, result.is_ok())
    }
}

/// The word `systemctl` gives `install_changes_dump()` for a verb.
fn dump_verb(verb: &str) -> &str {
    match verb {
        "add-wants" | "add-requires" => "add dependency on",
        "set-default" => "set default",
        other => other,
    }
}

#[derive(Default)]
struct Changes {
    operations: usize,
    /// Per verb: how often upstream succeeded and failed.
    outcomes: BTreeMap<String, usize>,
    lines: usize,
    /// Lines `systemctl` logged that are not about changes.
    other_lines: usize,
    failures: Vec<String>,
}

fn compare_changes(systemctl: &OsString, dir: &Path, seed: u64, w: usize, mutation: Option<&str>, user: bool) -> Changes {
    let make = |which: &str| {
        let mut rng = Rng(seed ^ (w as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        let world = World::new(dir.join(format!("w{w}{which}")), scope_of(w, user));
        // A user manager has no root directory to name otherwise.
        let world = if user { world } else { world.named_otherwise(w) };
        gen_world(&mut rng, &world, false);
        gen_fixtures(&world);
        (world, rng)
    };
    let (theirs, mut rng) = make("u");
    let (ours, _) = make("o");
    let mut tally = Changes::default();
    for step in 0..5 {
        let op = gen_operation(&mut rng, &theirs);
        theirs.assert_contained();
        ours.assert_contained();
        let (their_lines, their_ok) = theirs.upstream_change(systemctl, &op);
        // A name that holds the root holds each copy's own.
        let our_op = Operation {
            names: op.names.iter().map(|n| n.replace(theirs.root.to_str().unwrap(), ours.root.to_str().unwrap())).collect(),
            ..op.clone()
        };
        let (our_lines, our_ok) = ours.our_change(&our_op, mutation);
        let (mut their_tree, mut our_tree) = (Vec::<String>::new(), Vec::<String>::new());
        snapshot(&theirs.root, "", &mut their_tree);
        snapshot(&ours.root, "", &mut our_tree);
        // The trees hold their own root's path once more, for `link`.
        let their_tree: Vec<String> = their_tree.iter().map(|l| theirs.neutral(l)).collect();
        let our_tree: Vec<String> = our_tree.iter().map(|l| ours.neutral(l)).collect();
        tally.operations += 1;
        tally.lines += their_lines.len();
        *tally.outcomes.entry(format!("{} {}", op.verb, if their_ok { "ok" } else { "failed" })).or_default() += 1;
        let what = if their_ok != our_ok {
            format!("upstream {}, ours {}", if their_ok { "succeeds" } else { "fails" }, if our_ok { "succeeds" } else { "fails" })
        } else if their_lines != our_lines {
            format!("upstream says {their_lines:?}, ours {our_lines:?}")
        } else if their_tree != our_tree {
            let only = |a: &[String], b: &[String]| a.iter().filter(|l| !b.contains(l)).cloned().collect::<Vec<_>>();
            format!("the trees differ: only upstream {:?}, only ours {:?}", only(&their_tree, &our_tree), only(&our_tree, &their_tree))
        } else {
            continue;
        };
        tally.failures.push(format!("{} step {step} {op:?}: {what}", theirs.root.display()));
        break;
    }
    tally.other_lines = theirs.other_lines.load(std::sync::atomic::Ordering::Relaxed);
    if !tally.failures.is_empty() {
        return tally;
    }
    if std::env::var_os("SD_INSTALL_KEEP").is_none() {
        let _ = std::fs::remove_dir_all(&theirs.root);
        let _ = std::fs::remove_dir_all(&ours.root);
    }
    tally
}

fn run_changes(systemctl: &OsString, dir: &Path, seed: u64, worlds: usize, mutation: Option<&str>, user: bool) -> Changes {
    let work: Vec<usize> = (0..worlds).collect();
    let total = std::sync::Mutex::new(Changes::default());
    common::parallel(&work, |&w| {
        let tally = compare_changes(systemctl, dir, seed, w, mutation, user);
        let mut total = total.lock().unwrap();
        total.operations += tally.operations;
        total.lines += tally.lines;
        total.other_lines += tally.other_lines;
        for (k, v) in tally.outcomes {
            *total.outcomes.entry(k).or_default() += v;
        }
        total.failures.extend(tally.failures);
        None
    });
    total.into_inner().unwrap()
}

#[test]
fn matches_upstream_on_changes() {
    let Some(systemctl) = systemctl() else {
        return;
    };
    let cases: usize = std::env::var("SD_ORACLE_CASES").ok().and_then(|s| s.parse().ok()).unwrap_or(4000);
    let seed: u64 = std::env::var("SD_ORACLE_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(0x1257_a11e);
    let scratch = Scratch::new("chg");
    let total = run_changes(&systemctl, &scratch.dir, seed, cases.div_ceil(5).max(1), None, false);
    eprintln!("changes: {:?}, {} lines compared, {} other lines of systemctl not compared", total.outcomes, total.lines, total.other_lines);
    if std::env::var_os("SD_ORACLE_CASES").is_none() {
        for outcome in ["mask ok", "mask failed", "unmask ok", "link ok", "link failed", "disable ok", "disable failed", "enable ok", "enable failed", "reenable ok", "reenable failed", "add-wants ok", "add-wants failed", "add-requires ok", "set-default ok", "set-default failed", "get-default ok", "get-default failed", "revert ok"] {
            assert!(total.outcomes.get(outcome).copied().unwrap_or(0) > 0, "no operation with the outcome {outcome:?}");
        }
    }
    report("cases", total.operations, &total.failures, "systemd 263");
}

/// The same change operations for one user's manager (`--user`), issue #423:
/// `enable`, `disable`, `reenable`, `mask`, `unmask`, `link`, `add-wants`,
/// `add-requires`, `set-default`, `get-default` and `revert`, run below a
/// sandboxed `$HOME`/`$XDG_RUNTIME_DIR` and compared with v263's
/// `systemctl --user`. The changes `systemctl` reports, whether it failed,
/// and the resulting trees must match.
#[test]
fn matches_upstream_on_user_scope_changes() {
    let Some(systemctl) = systemctl() else {
        return;
    };
    let cases: usize = std::env::var("SD_ORACLE_CASES").ok().and_then(|s| s.parse().ok()).unwrap_or(2000);
    let seed: u64 = std::env::var("SD_ORACLE_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(0x05e5_c4a6);
    let scratch = Scratch::new("user-chg");
    let total = run_changes(&systemctl, &scratch.dir, seed, cases.div_ceil(5).max(1), None, true);
    eprintln!("user-scope changes: {:?}, {} lines compared, {} other lines of systemctl not compared", total.outcomes, total.lines, total.other_lines);
    if std::env::var_os("SD_ORACLE_CASES").is_none() {
        for outcome in ["mask ok", "unmask ok", "disable ok", "enable ok", "enable failed", "reenable ok", "add-wants ok", "set-default ok", "set-default failed", "get-default ok", "revert ok"] {
            assert!(total.outcomes.get(outcome).copied().unwrap_or(0) > 0, "no user-scope operation with the outcome {outcome:?}");
        }
    }
    report("cases", total.operations, &total.failures, "systemd 263");
}

/// The verbs that go through all directories below the
/// administrator's.
const REMOVING_VERBS: &[&str] = &["unmask", "disable", "reenable", "enable", "revert"];

/// Directories that the user may not read, search or write to: what is said
/// and what is removed all the same. Root may do all of it, so this needs
/// another user.
#[test]
fn directories_without_permission() {
    let Some(systemctl) = systemctl() else {
        return;
    };
    let scratch = Scratch::new("perm");
    if std::fs::metadata(&scratch.dir).unwrap().uid() == 0 {
        eprintln!("root may read every directory, not comparing directories without permission");
        return;
    }
    let etc = "/etc/systemd/system";
    let (mut cases, mut failed, mut differences) = (0, 0, Vec::new());
    for (n, dir) in [etc.to_owned(), format!("{etc}/d.target.wants"), format!("{etc}/d.target.wants/sub"), format!("{etc}/a.service.d"), format!("{etc}/a.service.d/sub")].iter().enumerate() {
        for mode in [0o000, 0o100, 0o200, 0o300, 0o400, 0o500, 0o600] {
            for verb in REMOVING_VERBS {
                // Only reverting removes these.
                if dir.contains("a.service.d") && *verb != "revert" {
                    continue;
                }
                let mut said = Vec::new();
                for which in ["u", "o"] {
                    let world = World::new(scratch.dir.join(format!("{which}{n}-{mode:o}-{verb}")), Scope::System);
                    world.write("/usr/lib/systemd/system/a.service", "[Install]\nWantedBy=d.target\nAlias=al.service\n");
                    world.symlink(&format!("{etc}/m.service"), "/dev/null");
                    if *verb == "revert" {
                        for name in ["1.conf", "sub/2.conf", "zz/3.conf"] {
                            world.write(&format!("{etc}/a.service.d/{name}"), "[Unit]\n");
                        }
                    }
                    // Before, in and after the directory, whatever the order.
                    for holder in ["c.target.wants", "d.target.wants", "d.target.wants/sub", "e.target.requires", "z.target.wants"] {
                        for (name, target) in [("a.service", "/usr/lib/systemd/system/a.service"), ("m.service", "/etc/systemd/system/m.service"), ("m2.service", "/etc/systemd/system/m.service")] {
                            world.symlink(&format!("{etc}/{holder}/{name}"), target);
                        }
                    }
                    world.assert_contained();
                    let name = if *verb == "unmask" { "m.service" } else { "a.service" };
                    let op = Operation { verb, runtime: false, force: false, names: vec![name.to_owned()] };
                    let locked = world.root.join(dir.trim_start_matches('/'));
                    std::fs::set_permissions(&locked, std::fs::Permissions::from_mode(mode)).unwrap();
                    let state = if which == "u" { world.upstream(&systemctl, name) } else { world.ours(name) };
                    let result = if which == "u" { world.upstream_change(&systemctl, &op) } else { world.our_change(&op, None) };
                    if let Ok(meta) = locked.symlink_metadata() {
                        assert_eq!(meta.permissions().mode() & 0o777, mode, "{which} {op:?}");
                        std::fs::set_permissions(&locked, std::fs::Permissions::from_mode(0o755)).unwrap();
                    }
                    let mut tree = Vec::new();
                    snapshot(&world.root, "", &mut tree);
                    said.push((state, result, tree));
                }
                cases += 1;
                failed += usize::from(!said[0].1.1);
                if said[0] != said[1] {
                    differences.push(format!("{verb} with {dir} at mode {mode:03o}: upstream {:?}, ours {:?}", said[0], said[1]));
                }
            }
        }
    }
    eprintln!("directories without permission: {failed} of {cases} operations fail");
    assert!(failed > 0 && failed < cases);
    report("cases", cases, &differences, "systemd 263");
}

/// Removing the last symlink in a directory below a root directory that
/// `--root=` names by a symlink or with "..": with the latter the empty
/// directory stays.
#[test]
fn empty_directories_below_a_root_that_is_named_otherwise() {
    let Some(systemctl) = systemctl() else {
        return;
    };
    let scratch = Scratch::new("empty");
    for (n, stays) in [(0, false), (2, false), (6, true)] {
        let mut said = Vec::new();
        for which in ["u", "o"] {
            let world = World::new(scratch.dir.join(format!("{which}{n}")), Scope::System).named_otherwise(n);
            world.write("/usr/lib/systemd/system/a.service", "[Install]\nWantedBy=d.target\n");
            world.symlink("/etc/systemd/system/d.target.wants/a.service", "/usr/lib/systemd/system/a.service");
            world.assert_contained();
            let op = Operation { verb: "disable", runtime: false, force: false, names: vec!["a.service".to_owned()] };
            let result = if which == "u" { world.upstream_change(&systemctl, &op) } else { world.our_change(&op, None) };
            assert!(result.1 && result.0.len() == 1, "{which} {result:?}");
            let mut tree = Vec::new();
            snapshot(&world.root, "", &mut tree);
            assert_eq!(tree.iter().any(|l| l.contains("d.target.wants")), stays, "{which} below {}", world.given.display());
            said.push((result, tree));
        }
        assert_eq!(said[0], said[1]);
    }
}

/// `foo.service -> ..`: masking it does nothing and says nothing, and
/// succeeds, since upstream takes the failure to find the target's file
/// name for "it is a mask already" (entry 44 of `docs/upstream-issues.md`).
#[test]
fn masking_a_symlink_to_the_directory_above() {
    let Some(systemctl) = systemctl() else {
        return;
    };
    let scratch = Scratch::new("dots");
    for (target, silent) in [("..", true), ("../..", true), ("missing/..", true), ("../x", false)] {
        for force in [false, true] {
            let mut said = Vec::new();
            for which in ["u", "o"] {
                let world = World::new(scratch.dir.join(format!("{which}{}{force}", target.replace('/', "-"))), Scope::System);
                world.symlink("/etc/systemd/system/foo.service", target);
                world.assert_contained();
                let op = Operation { verb: "mask", runtime: false, force, names: vec!["foo.service".to_owned()] };
                let result = if which == "u" { world.upstream_change(&systemctl, &op) } else { world.our_change(&op, None) };
                let mut tree = Vec::new();
                snapshot(&world.root, "", &mut tree);
                if silent {
                    assert_eq!(result, (Vec::new(), true), "{which} {target}");
                    assert!(tree.contains(&format!("/etc/systemd/system/foo.service -> {target}")), "{which} {tree:?}");
                }
                said.push((result, tree));
            }
            assert_eq!(said[0], said[1], "foo.service -> {target}, force {force}");
        }
    }
}

/// The tree of `a_link_to_a_link_is_not_another_unit`, with the unit that
/// is not meant enabled: disabling the link fails and leaves that alone.
#[test]
fn disabling_a_link_to_a_link_changes_nothing() {
    let Some(systemctl) = systemctl() else {
        return;
    };
    let scratch = Scratch::new("lnk");
    let mut said = Vec::new();
    for which in ["u", "o"] {
        let world = World::new(scratch.dir.join(which), Scope::System);
        world.symlink("/etc/systemd/system/l.service", "/opt/x.service");
        world.symlink("/opt/x.service", "/usr/lib/systemd/system/c.socket");
        for name in ["x.service", "c.socket"] {
            world.write(&format!("/usr/lib/systemd/system/{name}"), "[Install]\nWantedBy=d.target\n");
            world.symlink(&format!("/etc/systemd/system/d.target.wants/{name}"), &format!("/usr/lib/systemd/system/{name}"));
        }
        world.assert_contained();
        let (mut before, mut after) = (Vec::new(), Vec::new());
        snapshot(&world.root, "", &mut before);
        let op = Operation { verb: "disable", runtime: false, force: false, names: vec!["l.service".to_owned()] };
        let result = if which == "u" { world.upstream_change(&systemctl, &op) } else { world.our_change(&op, None) };
        snapshot(&world.root, "", &mut after);
        assert_eq!(before, after, "{which}");
        assert!(!result.1, "{which} {result:?}");
        said.push(result);
    }
    assert_eq!(said[0], said[1]);
}

/// Whether a program can have a mount namespace of its own here, with
/// these arguments of `unshare`.
fn mount_namespace() -> Option<&'static [&'static str]> {
    let ways: [&'static [&'static str]; 2] =
        [&["--mount", "--propagation=private"], &["--user", "--map-root-user", "--mount"]];
    ways.into_iter().find(|flags| {
        Command::new("unshare")
            .args(*flags)
            .args(["mount", "-t", "tmpfs", "tmpfs", "/tmp"])
            .output()
            .is_ok_and(|o| o.status.success())
    })
}

/// Reverting a unit with something mounted in its drop-in directories:
/// neither removes what is behind a mount point, and both remove the rest,
/// fail, and say the same (entries 39 and 45 of `docs/upstream-issues.md`
/// for what they say). In a mount namespace, on a tmpfs of its own.
#[test]
fn reverting_leaves_mounts_alone() {
    let Some(systemctl) = systemctl() else {
        return;
    };
    if std::env::var_os("SD_TEST_MOUNT_NAMESPACE").is_none() {
        let Some(flags) = mount_namespace() else {
            eprintln!("no mount namespace can be made here, not reverting units with mounts in their directories");
            return;
        };
        let status = Command::new("unshare")
            .args(flags)
            .arg(std::env::current_exe().unwrap())
            .args(["--exact", "reverting_leaves_mounts_alone", "--nocapture"])
            .env("SD_TEST_MOUNT_NAMESPACE", "1")
            .status()
            .unwrap();
        assert!(status.success(), "in a mount namespace");
        return;
    }
    let run = |program: &str, args: &[&str]| {
        let out = Command::new(program).args(args).output().unwrap();
        assert!(out.status.success(), "{program} {args:?}: {}", String::from_utf8_lossy(&out.stderr));
    };
    let scratch = Scratch::new("mnt");
    let dir = scratch.dir.to_str().unwrap().to_owned();
    run("mount", &["-t", "tmpfs", "tmpfs", &dir]);
    let etc = "/etc/systemd/system";
    let mut said = Vec::new();
    for which in ["u", "o"] {
        let world = World::new(scratch.dir.join(which), Scope::System);
        for name in ["a.service", "b.service", "c.service", "d.target"] {
            world.write(&format!("/usr/lib/systemd/system/{name}"), "[Unit]\n");
        }
        for name in ["file", "sub/file", "one-file", "behind/x.conf"] {
            world.write(&format!("/srv/{name}"), "kept");
        }
        let at = |path: &str| world.at(path).to_str().unwrap().to_owned();
        // a: a bind mount of the same file system between other things, and
        // a tmpfs further down.
        for name in ["10.conf", "bind/hidden", "more/tmpfs/hidden", "more/x", "zz/z"] {
            world.write(&format!("{etc}/a.service.d/{name}"), "x");
        }
        run("mount", &["--bind", &at("/srv"), &at(&format!("{etc}/a.service.d/bind"))]);
        run("mount", &["-t", "tmpfs", "tmpfs", &at(&format!("{etc}/a.service.d/more/tmpfs"))]);
        std::fs::write(at(&format!("{etc}/a.service.d/more/tmpfs/file")), "kept").unwrap();
        // b: a file that is mounted over.
        for name in ["20.conf", "30.conf"] {
            world.write(&format!("{etc}/b.service.d/{name}"), "x");
        }
        run("mount", &["--bind", &at("/srv/one-file"), &at(&format!("{etc}/b.service.d/20.conf"))]);
        // c: the directory is itself a mount point.
        world.write(&format!("{etc}/c.service.d/hidden"), "x");
        run("mount", &["--bind", &at("/srv/behind"), &at(&format!("{etc}/c.service.d"))]);
        // d: nothing special.
        world.write(&format!("{etc}/d.target.d/40.conf"), "x");
        world.assert_contained();
        for names in [vec!["a.service"], vec!["b.service"], vec!["c.service"], vec!["a.service", "b.service", "d.target"]] {
            let op = Operation { verb: "revert", runtime: false, force: false, names: names.iter().map(|n| n.to_string()).collect() };
            let result = if which == "u" { world.upstream_change(&systemctl, &op) } else { world.our_change(&op, None) };
            let mut tree = Vec::new();
            snapshot(&world.root, "", &mut tree);
            assert!(!result.1, "{which} {names:?} {result:?}");
            for kept in ["/srv/file", "/srv/sub/file", "/srv/one-file", &format!("{etc}/a.service.d/more/tmpfs/file")] {
                assert!(tree.iter().any(|l| l.starts_with(&format!("{kept} "))), "{which} {names:?}: {kept} is gone");
            }
            said.push((names, result, tree));
        }
        assert!(!said.last().unwrap().2.iter().any(|l| l.contains("10.conf") || l.contains("30.conf") || l.contains("d.target.d")));
    }
    let (theirs, ours) = said.split_at(said.len() / 2);
    eprintln!("reverting with mounts: {:?}", theirs.iter().map(|(names, result, _)| (names, result)).collect::<Vec<_>>());
    assert_eq!(theirs, ours);
    run("umount", &["--recursive", &dir]);
}

/// `matches_upstream_on_changes` once more in processes with another umask,
/// which `systemctl` and our port then both run with: the directories they
/// make have one mode whatever it is.
#[test]
fn changes_under_other_umasks() {
    if systemctl().is_none() {
        return;
    }
    for umask in ["000", "077", "027"] {
        eprintln!("umask {umask}:");
        let status = Command::new("/bin/sh")
            .args(["-c", "umask \"$0\" && exec \"$@\"", umask])
            .arg(std::env::current_exe().unwrap())
            .args(["--exact", "matches_upstream_on_changes", "--nocapture"])
            .env("SD_ORACLE_CASES", "600")
            .status()
            .unwrap();
        assert!(status.success(), "with umask {umask}");
    }
}

/// Operations that make directories, one inside the other where nothing is
/// there yet.
const MAKING_DIRECTORIES: &[(&str, bool, &[&str])] = &[
    ("mask", false, &["m.service"]),
    ("mask", true, &["m.service"]),
    ("add-wants", false, &["d.target", "a.service"]),
    ("add-requires", true, &["d.target", "a.service"]),
    ("enable", false, &["a.service"]),
    ("set-default", false, &["d.target"]),
];

/// What `directories_under_umasks_that_lock_them` runs under the umask: the
/// operations on the trees below `SD_INSTALL_UMASK_CHILD`, which are there.
/// Does nothing as a test of its own.
#[test]
fn child_makes_directories() {
    let (Some(dir), Some(systemctl)) = (std::env::var_os("SD_INSTALL_UMASK_CHILD"), systemctl()) else {
        return;
    };
    for (n, (verb, runtime, names)) in MAKING_DIRECTORIES.iter().enumerate() {
        let op = Operation { verb, runtime: *runtime, force: false, names: names.iter().map(|n| n.to_string()).collect() };
        let world = |side: &str| {
            let root = Path::new(&dir).join(format!("{side}{n}"));
            World { given: root.clone(), root, scope: Scope::System, env: Vec::new(), other_lines: Default::default() }
        };
        let theirs = world("u").upstream_change(&systemctl, &op);
        assert!(theirs.1, "{op:?}: {:?}", theirs.0);
        assert_eq!(theirs, world("o").our_change(&op, None), "{op:?}");
    }
}

/// A directory made under these umasks cannot be read, written to or gone
/// into by its owner before its mode is set to 0755. Root may do all of it,
/// so this says more when run by another user.
#[test]
fn directories_under_umasks_that_lock_them() {
    if systemctl().is_none() {
        return;
    }
    let scratch = Scratch::new("lock");
    let mut differences = Vec::new();
    let umasks = ["0400", "0300", "0777"];
    for umask in umasks {
        let dir = scratch.dir.join(umask);
        let roots = |n: usize| ["u", "o"].map(|side| dir.join(format!("{side}{n}")));
        for root in (0..MAKING_DIRECTORIES.len()).flat_map(roots) {
            let world = World::new(root, Scope::System);
            world.write("/usr/lib/systemd/system/a.service", "[Install]\nWantedBy=w.target\nAlias=al.service\n");
            world.write("/usr/lib/systemd/system/d.target", "[Install]\nAlias=default.target\n");
        }
        let status = Command::new("/bin/sh")
            .args(["-c", "umask \"$0\" && exec \"$@\"", umask])
            .arg(std::env::current_exe().unwrap())
            .args(["--exact", "child_makes_directories", "--nocapture"])
            .env("SD_INSTALL_UMASK_CHILD", &dir)
            .status()
            .unwrap();
        assert!(status.success(), "with umask {umask}");
        for (n, op) in MAKING_DIRECTORIES.iter().enumerate() {
            let [theirs, ours] = roots(n).map(|root| {
                let mut tree = Vec::new();
                snapshot(&root, "", &mut tree);
                tree
            });
            assert!(theirs.iter().any(|l| l.starts_with("/etc/systemd/system") || l.starts_with("/run/systemd/system")));
            if theirs != ours {
                differences.push(format!("umask {umask}, {op:?}: upstream {theirs:?}, ours {ours:?}"));
            }
        }
    }
    report("cases", umasks.len() * MAKING_DIRECTORIES.len(), &differences, "systemd 263");
}

const CHANGE_MUTATIONS: &[&str] = &["flag-runtime", "flag-force", "dry-run", "silent", "no-notice", "drop-warnings"];

#[test]
fn planted_bugs_in_changes_are_noticed() {
    let Some(systemctl) = systemctl() else {
        return;
    };
    let scratch = Scratch::new("chm");
    let mut noticed = BTreeMap::new();
    for m in CHANGE_MUTATIONS {
        let tally = run_changes(&systemctl, &scratch.dir.join(m), 0x00C0_FFEE, 400, Some(m), false);
        noticed.insert(*m, tally.failures.len());
    }
    eprintln!("planted bugs in changes: differences per mutation: {noticed:?}");
    for m in CHANGE_MUTATIONS {
        assert!(noticed.get(m).copied().unwrap_or(0) > 0, "the comparison does not notice the planted bug {m:?}");
    }
}
