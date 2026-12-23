// SPDX-License-Identifier: LGPL-2.1-or-later
//! The `systemctl` verbs that operate on unit files under `--root=` with no
//! running service manager: `enable`, `disable`, `reenable`, `link`,
//! `revert`, `mask`, `unmask`, `add-wants`, `add-requires`, `is-enabled`,
//! `set-default` and `get-default`.
//!
//! This is the glue upstream keeps in `src/systemctl/systemctl-enable.c`
//! (`verb_enable`), `systemctl-is-enabled.c` (`verb_is_enabled`),
//! `systemctl-add-dependency.c` (`verb_add_dependency`) and
//! `systemctl-set-default.c` (`verb_set_default`, `verb_get_default`), taken
//! on the `install_client_side() != INSTALL_CLIENT_SIDE_NO` branch that a
//! `--root=` always selects. The unit-file work itself — making and removing
//! the symlinks, and the lines systemctl logs for them — is
//! `sd_unit_file::install`, which `install_differential` already compares
//! against v263. This module only mangles the names, turns the options into
//! `install::Flags`, routes `install_changes_dump()`'s lines and the state
//! words to the right stream, prints the "no installation config" notice, and
//! sets systemctl's exit status. `src/systemctl/` is out of the port-map
//! scope (like `src/analyze/`), so this glue carries no `// port:` lines; the
//! `src/basic` helpers it reuses (`mangle_names`, `is_path`) are annotated.
//!
//! The server-side (bus) branch, `--now`, `--vendor`, `preset`/`preset-all`
//! and `list-unit-files`, and the extra `--user`-scope disable notice are not
//! here: a running manager, a feature, or a task of their own.
#![forbid(unsafe_code)]

use sd_unit_file::install::{self, Change, Flags, InstallPaths};
use sd_unit_file::lookup::LookupPaths;
use sd_unit_file::name::{self, NameError};
use sd_unit_file::path;
use sd_unit_file::resolve::Scope;
use std::ffi::OsStr;
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::path::Path;

const ENOENT: i32 = 2;
const EINVAL: i32 = 22;
const ENOTDIR: i32 = 20;
const ERFKILL: i32 = 132;

/// `EXIT_PROGRAM_OR_SERVICES_STATUS_UNKNOWN`, systemctl's exit status for
/// `is-enabled` when every unit asked about is unknown.
const EXIT_STATUS_UNKNOWN: i32 = 4;

/// The options the file verbs read, as `systemctl_parse_argv()` gathered
/// them. A `--root=` is what put us on this path, so it is always present.
pub struct Selection {
    pub scope: Scope,
    pub root: Vec<u8>,
    pub runtime: bool,
    pub force: bool,
    pub quiet: bool,
}

/// What a verb produced: the two streams and the exit status, which
/// `systemctl_main()` hands back unchanged.
pub struct VerbOutput {
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
    pub exit: i32,
}

/// `Getenv` for `LookupPaths::input_with()`: this process's environment.
fn env_get(key: &str) -> Option<Vec<u8>> {
    std::env::var_os(key).map(|v| v.into_vec())
}

/// The verbs this module carries out. `preset`, `preset-all` and
/// `list-unit-files` are file verbs too but wait on other tasks and stay on
/// the pre-bus placeholder path.
pub fn is_file_verb(verb: &[u8]) -> bool {
    matches!(
        verb,
        b"enable"
            | b"disable"
            | b"reenable"
            | b"link"
            | b"revert"
            | b"mask"
            | b"unmask"
            | b"add-wants"
            | b"add-requires"
            | b"is-enabled"
            | b"set-default"
            | b"get-default"
    )
}

/// Run `verb` with the positional operands `operands` (the verb itself
/// excluded) and the options in `sel`.
pub fn run(verb: &[u8], operands: &[Vec<u8>], sel: &Selection) -> VerbOutput {
    match verb {
        b"enable" | b"disable" | b"reenable" | b"link" | b"revert" | b"mask" | b"unmask" => {
            verb_enable(verb, operands, sel)
        }
        b"add-wants" | b"add-requires" => verb_add_dependency(verb, operands, sel),
        b"is-enabled" => verb_is_enabled(operands, sel),
        b"set-default" => verb_set_default(operands, sel),
        b"get-default" => verb_get_default(sel),
        // `is_file_verb()` and this `match` must agree.
        _ => VerbOutput { stdout: Vec::new(), stderr: Vec::new(), exit: 1 },
    }
}

// ---------------------------------------------------------------------------
// Shared helpers.
// ---------------------------------------------------------------------------

/// `is_path()`: a name that holds a directory separator.
// port: src/basic/path-util.c is_path
fn is_path(p: &[u8]) -> bool {
    p.contains(&b'/')
}

/// `path_make_absolute_cwd()`: `p` as it is when absolute, else below the
/// working directory. No simplification, as upstream.
// port: src/basic/path-util.c path_make_absolute_cwd partial
fn make_absolute_cwd(p: &[u8]) -> Result<Vec<u8>, i32> {
    if p.first() == Some(&b'/') {
        return Ok(p.to_vec());
    }
    let cwd = std::env::current_dir().map_err(|e| e.raw_os_error().unwrap_or(EINVAL))?;
    Ok(path::join(cwd.as_os_str().as_bytes(), p))
}

/// One name as `mangle_names()` leaves it: a qualified path made absolute, or
/// a unit name mangled with `suffix`. (`mangle_names()` lives in
/// `src/systemctl/systemctl-util.c`, out of the port-map scope.)
fn mangle_one(nameish: &[u8], suffix: &[u8]) -> Result<Vec<u8>, i32> {
    if is_path(nameish) {
        make_absolute_cwd(nameish)
    } else {
        match name::mangle_bytes(nameish, false, false, suffix) {
            Ok((mangled, _changed)) => Ok(mangled),
            Err(e) => Err(mangle_errno(e)),
        }
    }
}

fn mangle_names(names: &[Vec<u8>], suffix: &[u8]) -> Result<Vec<Vec<u8>>, i32> {
    names.iter().map(|n| mangle_one(n, suffix)).collect()
}

/// The errno systemctl's `log_error_errno()` would carry for a mangling
/// failure. Only the exit status (nonzero) is observed; the `%m` text that
/// uses it is not among the lines the differential compares.
fn mangle_errno(e: NameError) -> i32 {
    match e {
        NameError::TypeMismatch => 18, // -EXDEV, as unit_name_mangle_with_suffix
        _ => EINVAL,
    }
}

/// `UNIT_NAME_MANGLE`'s `.service` default suffix for a plain name.
const SUFFIX_SERVICE: &[u8] = b".service";
const SUFFIX_TARGET: &[u8] = b".target";

/// Build the install search paths for `sel`. The errno matches what
/// `lookup_paths_init()` would return for a `--root=` that is missing or is
/// not a directory.
fn make_paths(sel: &Selection) -> Result<InstallPaths, i32> {
    let root = Path::new(OsStr::from_bytes(&sel.root));
    let input = LookupPaths::input_with(sel.scope, Some(root), env_get).map_err(|e| e.raw_os_error().unwrap_or(ENOTDIR))?;
    InstallPaths::new(&input)
}

fn flags(sel: &Selection) -> Flags {
    Flags { runtime: sel.runtime, force: sel.force, dry_run: false }
}

/// The word `install_changes_dump()` is given for a verb, matching
/// `verb_enable`/`verb_add_dependency`/`verb_set_default`.
fn dump_verb(verb: &[u8]) -> &str {
    match verb {
        b"add-wants" | b"add-requires" => "add dependency on",
        b"set-default" => "set default",
        b"enable" => "enable",
        b"disable" => "disable",
        b"reenable" => "reenable",
        b"link" => "link",
        b"revert" => "revert",
        b"mask" => "mask",
        b"unmask" => "unmask",
        _ => "",
    }
}

/// The notice `verb_enable` logs when a unit carried no installation config.
const NO_INSTALL_NOTICE: &str = "The unit files have no installation config (WantedBy=, RequiredBy=, UpheldBy=,\n\
Also=, or Alias= settings in the [Install] section, and DefaultInstance= for\n\
template units). This means they are not meant to be enabled or disabled using systemctl.\n \n\
Possible reasons for having these kinds of units are:\n\
\u{2022} A unit may be statically enabled by being symlinked from another unit's\n  .wants/, .requires/, or .upholds/ directory.\n\
\u{2022} A unit's purpose may be to act as a helper for some other unit which has\n  a requirement dependency on it.\n\
\u{2022} A unit may be started when needed via activation (socket, path, timer,\n  D-Bus, udev, scripted systemctl call, ...).\n\
\u{2022} In case of template units, the unit is meant to be enabled with some\n  instance name specified.";

/// `log_*` writes a line to stderr: the message and a newline.
fn log_line(stderr: &mut Vec<u8>, msg: &str) {
    stderr.extend_from_slice(msg.as_bytes());
    stderr.push(b'\n');
}

// ---------------------------------------------------------------------------
// enable / disable / reenable / link / revert / mask / unmask
// ---------------------------------------------------------------------------

fn verb_enable(verb: &[u8], operands: &[Vec<u8>], sel: &Selection) -> VerbOutput {
    let mut stderr = Vec::new();

    let mut names = match mangle_names(operands, SUFFIX_SERVICE) {
        Ok(n) => n,
        Err(e) => return mangle_failure(&mut stderr, e),
    };

    // `disable` works on names, not paths; `link` wants absolute, simplified
    // paths. Their warnings go to stderr but are not among the compared
    // lines (like the mangling warning above).
    if verb == b"disable" {
        for n in &mut names {
            if is_path(n) {
                if let Ok((start, len)) = path::extract_filename(n) {
                    *n = n.get(start..start + len).unwrap_or_default().to_vec();
                }
            }
        }
    } else if verb == b"link" {
        if let Err(e) = normalize_link_paths(&mut names) {
            return mangle_failure(&mut stderr, e);
        }
    }

    let paths = match make_paths(sel) {
        Ok(p) => p,
        Err(e) => return dump_only(&mut stderr, Err(e), verb, &[], sel.quiet),
    };
    let fl = flags(sel);
    let mut changes: Vec<Change> = Vec::new();
    let mut carries_install_info: Option<bool> = None;

    let result: Result<(), i32> = match verb {
        b"enable" => install::enable(&paths, fl, &names, &env_get, &mut changes).map(|info| carries_install_info = Some(info)),
        b"disable" => install::disable(&paths, fl, &names, &env_get, &mut changes).map(|info| carries_install_info = Some(info)),
        b"reenable" => install::reenable(&paths, fl, &names, &env_get, &mut changes).map(|info| carries_install_info = Some(info)),
        b"link" => install::link(&paths, fl, &names, &mut changes),
        b"revert" => install::revert(&paths, &names, &mut changes),
        b"mask" => install::mask(&paths, fl, &names, &mut changes),
        b"unmask" => install::unmask(&paths, fl, &names, &mut changes),
        _ => Ok(()),
    };

    let (lines, result) = install::changes_dump(result, dump_verb(verb), &changes, sel.quiet);
    for l in &lines {
        log_line(&mut stderr, l);
    }

    // `carries_install_info == 0 && !arg_quiet` (and !--no-warn, which we do
    // not model): the notice that nothing was meant to be enabled.
    if result.is_ok() && carries_install_info == Some(false) && !sel.quiet {
        log_line(&mut stderr, NO_INSTALL_NOTICE);
    }

    VerbOutput { stdout: Vec::new(), stderr, exit: exit_of(result) }
}

/// `normalize_link_paths()`: with `--root=` every link argument must be
/// absolute; each is then simplified. (In
/// `src/systemctl/systemctl-enable.c`, out of the port-map scope.)
fn normalize_link_paths(names: &mut [Vec<u8>]) -> Result<(), i32> {
    for n in names.iter_mut() {
        if n.first() == Some(&b'/') {
            *n = path::simplify(n);
        } else {
            // `!isempty(arg_root)` holds on this path.
            return Err(EINVAL);
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// add-wants / add-requires
// ---------------------------------------------------------------------------

fn verb_add_dependency(verb: &[u8], operands: &[Vec<u8>], sel: &Selection) -> VerbOutput {
    let mut stderr = Vec::new();

    let Some(target_in) = operands.first() else {
        return VerbOutput { stdout: Vec::new(), stderr, exit: 0 };
    };
    let target = match mangle_one(target_in, SUFFIX_TARGET) {
        Ok(t) => t,
        Err(e) => return mangle_failure(&mut stderr, e),
    };
    let names = match mangle_names(operands.get(1..).unwrap_or_default(), SUFFIX_SERVICE) {
        Ok(n) => n,
        Err(e) => return mangle_failure(&mut stderr, e),
    };
    let dependency = if verb == b"add-wants" { install::Dependency::Wants } else { install::Dependency::Requires };

    let paths = match make_paths(sel) {
        Ok(p) => p,
        Err(e) => return dump_only(&mut stderr, Err(e), verb, &[], sel.quiet),
    };
    let mut changes: Vec<Change> = Vec::new();
    let result = install::add_dependency(&paths, flags(sel), &names, &target, dependency, &env_get, &mut changes);
    let (lines, result) = install::changes_dump(result, dump_verb(verb), &changes, sel.quiet);
    for l in &lines {
        log_line(&mut stderr, l);
    }
    VerbOutput { stdout: Vec::new(), stderr, exit: exit_of(result) }
}

// ---------------------------------------------------------------------------
// is-enabled
// ---------------------------------------------------------------------------

fn verb_is_enabled(operands: &[Vec<u8>], sel: &Selection) -> VerbOutput {
    let mut stdout = Vec::new();
    let mut stderr = Vec::new();

    let names = match mangle_names(operands, SUFFIX_SERVICE) {
        Ok(n) => n,
        Err(e) => return mangle_failure(&mut stderr, e),
    };
    let paths = match make_paths(sel) {
        Ok(p) => p,
        // The first name's lookup would fail the same way.
        Err(e) => {
            let first = names.first().map(Vec::as_slice).unwrap_or_default();
            log_line(&mut stderr, &format!("Failed to get unit file state for {}: {}", show(first), install::strerror(e)));
            return VerbOutput { stdout, stderr, exit: 1 };
        }
    };

    let mut not_found = true;
    let mut enabled = false;
    for name in &names {
        match install::unit_file_state(&paths, name, &env_get) {
            Err(e) if e == ENOENT => {
                if !sel.quiet {
                    stdout.extend_from_slice(b"not-found\n");
                }
            }
            Err(e) => {
                log_line(&mut stderr, &format!("Failed to get unit file state for {}: {}", show(name), install::strerror(e)));
                return VerbOutput { stdout, stderr, exit: 1 };
            }
            Ok(state) => {
                not_found = false;
                use sd_unit_file::install_rules::UnitFileState::*;
                if matches!(state, Enabled | EnabledRuntime | Static | Alias | Indirect | Generated) {
                    enabled = true;
                }
                if !sel.quiet {
                    stdout.extend_from_slice(state.as_str().as_bytes());
                    stdout.push(b'\n');
                }
            }
        }
    }

    let exit = if enabled {
        0
    } else if not_found {
        EXIT_STATUS_UNKNOWN
    } else {
        1
    };
    VerbOutput { stdout, stderr, exit }
}

// ---------------------------------------------------------------------------
// set-default / get-default
// ---------------------------------------------------------------------------

fn verb_set_default(operands: &[Vec<u8>], sel: &Selection) -> VerbOutput {
    let mut stderr = Vec::new();

    let Some(arg) = operands.first() else {
        return VerbOutput { stdout: Vec::new(), stderr, exit: 1 };
    };
    let unit = match mangle_one(arg, SUFFIX_TARGET) {
        Ok(u) => u,
        Err(e) => return mangle_failure(&mut stderr, e),
    };

    let paths = match make_paths(sel) {
        Ok(p) => p,
        Err(e) => return dump_only(&mut stderr, Err(e), b"set-default", &[], sel.quiet),
    };
    // `systemctl set-default` always forces, and has no --runtime.
    let fl = Flags { runtime: false, force: true, dry_run: false };
    let mut changes: Vec<Change> = Vec::new();
    let result = install::set_default(&paths, fl, &unit, &env_get, &mut changes);
    let (lines, result) = install::changes_dump(result, "set default", &changes, sel.quiet);
    for l in &lines {
        log_line(&mut stderr, l);
    }
    if let Err(e) = result {
        return VerbOutput { stdout: Vec::new(), stderr, exit: exit_of(Err(e)) };
    }

    // emit_cmdline_warning() does nothing with --root. Then the note when
    // another unit is really the default.
    if !sel.quiet {
        match install::get_default(&paths, &env_get) {
            Ok(name) if name != unit => {
                log_line(&mut stderr, &format!("Note: \"{}\" is the default unit (possibly a runtime override).", show(&name)));
            }
            Ok(_) => {}
            Err(e) => {
                log_default_error(&mut stderr, e);
                return VerbOutput { stdout: Vec::new(), stderr, exit: 1 };
            }
        }
    }

    VerbOutput { stdout: Vec::new(), stderr, exit: 0 }
}

fn verb_get_default(sel: &Selection) -> VerbOutput {
    let mut stdout = Vec::new();
    let mut stderr = Vec::new();

    let paths = match make_paths(sel) {
        Ok(p) => p,
        Err(e) => {
            log_default_error(&mut stderr, e);
            return VerbOutput { stdout, stderr, exit: 1 };
        }
    };
    match install::get_default(&paths, &env_get) {
        Ok(name) => {
            stdout.extend_from_slice(&name);
            stdout.push(b'\n');
            VerbOutput { stdout, stderr, exit: 0 }
        }
        Err(e) => {
            log_default_error(&mut stderr, e);
            VerbOutput { stdout, stderr, exit: 1 }
        }
    }
}

/// `determine_default()`'s error line: the masked case has its own words.
fn log_default_error(stderr: &mut Vec<u8>, e: i32) {
    if e == ERFKILL {
        log_line(stderr, "Failed to get default target: Unit file is masked.");
    } else {
        log_line(stderr, &format!("Failed to get default target: {}", install::strerror(e)));
    }
}

// ---------------------------------------------------------------------------
// Small shared bits.
// ---------------------------------------------------------------------------

fn show(b: &[u8]) -> String {
    String::from_utf8_lossy(b).into_owned()
}

/// The exit status of a verb whose outcome is a single `Result`: zero on
/// success, one on any error (a negative return in upstream, mapped to
/// `EXIT_FAILURE`).
fn exit_of(result: Result<(), i32>) -> i32 {
    if result.is_ok() {
        0
    } else {
        1
    }
}

/// A mangling failure: upstream logs `Failed to mangle …: %m` (not a compared
/// line) and returns the error, so systemctl exits nonzero.
fn mangle_failure(stderr: &mut Vec<u8>, e: i32) -> VerbOutput {
    log_line(stderr, &format!("Failed to mangle unit name or path: {}", install::strerror(e)));
    VerbOutput { stdout: Vec::new(), stderr: std::mem::take(stderr), exit: 1 }
}

/// A failure before any change: dump the (empty) change list for its final
/// "Failed to … units: …" line, then exit nonzero.
fn dump_only(stderr: &mut Vec<u8>, result: Result<(), i32>, verb: &[u8], changes: &[Change], quiet: bool) -> VerbOutput {
    let (lines, result) = install::changes_dump(result, dump_verb(verb), changes, quiet);
    for l in &lines {
        log_line(stderr, l);
    }
    VerbOutput { stdout: Vec::new(), stderr: std::mem::take(stderr), exit: exit_of(result) }
}
