// SPDX-License-Identifier: LGPL-2.1-or-later
//! systemctl's own command line: its option table, its verb table, the
//! compatibility routing by invoked name, and the argument parsing and
//! validation that happen *before* systemctl would contact the service
//! manager over D-Bus.
//!
//! This is the pre-bus surface the fuzzer `fuzz-systemctl-parse-argv`
//! exercises, plus the verb-dispatch argument checks reached from
//! `systemctl_main()`. Once a well-formed verb's arguments are accepted, the
//! file verbs that `--root=` puts on the offline path are carried out here
//! via [`crate::file_verbs`]; everything else a verb would do — talking to
//! the manager — is still reported via [`Outcome::reached_bus`].
//!
//! Upstream reference (not in the port-map scope, like `src/analyze/`):
//! `src/systemctl/systemctl.c` (`systemctl_parse_argv`, `systemctl_main`,
//! the verb table) and `src/systemctl/systemctl.c`
//! `systemctl_dispatch_parse_argv` for the compat routing.

use crate::cli::options::{self, Matched, Mode, OptDef, OptionParser, Step};
use crate::cli::verbs::{self, Dispatch, VerbDef, VERB_ANY};
use crate::file_verbs;
use sd_unit_file::resolve::Scope;
use std::ffi::OsString;
use std::os::unix::ffi::OsStrExt;

/// What a parse produced, modelled so a differential test can compare it with
/// the real `systemctl` for command lines that end before the bus.
#[derive(Debug, Default)]
pub struct Outcome {
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
    pub exit: i32,
    /// The command line parsed cleanly and would now contact the manager (or
    /// do file work); nothing beyond this point is modelled here.
    pub reached_bus: bool,
    /// The command line routed to a compatibility command (halt/poweroff/
    /// reboot/shutdown), which this increment does not implement.
    pub deferred_compat: bool,
}

impl Outcome {
    fn error(msg: &[u8]) -> Outcome {
        let mut stderr = msg.to_vec();
        stderr.push(b'\n');
        Outcome { stderr, exit: 1, ..Outcome::default() }
    }
    fn bus() -> Outcome {
        Outcome { reached_bus: true, ..Outcome::default() }
    }
}

// --- systemctl's option table, in source order (determines abbreviation and
// "ambiguous; possibilities:" output). A port of the OPTION* stanzas in
// systemctl_parse_argv(). ---

const fn flag(short: u8, long: &'static str) -> OptDef {
    OptDef { short, long, takes_arg: false, optional_arg: false, stops_parsing: false, experimental: false, tag: 0 }
}
const fn arg(short: u8, long: &'static str) -> OptDef {
    OptDef { short, long, takes_arg: true, optional_arg: false, stops_parsing: false, experimental: false, tag: 0 }
}

pub const OPTIONS: &[OptDef] = &[
    flag(b'h', "help"),
    flag(0, "version"),
    flag(0, "system"),
    flag(0, "user"),
    arg(b'C', "capsule"),
    arg(b'H', "host"),
    arg(b'M', "machine"),
    arg(b't', "type"),
    arg(0, "state"),
    flag(0, "failed"),
    arg(b'p', "property"),
    arg(b'P', ""),
    flag(b'a', "all"),
    flag(b'l', "full"),
    flag(b'r', "recursive"),
    flag(0, "reverse"),
    flag(0, "before"),
    flag(0, "after"),
    flag(0, "with-dependencies"),
    arg(0, "job-mode"),
    flag(b'T', "show-transaction"),
    flag(0, "show-types"),
    flag(0, "value"),
    arg(0, "check-inhibitors"),
    flag(0, "ignore-inhibitors"),
    flag(b'i', ""),
    arg(b's', "signal"),
    arg(0, "kill-whom"),
    arg(0, "kill-value"),
    arg(0, "kill-subgroup"),
    arg(0, "what"),
    flag(0, "now"),
    flag(0, "dry-run"),
    flag(b'q', "quiet"),
    flag(b'v', "verbose"),
    flag(0, "no-warn"),
    flag(0, "wait"),
    flag(0, "no-block"),
    flag(0, "no-wall"),
    arg(0, "message"),
    flag(0, "no-reload"),
    arg(0, "legend"),
    flag(0, "no-pager"),
    flag(0, "no-ask-password"),
    flag(0, "global"),
    flag(0, "runtime"),
    flag(0, "vendor"),
    flag(b'f', "force"),
    arg(0, "preset-mode"),
    arg(0, "root"),
    arg(0, "image"),
    arg(0, "image-policy"),
    arg(b'n', "lines"),
    arg(b'o', "output"),
    flag(0, "firmware-setup"),
    arg(0, "boot-loader-menu"),
    arg(0, "boot-loader-entry"),
    arg(0, "reboot-argument"),
    arg(0, "kernel-cmdline"),
    flag(0, "kernel-cmdline-reuse"),
    flag(0, "plain"),
    arg(0, "timestamp"),
    flag(0, "read-only"),
    flag(0, "mkdir"),
    flag(0, "marked"),
    arg(0, "drop-in"),
    arg(0, "when"),
    flag(0, "stdin"),
    arg(0, "wait-timeout"),
    flag(0, "fail"),
    flag(0, "irreversible"),
    flag(0, "ignore-dependencies"),
    flag(0, "no-legend"),
    // -. : short-only, optional argument; the "units starting with a dash" hint.
    OptDef { short: b'.', long: "", takes_arg: true, optional_arg: true, stops_parsing: false, experimental: false, tag: 0 },
    // --introspect-cli : experimental, hidden.
    OptDef { short: 0, long: "introspect-cli", takes_arg: false, optional_arg: false, stops_parsing: false, experimental: true, tag: 0 },
];

// --- systemctl's verb table, in source order (determines the "did you mean"
// suggestion's tie-breaking). A port of the VERB_SCOPE stanzas, including the
// deprecated/hidden compat verbs at the end. ---

const fn verb(name: &'static str, min: u32, max: u32) -> VerbDef {
    VerbDef { name, min_args: min, max_args: max, default: false }
}

pub const VERBS: &[VerbDef] = &[
    VerbDef { name: "list-units", min_args: VERB_ANY, max_args: VERB_ANY, default: true },
    verb("list-automounts", VERB_ANY, VERB_ANY),
    verb("list-paths", VERB_ANY, VERB_ANY),
    verb("list-sockets", VERB_ANY, VERB_ANY),
    verb("list-timers", VERB_ANY, VERB_ANY),
    verb("is-active", 2, VERB_ANY),
    verb("is-failed", VERB_ANY, VERB_ANY),
    verb("status", VERB_ANY, VERB_ANY),
    verb("show", VERB_ANY, VERB_ANY),
    verb("cat", 2, VERB_ANY),
    verb("help", VERB_ANY, VERB_ANY),
    verb("list-dependencies", VERB_ANY, VERB_ANY),
    verb("start", 2, VERB_ANY),
    verb("stop", 2, VERB_ANY),
    verb("reload", 2, VERB_ANY),
    verb("restart", 2, VERB_ANY),
    verb("try-restart", 2, VERB_ANY),
    verb("enqueue-marked", 1, 1),
    verb("reload-or-restart", VERB_ANY, VERB_ANY),
    verb("try-reload-or-restart", 2, VERB_ANY),
    verb("isolate", 2, 2),
    verb("wait", 2, 2),
    verb("kill", 2, VERB_ANY),
    verb("clean", 2, VERB_ANY),
    verb("freeze", 2, VERB_ANY),
    verb("thaw", 2, VERB_ANY),
    verb("set-property", 3, VERB_ANY),
    verb("bind", 3, 4),
    verb("mount-image", 4, 5),
    verb("service-log-level", 2, 3),
    verb("service-log-target", 2, 3),
    verb("reset-failed", VERB_ANY, VERB_ANY),
    verb("whoami", VERB_ANY, VERB_ANY),
    verb("list-unit-files", VERB_ANY, VERB_ANY),
    verb("enable", 2, VERB_ANY),
    verb("disable", 2, VERB_ANY),
    verb("reenable", 2, VERB_ANY),
    verb("preset", 2, VERB_ANY),
    verb("preset-all", VERB_ANY, 1),
    verb("is-enabled", 2, VERB_ANY),
    verb("mask", 2, VERB_ANY),
    verb("unmask", 2, VERB_ANY),
    verb("link", 2, VERB_ANY),
    verb("revert", 2, VERB_ANY),
    verb("add-wants", 3, VERB_ANY),
    verb("add-requires", 3, VERB_ANY),
    verb("edit", 2, VERB_ANY),
    verb("get-default", VERB_ANY, 1),
    verb("set-default", 2, 2),
    verb("list-machines", VERB_ANY, VERB_ANY),
    verb("list-jobs", VERB_ANY, VERB_ANY),
    verb("cancel", VERB_ANY, VERB_ANY),
    verb("show-environment", VERB_ANY, 1),
    verb("set-environment", 2, VERB_ANY),
    verb("unset-environment", 2, VERB_ANY),
    verb("import-environment", VERB_ANY, VERB_ANY),
    verb("daemon-reload", 1, 1),
    verb("daemon-reexec", 1, 1),
    verb("log-level", VERB_ANY, 2),
    verb("log-target", VERB_ANY, 2),
    verb("service-watchdogs", VERB_ANY, 2),
    verb("is-system-running", VERB_ANY, 1),
    verb("default", VERB_ANY, 1),
    verb("rescue", VERB_ANY, 1),
    verb("emergency", VERB_ANY, 1),
    verb("halt", VERB_ANY, 1),
    verb("poweroff", VERB_ANY, 1),
    verb("reboot", VERB_ANY, 1),
    verb("kexec", VERB_ANY, 1),
    verb("soft-reboot", VERB_ANY, 1),
    verb("exit", VERB_ANY, 2),
    verb("switch-root", VERB_ANY, VERB_ANY),
    verb("sleep", VERB_ANY, 1),
    verb("suspend", VERB_ANY, 1),
    verb("hibernate", VERB_ANY, 1),
    verb("hybrid-sleep", VERB_ANY, 1),
    verb("suspend-then-hibernate", VERB_ANY, 1),
    // Compatibility aliases / deprecated verbs, hidden from --help but present
    // for dispatch and for the "did you mean" suggestion.
    verb("clear-jobs", VERB_ANY, 1),
    verb("condstop", 2, VERB_ANY),
    verb("reload-or-try-restart", 2, VERB_ANY),
    verb("force-reload", 2, VERB_ANY),
    verb("condreload", 2, VERB_ANY),
    verb("condrestart", 2, VERB_ANY),
    verb("check", 2, VERB_ANY),
];

/// The basename of `argv[0]`, i.e. `program_invocation_short_name`.
fn short_name(argv0: &[u8]) -> &[u8] {
    match argv0.iter().rposition(|&b| b == b'/') {
        Some(i) => argv0.get(i + 1..).unwrap_or(argv0),
        None => argv0,
    }
}

/// The name the program was invoked as, honouring `$SYSTEMD_INVOKED_AS`.
fn invoked_name(argv0: &[u8]) -> Vec<u8> {
    if let Some(v) = std::env::var_os("SYSTEMD_INVOKED_AS") {
        let b = v.as_bytes();
        if !b.is_empty() {
            return short_name(b).to_vec();
        }
    }
    short_name(argv0).to_vec()
}

/// State gathered from systemctl's options that the post-parse validation and
/// `systemctl_main()` read. Only the pre-bus-relevant fields are modelled.
#[derive(Default)]
struct Args {
    runtime_scope_non_system: bool,
    transport_remote: bool,
    transport_capsule: bool,
    scope_user: bool,
    wait: bool,
    no_block: bool,
    marked: bool,
    runtime: bool,
    vendor: bool,
    root: bool,
    image: bool,
    force: bool,
    quiet: bool,
    /// The `--root=` value, kept for the file verbs it puts on the offline
    /// (client-side) path.
    root_path: Option<Vec<u8>>,
}

/// Parse a full argv (including `argv[0]`) the way `systemctl` would, up to
/// the point it would talk to the manager. The result mirrors what running
/// the real binary prints and exits with for a pre-bus command line.
pub fn parse(argv: &[OsString]) -> Outcome {
    let argv0: &[u8] = argv.first().map(|a| a.as_bytes()).unwrap_or(b"systemctl");
    let invoked = invoked_name(argv0);

    // systemctl_dispatch_parse_argv(): route compat commands by invoked name.
    for token in [b"halt".as_slice(), b"poweroff", b"reboot", b"shutdown"] {
        if contains(&invoked, token) {
            return Outcome { deferred_compat: true, ..Outcome::default() };
        }
    }

    systemctl_parse_argv(argv0, argv)
}

fn contains(haystack: &[u8], needle: &[u8]) -> bool {
    if needle.is_empty() {
        return true;
    }
    haystack.windows(needle.len()).any(|w| w == needle)
}

fn systemctl_parse_argv(argv0: &[u8], argv: &[OsString]) -> Outcome {
    let prog_short = short_name(argv0);
    // $SYSTEMD_EXPERIMENTAL enables experimental options (build has the envvar
    // feature). We never exercise --introspect-cli in the differential.
    let experimental = std::env::var_os("SYSTEMD_EXPERIMENTAL").is_some();

    let mut parser = OptionParser::new(prog_short, OPTIONS, options::argv_bytes(argv), Mode::Normal, experimental);
    let mut state = Args::default();

    loop {
        match parser.advance() {
            Step::Done => break,
            Step::Err(msg) => return Outcome::error(&msg),
            Step::Opt(m) => {
                if let Some(o) = handle_option(argv0, &m, &mut state) {
                    return o;
                }
            }
        }
    }

    // --- Post-parse validation, in upstream order. ---
    if state.transport_remote && !matches_system(&state) {
        return Outcome::error(b"Cannot access user instance remotely.");
    }
    if state.transport_capsule && !state.scope_user {
        return Outcome::error(b"Cannot access system instance with --capsule=/-C.");
    }
    if state.wait && state.no_block {
        return Outcome::error(b"--wait may not be combined with --no-block.");
    }

    let args = parser.args();
    let n_args = args.len();
    let first: &[u8] = args.first().map(|a| a.as_bytes()).unwrap_or(b"");
    let do_reload_or_restart = first == b"reload-or-restart";

    if state.marked {
        if !do_reload_or_restart {
            return Outcome::error(b"--marked may only be used with 'reload-or-restart'.");
        }
        if n_args > 1 {
            return Outcome::error(b"No additional arguments allowed with 'reload-or-restart --marked'.");
        }
    } else if do_reload_or_restart && n_args <= 1 {
        return Outcome::error(b"List of units to restart/reload is required.");
    }

    if state.image && state.root {
        return Outcome::error(
            b"Please specify either --root= or --image=, the combination of both is not supported.",
        );
    }

    if state.vendor {
        if state.transport_remote || state.transport_capsule {
            return Outcome::error(b"--vendor is only supported with the local transport.");
        }
        if !matches!(first, b"enable" | b"disable" | b"reenable" | b"preset" | b"preset-all") {
            return Outcome::error(
                b"--vendor may only be used with 'enable', 'disable', 'reenable', 'preset' or 'preset-all'.",
            );
        }
        if state.runtime {
            return Outcome::error(b"--vendor may not be combined with --runtime.");
        }
        if state.scope_user {
            return Outcome::error(b"--vendor is not supported for --user, use --global instead.");
        }
    }

    // systemctl_main(): the --root/online-only pre-check, then dispatch_verb.
    let args_bytes: Vec<Vec<u8>> = args.iter().map(|a| a.as_bytes().to_vec()).collect();
    if state.root || state.image {
        if let Some(v) = verbs::find_verb(VERBS, args_bytes.first().map(Vec::as_slice)) {
            // Every systemctl verb that is VERB_ONLINE_ONLY cannot be used
            // with --root=/--image=. We do not model per-verb online-only
            // flags in this increment, so this check is deferred.
            let _ = v;
        }
    }

    match verbs::dispatch_verb(VERBS, &args_bytes) {
        Dispatch::Err(msg) => Outcome::error(&msg),
        Dispatch::Run => run_dispatched(&state, &args_bytes),
    }
}

/// A well-formed verb: carry out the file verbs that `--root=` puts on the
/// offline path, and report every other verb as not yet modelled.
fn run_dispatched(state: &Args, args: &[Vec<u8>]) -> Outcome {
    let verb = args.first().map(Vec::as_slice).unwrap_or(b"");
    match &state.root_path {
        Some(root) if file_verbs::is_file_verb(verb) => {
            let sel = file_verbs::Selection {
                scope: install_scope(state),
                root: root.clone(),
                runtime: state.runtime,
                force: state.force,
                quiet: state.quiet,
            };
            let out = file_verbs::run(verb, args.get(1..).unwrap_or_default(), &sel);
            Outcome { stdout: out.stdout, stderr: out.stderr, exit: out.exit, ..Outcome::default() }
        }
        // Without --root=, or for a verb that still needs the manager or a
        // task of its own (preset, list-unit-files, the online verbs), this
        // increment stops before the bus.
        _ => Outcome::bus(),
    }
}

/// The install scope the scope options select.
fn install_scope(state: &Args) -> Scope {
    if state.scope_user {
        Scope::User
    } else if state.runtime_scope_non_system {
        Scope::Global
    } else {
        Scope::System
    }
}

fn matches_system(state: &Args) -> bool {
    !state.runtime_scope_non_system
}

/// Apply an option's pre-bus effect. Returns `Some(outcome)` for the options
/// that terminate parsing themselves (`--help`, `--version`, `-.`); `None`
/// otherwise.
fn handle_option(argv0: &[u8], m: &Matched, state: &mut Args) -> Option<Outcome> {
    match (m.def.long, m.def.short) {
        ("help", _) => Some(help()),
        ("version", _) => Some(version()),
        ("system", _) => {
            state.runtime_scope_non_system = false;
            state.scope_user = false;
            None
        }
        ("user", _) => {
            state.runtime_scope_non_system = true;
            state.scope_user = true;
            None
        }
        ("global", _) => {
            state.runtime_scope_non_system = true;
            state.scope_user = false;
            None
        }
        ("host", _) => {
            state.transport_remote = true;
            None
        }
        (_, b'C') => {
            // --capsule: validation of the capsule name is deferred; the
            // differential does not feed it an argument.
            state.transport_capsule = true;
            state.runtime_scope_non_system = true;
            state.scope_user = true;
            None
        }
        ("wait", _) => {
            state.wait = true;
            None
        }
        ("no-block", _) => {
            state.no_block = true;
            None
        }
        ("marked", _) => {
            state.marked = true;
            None
        }
        ("runtime", _) => {
            state.runtime = true;
            None
        }
        ("vendor", _) => {
            state.vendor = true;
            None
        }
        ("root", _) => {
            state.root = true;
            state.root_path = Some(m.arg.clone().unwrap_or_default());
            None
        }
        ("force", _) => {
            state.force = true;
            None
        }
        ("quiet", _) => {
            state.quiet = true;
            None
        }
        ("image", _) => {
            state.image = true;
            None
        }
        ("", b'.') => Some(dash_dot_hint(argv0, m.arg.as_deref())),
        // introspect-cli reaches here only when experimental is enabled; its
        // output is build-dependent JSON, deferred and not compared.
        ("introspect-cli", _) => Some(Outcome::bus()),
        // Every other option: recognized and consumed, no pre-bus effect that
        // the modelled validation or dispatch reads. (Argument semantics are
        // deferred; the differential never feeds these an argument.)
        _ => None,
    }
}

/// `-.`: "invalid option" plus the hint on escaping unit names with `--`.
/// A port of the `OPTION_SHORT_FLAGS(..., '.', ...)` branch of
/// `systemctl_parse_argv`. Both lines use `program_invocation_name`, the full
/// `argv[0]`.
fn dash_dot_hint(argv0: &[u8], arg: Option<&[u8]>) -> Outcome {
    let mut stderr = Vec::new();
    stderr.extend_from_slice(argv0);
    stderr.extend_from_slice(b": invalid option -- '.'\n");
    stderr.extend_from_slice(b"Hint: to specify units starting with a dash, use \"--\":\n      ");
    stderr.extend_from_slice(argv0);
    stderr.extend_from_slice(" [OPTIONS\u{2026}] COMMAND -- -.".as_bytes());
    stderr.extend_from_slice(arg.unwrap_or(b"mount"));
    stderr.extend_from_slice(" \u{2026}\n".as_bytes());
    Outcome { stderr, exit: 1, ..Outcome::default() }
}

/// `--help`: content is build-dependent (experimental markers, table layout)
/// and intentionally not matched against upstream. We print a short own help
/// and exit 0.
fn help() -> Outcome {
    Outcome {
        stdout: b"systemctl [OPTIONS...] COMMAND [UNIT...]\n\
                  Query or send control commands to the system manager.\n\
                  (sd-oxide reimplementation; see 'man systemctl' for the full interface.)\n"
            .to_vec(),
        exit: 0,
        ..Outcome::default()
    }
}

/// `--version`: upstream prints a build-specific feature-flags line, so we
/// print our own and exclude it from the differential.
fn version() -> Outcome {
    Outcome {
        stdout: b"systemd 263 (sd-oxide)\n".to_vec(),
        exit: 0,
        ..Outcome::default()
    }
}
