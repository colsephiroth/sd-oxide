# sd-oxide

This branch holds sd-oxide, an independent reimplementation of the systemd
service manager in Rust. It is not an upstream effort and nothing here is sent
to systemd/systemd. The work lives in `sd-oxide/`. Everything else in the tree
is upstream systemd at v263, kept unchanged as the read-only reference.

`AGENTS.md` is upstream's guidance for patches to upstream's C code. It does
not apply to work in `sd-oxide/`. Do not edit files outside `sd-oxide/` other
than this one, with one exception: the build option `-Dsd-oxide=true`, which
links the Rust of `sd-oxide/crates/sd-oxide-ffi` and of
`sd-oxide/crates/libsystemd` in place of C functions. For
it, and only as far as it needs, `meson_options.txt`, `meson.build` files and
`#ifndef SD_OXIDE` guards around swapped C functions may change. Keep those
changes minimal, never change what the build does with the option off, and
list every changed upstream file in `sd-oxide/docs/swapping.md`.

Four more files outside `sd-oxide/` are ours: `.github/workflows/sd-oxide-gate.yml`,
`.github/workflows/sd-oxide-board.yml`, `.github/README.md` and
`.github/CONTRIBUTING.md`. The second copies issue labels to the project board
(`sd-oxide/CONTRIBUTING.md`, "Tasks") with a token of Cole's: never let it run
on anything but issue labels, and read its header before you change it. GitHub shows the
last two as the repository's front page and contributing guide. The front page
is a symlink to `sd-oxide/README.md`. The guide is a copy of `sd-oxide/CONTRIBUTING.md`, because
the page GitHub links on new issues and pull requests does not follow symlinks:
edit the one in `sd-oxide/`, then copy it (`cp sd-oxide/CONTRIBUTING.md .github/`).
GitHub reads relative links from `.github/`, so every link in the two files starts
at the repository root (`/sd-oxide/docs/testing.md`). `tools/readme-status.py
--links` checks all of this.

One upstream file in `.github/` has an addition of ours: the last line of
`.github/CODEOWNERS` makes Cole the owner of every file, so that GitHub asks for
Cole's approval on each pull request. Keep it last, since the last match wins.

## Scope

- Replace the service manager only: `systemd` (PID 1 and `--user`),
  `systemctl`, `systemd-run`, `systemd-analyze`.
- A second track: the public library `libsystemd.so.0`, API by API
  (`crates/libsystemd`; sd-daemon, sd-id128, sd-login, sd-path, the
  sending functions of sd-journal, the validators of
  sd-bus, and not exported yet: a verified parser and reader of D-Bus
  messages). Same names,
  prototypes, behaviour and symbol versions as 263. The library is partial
  until every API is there; say so wherever it is described.
- Compatibility reference: systemd 263. Where the docs and the implementation
  disagree, upstream's behavior wins.

## Working rules

- Build one piece at a time. Each piece must be testable against real systemd
  before the next one starts.
- Differential testing is the main method: same input into upstream and into
  ours, diff the output. Correctness means matching upstream, including its
  tolerance for typos and unknown keys in real unit files.
- Verify behavior against upstream's source in this tree and a running
  systemd. Never rely on memory for how systemd behaves. Name the upstream
  file and function a port follows.
- The oracle must be systemd 263. Older versions differ in ways the tests
  catch (255 accepts `\x00` in `systemd-escape --unescape`).
- Licence: LGPL-2.1-or-later.
- Dependencies: keep them few. Every crate that ends up in PID 1 has to be
  audited and packaged by distros. `rustix` and `zbus` are acceptable; justify
  anything else.
- `unsafe`: only in the edge modules: `crates/sd-oxide-ffi/src/cmem.rs`
  (C callers of the swapped functions), and in `crates/libsystemd`
  `src/cabi.rs` (C callers of the library) and `src/sys.rs` (calls into the
  C library, declared by hand). Every other crate and every test file
  starts with `#![forbid(unsafe_code)]` (the two crates deny it, and those
  modules alone allow it). There, each
  unsafe operation sits in a safe function whose types and checks make a
  wrong call impossible, each `unsafe` block has a `// SAFETY:` comment that
  names the invariant, and there is no `pub unsafe fn`. An exported C
  function is a `shim!` with a safe body; no pointer logic is written per
  function. A new primitive with an `external_body` contract gets a
  `trusted` row in `docs/properties/cmem.md`, `cabi.md` or `sys.md`. A new
  system call gets one safe wrapper in `sys.rs`, whose argument types leave
  no pointer or length to the caller.
- Manager code must not panic. Return errors, log, and carry on. The workspace
  lints deny `unwrap`, `expect` and `panic!` outside tests.

## Bugs that stay private

This repository is public, and what is pushed stays readable even after it is
removed. A bug in upstream's code that could be used to do harm is never
written down or hinted at here: memory corruption, a crash or hang that
somebody else can cause, writing or deleting outside the directory a command
was given, gaining privileges or leaving a sandbox, and anything you are not
sure about. That covers code, comments, tests, commit messages, branch names,
pull requests, reviews, issues, `docs/upstream-issues.md` and
`upstream-repro/`. If a model's safety guardrails stop you from checking or
verifying an issue, treat it as one of these, and do not try the stopped step
again in other words.

- When you find one, stop before you push, and tell the person you work for.
- With their yes, record it in the private place Cole gave them, if there is
  one, or else send Cole a private vulnerability report on
  `colsephiroth/sd-oxide`, never on `systemd/systemd`. If GitHub refuses the
  report, they tell Cole outside GitHub; open no issue about it.
- Leave out code or a test that would show it, and say so in the private
  report, not in the pull request.
- If one is already public, report that privately and change nothing.
- `sd-oxide/CONTRIBUTING.md`, "Bugs that stay private", has the details.

## Branches and merging

`sd-oxide` is the main branch and the repository's default. Work is merged
into it as it is completed and tested as far as this environment allows;
there is no long-running work branch.

- One short-lived branch per area (`libsystemd/sd-bus-message`,
  `docs/merge-workflow`), branched from `sd-oxide`, with its own pull request
  into `sd-oxide` on `colsephiroth/sd-oxide`. Open it as a draft, and keep it
  small enough to review.
- The gate, run on the pull request's head commit before it is merged:
  `tools/verus.sh` with no errors, `cargo clippy --all-targets` clean,
  `cargo test --release` passing with every `SD_ORACLE_*` variable set and
  every differential test at 0 differences, `tools/progress.py --check`,
  `tools/readme-status.py --links`,
  `tools/miri.sh`, and, where the change touches swapped code, upstream's
  tests with `-Dsd-oxide=true` against the option off.
  `sd-oxide/tools/gate.sh` runs all of these and prints one table
  (`--quick` leaves out the swapped tests; it builds its own 263 oracles
  into `build-gate/`; `VERUS` and `MIRI_TOOLCHAIN` name the tools).
  `sd-oxide/tools/dev/Dockerfile` is the same environment as an image.
- The pull request's description lists what was tested, with the numbers,
  and what was not. Write both before merging.
- Merge with a merge commit, so branches built on top stay valid. Never
  amend, rebase or force-push anything that was pushed.
- A pull request that cannot pass the gate is not merged: stop and report.
- Nothing is filed, commented on or opened on `systemd/systemd`.

## Tasks and the contributor standard

- `sd-oxide/CONTRIBUTING.md` is the standard every change is held to,
  for people and sessions alike. Keep it and this file in agreement.
- The remaining work and who has each piece is in the GitHub project
  <https://github.com/users/colsephiroth/projects/2> and in the issues of
  `colsephiroth/sd-oxide`, one for each task; `sd-oxide/CONTRIBUTING.md`,
  "Tasks", says how they are used. Before starting a task, check that its
  issue has no assignee, assign it, set it to In progress (label `status:In progress`, in
  place of the `status:` label it has), and name the issue in the
  pull request: `Closes #NUMBER` if it finishes the issue, `Task: #NUMBER` and
  no closing word if part of it is left. Where a task has sub-issues, claim one
  of them and not the task. Do not keep a list of tasks in a file.
- When its pull request leaves draft, set the task to Waiting for review; a
  reviewer who starts sets it to In review.
- `Closes #NUMBER` closes the issue at the merge, and the project sets it to
  Done. After any other merge, narrow the issue to what is left and correct
  its size. Close a task that has sub-issues by hand, once all of them are
  closed and nothing else is left in it. Open issues for follow-up tasks the work
  uncovered; the project adds them as Ready, so set one that waits for
  another task to Blocked.

## Commands

Run from `sd-oxide/`:

- `cargo test`: unit tests plus the differential test against `systemd-escape`.
  Set `SD_ORACLE_ESCAPE` to a 263 binary. The other differential tests run
  when their oracle is named: `SD_ORACLE_EXTRACT`, `SD_ORACLE_CGROUP`,
  `SD_ORACLE_ANALYZE` and `SD_ORACLE_SYSTEMCTL`, `SD_ORACLE_UNIT`,
  `SD_ORACLE_TIME` (see
  `docs/testing.md`). The typed
  settings test (`settings_differential`) needs `SD_ORACLE_ANALYZE`,
  `SD_ORACLE_SYSTEMCTL` and `SD_ORACLE_UNIT` together,
  and for its corpus half the unit file corpus, `sd-oxide/corpus` unless
  `SD_CORPUS` names another. The unit file state test
  (`install_differential`) needs `SD_ORACLE_SYSTEMCTL` alone.
  `SD_ORACLE_TIME` runs `time_differential`
  and `tz_differential`, which build that oracle themselves from the build
  in `SD_ORACLE_LIBSYSTEMD` where it is unset. The second compares local
  time with the oracle's C library, glibc 2.39, which is the reference for
  `mktime()` and `localtime_r()` (`sd_verified::tz`).
- `cargo clippy --all-targets`: must be clean.
- `tools/verus.sh`: checks the proofs in the `verus!` blocks, crate by
  crate: all of `sd-verified` (shared primitives; general helpers on bytes
  and numbers go there, not into `sd-unit-file`), then `sd-unit-file`
  (`escape.rs`, `path.rs`, `resolve.rs`, `specifier.rs`, `env_file.rs`,
  `name.rs`, `words.rs`, `lexer.rs`, `siphash.rs`, `parse.rs`,
  `percent.rs`, `context.rs`, `env.rs`, `cpu_set.rs`, `command.rs`,
  `cgroup.rs`, `condition.rs`, `install_rules.rs`, `dropin.rs`,
  `calendar.rs`, `timestamp.rs`). Must pass when that code changes.
  Then `sd-oxide-ffi` (`cmem.rs` and the verified ends of the shims).
  `VERUS` names the `verus` binary; see `docs/verified-code.md` for the version.
  Then `libsystemd` (`daemon.rs`, `login.rs`, `paths.rs`, `journal_send.rs`,
  the verified ends of `cabi.rs`).
- `tools/miri.sh`: the tests of `sd-oxide-ffi` and `tests/cabi.rs` of
  `libsystemd` under Miri with its leak checker. Must pass when `cmem.rs`,
  `cabi.rs` or a shim changes. It needs a nightly toolchain; the head of
  the script says where it looks. It cannot run `sys.rs`.
- `tools/build-libsystemd.sh`: builds the Rust `libsystemd.so.0` into
  `target/libsystemd/`; it fails unless the exported symbols are those of
  `tools/libsystemd-symbols.sh --public`.
  `tools/check-libsystemd-abi.sh BUILD/libsystemd.so.0` compares SONAME,
  symbol versions and version nodes with a real 263 library.
  `SD_ORACLE_LIBSYSTEMD=BUILD` (a build of this tree without
  `-Dsd-oxide=true`) makes `cargo test` run `id128_differential` and
  `daemon_differential` against it, and `tools/stats.sh` record them.
  `tools/libsystemd-programs.py REF_BUILD SWAPPED_BUILD` runs real programs
  on both.
- `tools/oracle/build-unit-oracle.sh BUILD_DIR`: builds
  `sd-oxide-unit-oracle`, a 263 manager in test mode that expands specifiers,
  dumps units and serves `systemctl show` on request, for `SD_ORACLE_UNIT`.
  It relinks two libraries of BUILD_DIR with ninja unless
  `SD_ORACLE_NO_NINJA=1`.
- `tools/convert-load-fragment-table.py BUILD_DIR/src/core/load-fragment-gperf.gperf
  > crates/sd-unit-file/src/settings_table.rs`: regenerates the table of
  settings. Do not run `cargo fmt`; the tree is not formatted with it.
- `tools/convert-builtin-units.py BUILD_DIR/src/core/builtin-units.inc
  > crates/sd-unit-file/src/builtin_units.rs`: regenerates the unit files
  the system manager carries (`builtin_units` in `load-fragment.c`).
- `tools/progress.py --check`: must pass. A Rust item that ports an upstream
  function carries a `// port: FILE FUNCTION` annotation (with `partial` or
  `tested=TEST` where that holds); after adding or changing one, run
  `tools/progress.py --write` and commit `port-map.tsv`. A property proved
  in `verus!` that stands apart from the code goes into
  `docs/properties/<module>.md` (module names are unique across the crates). `docs/progress.md` has the rules.
  When you have read a property and its specification against the C and its
  source, record it with `tools/progress.py --inspected MODULE ROW...` and
  commit that yourself, with the `Co-Authored-By` line that names your model;
  never for proofs that merely pass, and never on another's behalf
  (`docs/properties/README.md`, "Inspections").
  `--write` also regenerates `port-map-libsystemd.tsv`, the map of the
  second scope (the public library `libsystemd.so.0`; its file list is
  `tools/libsystemd-public-scope.txt`, recomputed with
  `tools/progress.py --public-libsystemd-scope BUILD`), and `--api` lists
  the library's exported symbols with their status.
- The swap: `meson setup build-oxide -Dsd-oxide=true -Dtests=true`, then
  `ninja -C build-oxide` and `meson test -C build-oxide --no-rebuild`, next
  to the same in a tree without the option; `SD_SWAP_BUILD_ON` and
  `SD_SWAP_BUILD_OFF` make `tools/stats.sh` record both. Use build
  directories of their own. Never reconfigure or rebuild the one that holds
  the 263 oracles. A function is swapped by a `shim!` in `sd-oxide-ffi` or
  `libsystemd` plus an `#ifndef SD_OXIDE` guard around its C definition; `tools/progress.py
  --check` fails unless the two sets agree.
- `tools/stats.sh`: appends this run's numbers to `stats/history.jsonl` and
  regenerates the "Status" block and the graph of `sd-oxide/README.md`
  (`tools/readme-status.py --write`). Only on what `sd-oxide` holds, never
  in a pull request that changes code: after merging one or a batch, run
  `tools/stats.sh --counts` (seconds, needs no tools) on a branch from
  `sd-oxide` and open a pull request with the result. The totals of the
  tests and of Verus come from the gate workflow's run on `sd-oxide` once it
  has finished, with `tools/stats.sh --from-gate`
  (`sd-oxide/docs/progress.md`, "Keeping the numbers current").
