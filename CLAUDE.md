# sd-oxide

This branch holds sd-oxide, an independent reimplementation of the systemd
service manager in Rust. It is not an upstream effort and nothing here is sent
to systemd/systemd. The work lives in `sd-oxide/`. Everything else in the tree
is upstream systemd at v263, kept unchanged as the read-only reference.

`AGENTS.md` is upstream's guidance for patches to upstream's C code. It does
not apply to work in `sd-oxide/`. Do not edit files outside `sd-oxide/` other
than this one, with one exception: the build option `-Dsd-oxide=true`, which
links the Rust of `sd-oxide/crates/sd-oxide-ffi` in place of C functions. For
it, and only as far as it needs, `meson_options.txt`, `meson.build` files and
`#ifndef SD_OXIDE` guards around swapped C functions may change. Keep those
changes minimal, never change what the build does with the option off, and
list every changed upstream file in `sd-oxide/README.md` ("Swapping C for
Rust").

## Scope

- Replace the service manager only: `systemd` (PID 1 and `--user`),
  `systemctl`, `systemd-run`, `systemd-analyze`.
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
- `unsafe`: only in `crates/sd-oxide-ffi/src/cmem.rs`, the edge to C. Every
  other crate and every test file starts with `#![forbid(unsafe_code)]`
  (`sd-oxide-ffi` denies it, and `cmem.rs` alone allows it). There, each
  unsafe operation sits in a safe function whose types and checks make a
  wrong call impossible, each `unsafe` block has a `// SAFETY:` comment that
  names the invariant, and there is no `pub unsafe fn`. An exported C
  function is a `shim!` with a safe body; no pointer logic is written per
  function. A new primitive with an `external_body` contract gets a
  `trusted` row in `docs/properties/cmem.md`.
- Manager code must not panic. Return errors, log, and carry on. The workspace
  lints deny `unwrap`, `expect` and `panic!` outside tests.

## Commands

Run from `sd-oxide/`:

- `cargo test`: unit tests plus the differential test against `systemd-escape`.
  Set `SD_ORACLE_ESCAPE` to a 263 binary. The other differential tests run
  when their oracle is named: `SD_ORACLE_EXTRACT`, `SD_ORACLE_ANALYZE` and
  `SD_ORACLE_SYSTEMCTL`, `SD_ORACLE_UNIT` (see the README). The typed
  settings test (`settings_differential`) needs the last three together,
  and `SD_CORPUS` for its corpus half.
- `cargo clippy --all-targets`: must be clean.
- `tools/verus.sh`: checks the proofs in the `verus!` blocks, crate by
  crate: all of `sd-verified` (shared primitives; general helpers on bytes
  and numbers go there, not into `sd-unit-file`), then `sd-unit-file`
  (`escape.rs`, `path.rs`, `resolve.rs`, `specifier.rs`, `env_file.rs`,
  `name.rs`, `words.rs`, `lexer.rs`, `siphash.rs`, `parse.rs`,
  `command.rs`). Must pass when that code changes.
  Then `sd-oxide-ffi` (`cmem.rs` and the verified ends of the shims).
  `VERUS` names the `verus` binary; see the README for the version.
- `tools/miri.sh`: the tests of `sd-oxide-ffi` under Miri with its leak
  checker. Must pass when `cmem.rs` or a shim changes. It needs a nightly
  toolchain; the head of the script says where it looks.
- `tools/oracle/build-unit-oracle.sh BUILD_DIR`: builds
  `sd-oxide-unit-oracle`, a 263 manager in test mode that expands specifiers,
  dumps units and serves `systemctl show` on request, for `SD_ORACLE_UNIT`.
  It relinks two libraries of BUILD_DIR with ninja unless
  `SD_ORACLE_NO_NINJA=1`.
- `tools/convert-load-fragment-table.py BUILD_DIR/src/core/load-fragment-gperf.gperf
  > crates/sd-unit-file/src/settings_table.rs`: regenerates the table of
  settings. Do not run `cargo fmt`; the tree is not formatted with it.
- `tools/progress.py --check`: must pass. A Rust item that ports an upstream
  function carries a `// port: FILE FUNCTION` annotation (with `partial` or
  `tested=TEST` where that holds); after adding or changing one, run
  `tools/progress.py --write` and commit `port-map.tsv`. A property proved
  in `verus!` that stands apart from the code goes into
  `docs/properties/<module>.md` (module names are unique across the crates). The README section "Progress numbers" has the rules.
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
  the 263 oracles. A function is swapped by a `shim!` in `sd-oxide-ffi` plus
  an `#ifndef SD_OXIDE` guard around its C definition; `tools/progress.py
  --check` fails unless the two sets agree.
- `tools/stats.sh`: appends this run's numbers to `stats/history.jsonl`. Run it
  when a change affects results, and commit the new lines with the change.
