# Layout

Paths are relative to `sd-oxide/`.

- `crates/sd-verified`: verified primitives that the other crates share,
  and nothing about unit files: byte strings (`bytes.rs`: compare, copy,
  append, search), ASCII classes, case and stripping (`ascii.rs`), hex
  digits (`hex.rs`), `strtoull()` (`num.rs`), UTF-8 (`utf8.rs`), UTC
  broken-down time, `timegm()` and `gmtime()` with the days-from-civil
  arithmetic proved to round-trip (`civil.rs`), local time: the
  reader of TZif files, the `TZ` string and its rules, `localtime_r()`
  and `mktime()` with the state it keeps between calls, ported from
  glibc 2.39, the C library of the oracle (`tz.rs`, follows glibc's
  `time/tzfile.c`, `tzset.c`, `offtime.c` and `mktime.c`),
  glibc's `fnmatch()` for the "C" locale (`fnmatch.rs`, follows glibc
  2.39 `posix/fnmatch_loop.c`) and the order of version strings
  (`vercmp.rs`, follows `strverscmp_improved()` of
  `src/fundamental/string-util.c`); and
  for the public library SHA-256 (`sha256.rs`, follows
  `src/fundamental/sha256.c`), HMAC-SHA256 (`hmac.rs`, follows
  `src/basic/hmac.c`), the pure part of sd-id128 (`id128.rs`) and the
  parser and formatter of JSON text (`json.rs`, follows
  `src/libsystemd/sd-json/sd-json.c`), which finds a name that comes twice
  by sorting (`byte_order.rs`); and of
  D-Bus the signatures and type codes (`bus_signature.rs`, follows
  `src/libsystemd/sd-bus/bus-signature.c` and `bus-type.c`), the names
  (`bus_names.rs`, the validators of `bus-internal.c`) and reading and
  writing aligned values, strings and signatures in a block of bytes
  (`bus_wire.rs`, the `message_peek_*()` and `validate_*()` of
  `bus-message.c`). Each is written in `verus!` and proved once; each
  header says what is proved.
- `crates/sd-unit-file`: library for the unit file syntax layer. Lexer
  (`lexer.rs`, follows `src/shared/conf-parser.c`), unit names: validation,
  templates and instances, names from paths, mangling, slices (`name.rs`,
  follows `src/basic/unit-name.c`), their escaping and unescaping
  (`escape.rs`, verified with Verus, see [`verified-code.md`](verified-code.md)), unit types (`unit_type.rs`,
  follows `src/basic/unit-def.c`), splitting values into words (`words.rs`,
  follows `src/basic/extract-word.c`), merged view (`unit.rs`). Finding
  unit files: the search path of the system and user managers, the map from
  names to unit files with aliases and template fallback, drop-ins in
  the order they apply, and the entries of `.wants`, `.requires` and
  `.upholds` directories (`resolve.rs` for the decisions, verified with Verus;
  `lookup.rs` for the file system access around them; follows
  `src/libsystemd/sd-path/path-lookup.c`, `src/shared/unit-file.c`,
  `src/shared/dropin.c` and `src/basic/conf-files.c`). Writing a drop-in:
  its path, the escaping of the setting in it, and the file written so
  that a reader never sees a part of it (`dropin.rs`, verified with Verus
  but for the file system calls; follows `src/shared/dropin.c`,
  `src/core/unit.c` and `src/basic/escape.c`). Specifier
  expansion, `%n`, `%i`, `%h` and the rest, for unit settings, unit names,
  `[Install]` and the generic table (`specifier.rs`, verified with Verus;
  `facts.rs` for reading what the host, the user and the manager look like;
  follows `src/shared/specifier.c`, `src/core/unit-printf.c` and
  `src/shared/install-printf.c`), with the parser for os-release style
  files that needs (`env_file.rs`, follows `src/basic/env-file.c`). Typed
  settings: what the manager makes of `[Unit]`, `[Install]`, `[Service]`
  and `[Slice]` (`settings.rs` for loading a unit with its drop-ins and
  dependency directories and for each `config_parse_*()` function, with
  upstream's table of keys converted to `settings_table.rs`, and the 20 unit
  files the system manager carries for when none is on disk to
  `builtin_units.rs`; `parse.rs` for booleans, numbers, time spans, sizes
  and prefixes, `percent.rs` for percentages, `context.rs` for the values of
  the execution and control group context (weights, quotas, secure bits,
  coredump filters, syslog priorities, scheduling, log namespaces),
  `cpu_set.rs` for sets of CPUs, `env.rs` for the names of environment
  variables and the lists made of them, and `command.rs` for `ExecStart=`
  command lines, all verified with Verus; follows `src/core/load-fragment.c`,
  `src/shared/conf-parser.c`, `src/core/unit.c`, `src/core/service.c` and
  `src/core/slice.c`).
  The header of `settings.rs` says which keys are read and which are not.
  Control group paths: escaping of names, the path of a slice, and the
  unit, slice, session and owner a path belongs to (`cgroup.rs`, verified
  with Verus; follows the string functions of `src/basic/cgroup-util.c`;
  nothing in it reads the cgroup tree).
  The state of a unit file, what `systemctl is-enabled` prints
  (`install.rs` for finding the unit file, reading `[Install]` and looking
  for the symlinks that enable it, `install_rules.rs`, verified with
  Verus, for what they add up to; follows `src/shared/install.c`; system
  and `--global` scope). Of what changes the file system, `mask`, `unmask`,
  `link`, `disable`, `enable`, `reenable`, `add-wants`, `add-requires`,
  `set-default` and `revert` are there, with the list of changes
  `systemctl` reports, and `get-default`. `rm_rf.rs` is the removal of a
  directory that `revert` needs (`src/shared/rm-rf.c`).
  Conditions and asserts: testing `Condition…=` and `Assert…=` (`condition.rs`,
  follows `src/shared/condition.c`; the operators, the comparisons and
  what a list of results comes to are verified with Verus). 19 of the 37
  types are tested, the ones that read only files, the environment and
  the user database; the header says which, and where the reading
  differs from upstream's. The others report that they are not ported.
  Calendar expressions, the values of `OnCalendar=`: parsing,
  normalisation, printing and the next elapse, in UTC, in local time or
  in the zone the expression names (`calendar.rs`, verified with Verus;
  follows `src/shared/calendarspec.c`). Time spans
  and timestamps as text: `format_timespan()`, `format_timestamp_style()`,
  the relative form and `parse_timestamp()`, with the conversions of
  glibc's `strptime()` that upstream relies on written out
  (`timestamp.rs`, in `verus!`; follows `src/basic/time-util.c`), in
  local time as well. `localtime.rs` is what stands in for the C
  library's time zone state: `Clock`, which reads `TZ`, `TZDIR` and the
  zone's file the way glibc's `tzset()` does, and hands the state to
  `sd_verified::tz`. The verified code calls it wherever upstream calls
  the C library, so a changed `/etc/localtime` is seen at the same call.
  Where glibc's own behaviour is undefined (a year after 5 879 000, some
  damaged zone files) the functions answer `Unsupported`.
  Dependencies: `sd-verified`, and `vstd`, which erases the Verus
  annotations in a plain build.
- `crates/sd-oxide-ffi`: the C interface: finished ports exported under
  upstream's names and prototypes, as a static library that systemd's own
  build can link in place of the C functions (`unit_name.rs` for
  `src/basic/unit-name.c`, `extract_word.rs` for
  `src/basic/extract-word.c`). `cmem.rs` is its only module with
  `unsafe` code; see [`c-interface.md`](c-interface.md).
- `crates/libsystemd`: the start of a replacement for the public library
  `libsystemd.so.0`: sd-daemon, sd-id128, sd-login, sd-path, the sending
  functions of sd-journal and the first four functions of sd-bus, under
  upstream's names, prototypes and symbol versions.
  `daemon.rs` has the decisions, in `verus!`; `sd_daemon.rs`,
  `sd_id128.rs` and `sd_bus.rs` the exported functions; `bus_message.rs`
  is the parser and reader of D-Bus messages, in `verus!`, not exported
  to C yet; `device.rs` (in `verus!`) and `sd_device.rs` are the start of
  sd-device, a device from its path under `/sys`, from a device number,
  from a subsystem and name, or from a device id, not exported either;
  `login.rs` (decisions, in `verus!`) and `sd_login.rs` are the sd-login
  functions, exported at the end of `sd_login.rs`;
  `journal_send.rs` (the message, in `verus!`) and `sd_journal_send.rs`
  are the sending functions of sd-journal;
  `paths.rs` (tables, and decisions in `verus!`) and `sd_path.rs` are
  sd-path;
  `cabi.rs` and `sys.rs` are the two modules with `unsafe`, towards the C
  caller and towards the C library; `variadic.c` has the nine
  printf-style functions. See [`libsystemd.md`](libsystemd.md).
- `crates/sd-unit`: CLI. `sd-unit show FILE`, `sd-unit lex FILE...`,
  `sd-unit escape [-p] [-u] STRING...`, `sd-unit name NAME...`,
  `sd-unit unit-paths`, `sd-unit unit-files`, `sd-unit resolve NAME...`
  `sd-unit printf UNIT STRING...` and `sd-unit settings UNIT...` (the
  loaded unit as `Key=value` lines, the way `systemctl show` prints them),
  each with `[--user|--global] [--root DIR]`; `sd-unit condition LINE...`,
  the stand-in for `systemd-analyze condition`; and `sd-unit calendar
  [--base-time USEC] [--iterations N] SPEC...` (normalized form and next
  elapses, in the time zone of `TZ`).
- `tools/oracle/`: small C programs linked against a v263 build.
  `extract-word-oracle.c` runs upstream's `extract_first_word()` for the
  word splitting differential test; `build-extract-word-oracle.sh BUILD_DIR`
  builds it. `cgroup-oracle.c` does the same for the string functions of
  `src/basic/cgroup-util.c`, built by `build-cgroup-oracle.sh BUILD_DIR`.
  `time-oracle.c` runs upstream's functions for time spans and
  timestamps, and the C library's `localtime_r()`, `gmtime_r()`,
  `mktime()` and `timegm()`, all in the time zone of its `TZ`, which a
  line of input can change (`build-time-oracle.sh BUILD_DIR`).
  `unit-oracle.c` is a v263 manager in test mode, as the system
  or the user manager, that takes commands on stdin: make or load a unit,
  expand a string for it (`unit_full_printf()`, `unit_name_printf()`,
  `install_name_printf()`, `specifier_printf()`), dump it (`unit_dump()`),
  list its dependencies and conditions, and serve the manager's private
  D-Bus socket, so that 263's `systemctl show` can read the properties of
  the units it loaded.
  It needs neither root nor a booted systemd; `build-unit-oracle.sh
  BUILD_DIR` builds it. The file's header has the protocol.
  `libsystemd-driver.c` calls the functions of sd-daemon and sd-id128 and
  the sending ones of sd-journal as told on stdin, with whichever `libsystemd.so.0` the dynamic linker
  finds, for the differential tests of the library;
  `login-oracle.c` calls the sd-login functions of v263's or the Rust
  `libsystemd.so.0` with `/run/systemd` and `/proc` redirected to a
  directory of the test (`build-login-oracle.sh BUILD_DIR OUTPUT`);
  `path-oracle.c` calls the two sd-path functions of either library
  after setting the environment, the user and the working directory it
  is told (`build-path-oracle.sh BUILD_DIR OUTPUT`);
  `libsystemd-example.c` is a small socket-activated service for
  `tools/libsystemd-programs.py`. `device-oracle.c` calls sd-device of
  the reference build on a directory that stands for `/sys`
  (`build-device-oracle.sh`).
- `tools/build-libsystemd.sh`, `tools/check-libsystemd-abi.sh`,
  `tools/libsystemd-programs.py`: build the Rust `libsystemd.so.0`,
  compare its ELF interface with upstream's, and run real programs on
  both.
- `tools/convert-extract-word-test.py`: turns upstream's
  `src/test/test-extract-word.c` into `tests/extract_word_upstream.rs`.
- `tools/convert-load-fragment-table.py`: turns the build's
  `src/core/load-fragment-gperf.gperf` into `settings_table.rs`.
- `tools/convert-builtin-units.py`: turns the build's
  `src/core/builtin-units.inc` into `builtin_units.rs`.
- `docs/upstream-issues.md`: things in upstream that look like bugs, for
  Cole to verify before anything is reported.
- `corpus/`: real unit files from distributions, stored by hash, with where
  each came from; `tools/corpus/` has the scripts that collected them.
- `upstream-repro/`: a reproducer script per entry of that list, run
  against v263 and upstream main, with transcripts; see its README.
- `tools/gate.sh`: runs the whole gate of
  [`CONTRIBUTING.md`](../CONTRIBUTING.md) and prints one table.
- `tools/dev/Dockerfile`: an image with every tool the gate needs at
  pinned versions; see "The development container" in `CONTRIBUTING.md`.
- `tools/verus.sh`: checks the Verus proofs.
- `models/`: TLA+ design models, one directory each (so far `job-merge`,
  how two jobs for one unit merge), and `tools/check-models.py`, which
  runs TLC on them and compares the model's functions with the C code
  through `tools/oracle/job-type-oracle.c`; see
  [`design-models.md`](design-models.md).
- `tools/stats.sh`: runs the differential tests, the lexer and the unit name
  comparison over each corpus, and appends the numbers to
  `stats/history.jsonl`, then refreshes the
  "Status" figures and graph of `README.md` (`tools/readme-status.py`,
  `tools/progress_graph.py`). When to run it is in
  [`progress.md`](progress.md).
