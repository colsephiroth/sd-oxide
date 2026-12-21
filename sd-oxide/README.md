# sd-oxide

An independent, piece-by-piece reimplementation of the systemd service manager
in Rust. Placeholder name. This is not an upstream effort.

The branch this lives on is based on the upstream `v263` tag, which is the
compatibility reference. Everything outside `sd-oxide/` is upstream's tree
and serves as read-only reference: source, tests and fuzz corpora. It is
unchanged except for the files listed under "Swapping C for Rust" below,
which carry its build option.

## Contributing

The standard for every change, and the gate a pull request has to pass, is
in [`CONTRIBUTING.md`](CONTRIBUTING.md). Work open to be claimed is listed
in [`docs/tasks.md`](docs/tasks.md).

## Layout

- `crates/sd-verified`: verified primitives that the other crates share,
  and nothing about unit files: byte strings (`bytes.rs`: compare, copy,
  append, search), ASCII classes, case and stripping (`ascii.rs`), hex
  digits (`hex.rs`), `strtoull()` (`num.rs`), UTF-8 (`utf8.rs`), UTC
  broken-down time, `timegm()` and `gmtime()` with the days-from-civil
  arithmetic proved to round-trip (`civil.rs`), and local time: the
  reader of TZif files, the `TZ` string and its rules, `localtime_r()`
  and `mktime()` with the state it keeps between calls, ported from
  glibc 2.39, the C library of the oracle (`tz.rs`, follows glibc's
  `time/tzfile.c`, `tzset.c`, `offtime.c` and `mktime.c`); and
  for the public library SHA-256 (`sha256.rs`, follows
  `src/fundamental/sha256.c`), HMAC-SHA256 (`hmac.rs`, follows
  `src/basic/hmac.c`) and the pure part of sd-id128 (`id128.rs`); and of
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
  (`escape.rs`, verified with Verus, see below), unit types (`unit_type.rs`,
  follows `src/basic/unit-def.c`), splitting values into words (`words.rs`,
  follows `src/basic/extract-word.c`), merged view (`unit.rs`). Finding
  unit files: the search path of the system and user managers, the map from
  names to unit files with aliases and template fallback, and drop-ins in
  the order they apply (`resolve.rs` for the decisions, verified with Verus;
  `lookup.rs` for the file system access around them; follows
  `src/libsystemd/sd-path/path-lookup.c`, `src/shared/unit-file.c`,
  `src/shared/dropin.c` and `src/basic/conf-files.c`). Specifier
  expansion, `%n`, `%i`, `%h` and the rest, for unit settings, unit names,
  `[Install]` and the generic table (`specifier.rs`, verified with Verus;
  `facts.rs` for reading what the host, the user and the manager look like;
  follows `src/shared/specifier.c`, `src/core/unit-printf.c` and
  `src/shared/install-printf.c`), with the parser for os-release style
  files that needs (`env_file.rs`, follows `src/basic/env-file.c`). Typed
  settings: what the manager makes of `[Unit]`, `[Install]` and `[Service]`
  (`settings.rs` for loading a unit with its drop-ins and for each
  `config_parse_*()` function, with upstream's table of keys converted to
  `settings_table.rs`; `parse.rs` for booleans, numbers, time spans, sizes
  and prefixes, and `command.rs` for `ExecStart=` command lines, both
  verified with Verus; follows `src/core/load-fragment.c`,
  `src/shared/conf-parser.c`, `src/core/unit.c` and `src/core/service.c`).
  The header of `settings.rs` says which keys are read and which are not.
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
  `sd_verified::tz`. Not followed: a `TZ` string that names daylight
  saving time without its rules, which glibc completes from the file
  `posixrules` anew on every call; the functions answer `Unsupported`
  for it.
  Dependencies: `sd-verified`, and `vstd`, which erases the Verus
  annotations in a plain build.
- `crates/sd-oxide-ffi`: the C interface: finished ports exported under
  upstream's names and prototypes, as a static library that systemd's own
  build can link in place of the C functions (`unit_name.rs` for
  `src/basic/unit-name.c`, `extract_word.rs` for
  `src/basic/extract-word.c`). `cmem.rs` is its only module with
  `unsafe` code; see "The C interface" below.
- `crates/libsystemd`: the start of a replacement for the public library
  `libsystemd.so.0`: sd-daemon, sd-id128 and the first four functions
  of sd-bus, under upstream's names, prototypes and symbol versions.
  `daemon.rs` has the decisions, in `verus!`; `sd_daemon.rs`,
  `sd_id128.rs` and `sd_bus.rs` the exported functions;
  `cabi.rs` and `sys.rs` are the two modules with `unsafe`, towards the C
  caller and towards the C library; `variadic.c` has the three
  printf-style functions. See "The public library" below.
- `crates/sd-unit`: CLI. `sd-unit show FILE`, `sd-unit lex FILE...`,
  `sd-unit escape [-p] [-u] STRING...`, `sd-unit name NAME...`,
  `sd-unit unit-paths`, `sd-unit unit-files`, `sd-unit resolve NAME...`
  `sd-unit printf UNIT STRING...` and `sd-unit settings UNIT...` (the
  loaded unit as `Key=value` lines, the way `systemctl show` prints them),
  each with `[--user|--global] [--root DIR]`; and `sd-unit calendar
  [--base-time USEC] [--iterations N] SPEC...` (normalized form and next
  elapses, in the time zone of `TZ`).
- `tools/oracle/`: small C programs linked against a v263 build.
  `extract-word-oracle.c` runs upstream's `extract_first_word()` for the
  word splitting differential test; `build-extract-word-oracle.sh BUILD_DIR`
  builds it. `time-oracle.c` runs upstream's functions for time spans and
  timestamps, and the C library's `localtime_r()`, `gmtime_r()`,
  `mktime()` and `timegm()`, all in the time zone of its `TZ`, which a
  line of input can change (`build-time-oracle.sh BUILD_DIR`). `unit-oracle.c` is a v263 manager in test mode, as the system
  or the user manager, that takes commands on stdin: make or load a unit,
  expand a string for it (`unit_full_printf()`, `unit_name_printf()`,
  `install_name_printf()`, `specifier_printf()`), dump it (`unit_dump()`),
  list its dependencies and conditions, and serve the manager's private
  D-Bus socket, so that 263's `systemctl show` can read the properties of
  the units it loaded.
  It needs neither root nor a booted systemd; `build-unit-oracle.sh
  BUILD_DIR` builds it. The file's header has the protocol.
  `libsystemd-driver.c` calls the functions of sd-daemon and sd-id128 as
  told on stdin, with whichever `libsystemd.so.0` the dynamic linker
  finds, for the differential tests of the library;
  `libsystemd-example.c` is a small socket-activated service for
  `tools/libsystemd-programs.py`.
- `tools/build-libsystemd.sh`, `tools/check-libsystemd-abi.sh`,
  `tools/libsystemd-programs.py`: build the Rust `libsystemd.so.0`,
  compare its ELF interface with upstream's, and run real programs on
  both.
- `tools/convert-extract-word-test.py`: turns upstream's
  `src/test/test-extract-word.c` into `tests/extract_word_upstream.rs`.
- `tools/convert-load-fragment-table.py`: turns the build's
  `src/core/load-fragment-gperf.gperf` into `settings_table.rs`.
- `docs/upstream-issues.md`: things in upstream that look like bugs, for
  Cole to verify before anything is reported.
- `corpus/`: real unit files from distributions, stored by hash, with where
  each came from; `tools/corpus/` has the scripts that collected them.
- `upstream-repro/`: a reproducer script per entry of that list, run
  against v263 and upstream main, with transcripts; see its README.
- `tools/verus.sh`: checks the Verus proofs.
- `tools/stats.sh`: runs the differential tests, the lexer and the unit name
  comparison over each corpus, and appends the numbers to
  `stats/history.jsonl`.

## Testing against upstream

    cargo test                                  # uses systemd-escape from $PATH
    SD_ORACLE_ESCAPE=/path/to/systemd-escape cargo test
    SD_ORACLE_SKIP=1 cargo test                 # no systemd on this machine
    SD_ORACLE_NAMES=names.txt cargo test --test name_differential
                                                # also compare a list of unit names
    SD_ORACLE_EXTRACT=build/sd-oxide-extract-word-oracle cargo test --test words_differential
    SD_ORACLE_ANALYZE=build/systemd-analyze SD_ORACLE_SYSTEMCTL=build/systemctl \
        cargo test --test resolve_differential
    SD_ORACLE_ANALYZE=build/systemd-analyze cargo test --test calendar_differential
                                                # systemd-analyze calendar, under 21 values of TZ
    SD_ORACLE_TIME=build/sd-oxide-time-oracle cargo test --test time_differential
                                                # time spans and timestamps, under 12 values of TZ
    SD_ORACLE_TIME=build/sd-oxide-time-oracle cargo test --test tz_differential
                                                # localtime_r(), mktime() and the like against
                                                # glibc, in sequences of calls: the zones of
                                                # /usr/share/zoneinfo, TZ strings, generated
                                                # and damaged zone files
    SD_ORACLE_UNIT=build/sd-oxide-unit-oracle cargo test --test specifier_differential
                                                # SD_CORPUS=/path names another corpus
    SD_ORACLE_UNIT=build/sd-oxide-unit-oracle SD_ORACLE_ANALYZE=build/systemd-analyze \
        SD_ORACLE_SYSTEMCTL=build/systemctl cargo test --test settings_differential
                                                # needs all three
    tools/stats.sh && tools/stats.sh --show

The corpus of real unit files is `corpus/` (see its README); the corpus
halves of the specifier and settings tests and `tools/stats.sh` use it
unless `SD_CORPUS` names another directory of the same layout.

The settings test loads units into the oracle's manager, as the system and
as the user manager, and compares what 263's `systemctl show` prints for
them over the manager's private socket, the dependencies and conditions the
manager holds, and the file and line of every complaint of `systemd-analyze
verify`, for generated units and for every unit of the corpus. It also
plants eight kinds of bugs in our result and expects each to be noticed.

The oracle should be systemd 263. Older versions differ: 255 accepts `\x00`
in `systemd-escape --unescape`, for example. To build 263 oracles from this
tree:

    meson setup build -Dmode=release -Dtests=false
    ninja -C build systemd-escape systemd-analyze systemctl
    sd-oxide/tools/oracle/build-extract-word-oracle.sh build
    sd-oxide/tools/oracle/build-time-oracle.sh build
    sd-oxide/tools/oracle/build-unit-oracle.sh build

## Verified code

`escape.rs` and the path functions it needs in `path.rs` are written inside
`verus!` and checked by [Verus](https://github.com/verus-lang/verus): no
panics, `unescape(escape(x)) == x`, and the character set of escaped names.
The top of `escape.rs` lists exactly what is proved.

`resolve.rs` is written the same way: the search path without duplicates,
unit names, the name map with alias following and template fallback, drop-in
name expansion and the merge of drop-in directories each match a written
specification, and nothing panics. Its header lists what is proved and what
is only compared with upstream by the differential test. The file system
access in `lookup.rs`, which includes following symlinks below a root
directory, is not verified.

`specifier.rs` is written the same way: expansion matches a written
specification of `specifier_printf()` (what `%%`, a known, an unknown and a
trailing `%` do, and when the length limit strikes), each table has exactly
its specifiers, the system and the user manager differ where the
specification says, the name specifiers are the pieces of the unit name the
specification names, and expanding an escaped string gives it back. The
facts about the host, the user and the manager are inputs to all of that;
`facts.rs`, which reads them, is not verified. `env_file.rs` is only proved
not to panic.

`name.rs`, `words.rs` and `lexer.rs` have their logic in `verus!` on byte
slices, under thin `&str` wrappers that are not verified. Proved, besides no
panics: unit name validation is equivalent to a written grammar, and the
name operations match their specifications; word extraction matches a
specification that covers every flag, and splitting is repeated extraction;
reading, stripping and joining lines, and the UTF-8 and "safe string"
checks, match theirs. Each header lists what is proved and what is not: the
lexer's driver loop, names built from paths and `siphash.rs` are proved not
to panic and no more.

`parse.rs` holds the parsers for single values: `parse_boolean()`,
`strtoull()`, `parse_time()` and `parse_size()` match written
specifications (a size's fraction, which upstream computes in floating
point, is left open), and so do the prefixes of command lines and
conditions. `command.rs`, the loop that splits an `ExecStart=` line into
commands, is proved not to panic; what it returns is compared with 263.
`settings.rs`, which applies them key by key, is plain Rust and only
compared.

`calendar.rs` is in `verus!` except for the look at the time zone database.
Proved: no panics and no overflow anywhere, the search for the next elapse
included; a normalized chain is sorted and holds the values that were
given; the validity check is equivalent to a written specification, which
includes upstream's way of counting a list of days from the end of the
month (entry 30 of `docs/upstream-issues.md`). That the printed form
parses back to the same expression, and that the next elapse is the
earliest matching time, are compared with 263 and not proved;
`docs/properties/calendar.md` lists both kinds. `civil.rs` proves that
the day count and the civil date are inverses of each other and that
`timegm()` of a normal time is the count of its seconds. `tz.rs`, the
port of glibc's time zone code, is proved not to panic and to end, for
any bytes of a zone file and any `TZ` string; that it answers as glibc
does is compared (`tz_differential`), call sequence by call sequence,
since `mktime()` remembers the offset it found last. Where glibc itself
computes with an overflow or reads over its own arrays, the port stops
and says so (`Tz::unsupported`), and the test ends that sequence.

`timestamp.rs` is in `verus!` and proved not to panic: no index out of
bounds, no overflow, every loop ends. What it returns is compared with 263
(`time_differential`), not proved; `docs/properties/timestamp.md` lists
what is wanted.

`cargo build` does not need Verus: the `vstd` crate's macro drops
specifications and proofs.

To check the proofs, get the Verus release that matches the pinned `vstd`
version (0.2026.12.13.c2ee748; it bundles Z3 and names the Rust toolchain
to install with rustup), then:

    VERUS=/path/to/verus tools/verus.sh

It takes under half a minute. A change to the code inside `verus!` must keep this
passing as well as `cargo test`.

The script checks the crates one after the other, in the order of their
dependencies. This release ships `cargo verus`, but the script uses Verus
directly, which needs no cargo registry for the Verus toolchain: a crate
that others build on is verified with `--export target/verus/NAME.vir
--compile --out-dir target/verus`, which writes its specifications and an
`.rlib`, and a crate that uses it is verified with `--import
NAME=target/verus/NAME.vir --extern NAME=target/verus/libNAME.rlib`. Verus
prints one result line per crate and the script a last line with the sum,
which is the number `tools/progress.py` records.

## The C interface

`crates/sd-oxide-ffi` exports finished ports to C, under the names and
prototypes of v263's headers, so that systemd's own code and tests can run
on them. It builds a static library.

The rule for `unsafe`: it is in the edge modules and nowhere else in the
workspace. Here that is one module, `cmem.rs`; `crates/libsystemd` has
two more, under the same rule ("The public library" below).
`sd-verified`, `sd-unit-file`, `sd-unit` and every test file
carry `#![forbid(unsafe_code)]`; `sd-oxide-ffi` denies it and `cmem.rs`
alone allows it. In `cmem.rs` each unsafe operation is wrapped in a safe
function whose types and run-time checks make it impossible to call
wrongly, each `unsafe` block has a `// SAFETY:` comment naming the
invariant it relies on, and no function is `pub unsafe`. There are 11
unsafe blocks: `malloc()`, two calls of `free()`, one byte written into
and one read from a block, the read of a C string, two writes through a
`char **ret`, and the read, the pointer addition and the write of a
`const char **p`.

An exported function is written with the `shim!` macro. Its parameters
have types that only C and safe constructors can make (`Str`, `OptStr`,
`Out`, `OptOut`, `CursorArg`: a pointer with the lifetime of the call),
the macro converts each to its safe form (a byte slice, an `OutStr`), and
the body, in which `unsafe` is forbidden, calls the port and ends in one
of a few helpers: `ret_str()` (a code and a string through `*ret`, or a
negative errno value), `ret_code()`, `ret_ptr()` (a string or NULL),
`ret_word()` for `extract_first_word()`. No pointer logic is written per
function.

The helpers are proved once, with Verus, over a small trusted model of
C's memory (`docs/properties/cmem.md` lists both sides):

- proved: a returned string is NUL-terminated and holds exactly the bytes
  of the Rust result; a result that contains a NUL byte is `-EINVAL`, never
  a shorter string; an error is negative and is the errno value the port's
  error maps to; an out-parameter is written only on success; none of this
  code can panic;
- trusted, as contracts of `external_body` functions around one unsafe
  operation each: `malloc()` gives a block of the size asked or nothing, a
  write into a block appends, a full block ending in NUL is a C string, a
  C string argument has no NUL before its end, a write through an
  out-parameter sets it, a cursor is read once and moved only within its
  string. `vstd::raw_ptr` and its `PointsTo` permissions are not used:
  they model Rust's allocator, and these blocks have to come from
  `malloc()` because C frees them; the model here is an opaque owned
  `Block` instead;
- by construction, not by proof: every failing path frees what it
  allocated, because the block is owned by a value whose `Drop` calls
  `free()` and the only ways out are the two functions that hand a string
  to C;
- the one assumption: the pointers C passes are what the prototype says,
  strings valid and NUL-terminated for the duration of the call,
  out-parameters writable. Where upstream asserts an argument (a NULL
  string), the shim stops the process as the assertion would.

The bodies of the shims (a few lines each, outside `verus!`) are not
proved; they are tested. No panic crosses into C: the helpers are proved
panic-free, the bodies fall under the workspace's lints against
`unwrap`, `expect`, `panic!` and unchecked indexing, and as the backstop
for what a lint cannot see (an allocation failure, a bug in a port outside
`verus!`) the workspace is built with `panic = "abort"`.

Tests, in `crates/sd-oxide-ffi/tests/`: upstream's
`src/test/test-unit-name.c` and `src/test/test-extract-word.c`, converted
mechanically (`tools/convert-unit-name-test.py`,
`tools/convert-extract-word-test.py`) and run through the exported
functions, plus hand-written cases for the edges of the C interface (NULL
where it is allowed, `*ret` left alone on failure). `tools/miri.sh` runs
all of them under Miri, which executes the unsafe code and checks for
leaks.

## Swapping C for Rust

systemd's own build can take the functions that `sd-oxide-ffi` exports
from Rust instead of C, so that upstream's programs and upstream's tests
run on the ports. It is off by default; with the option off the build is
upstream's.

    meson setup build-oxide -Dsd-oxide=true -Dtests=true
    ninja -C build-oxide
    meson test -C build-oxide --no-rebuild

How it works: `src/basic/meson.build` runs `tools/build-ffi-object.sh`,
which builds the static library with cargo, links the members the exported
functions need into one relocatable object (`ld -r`), and leaves only the
exported functions global (`objcopy --keep-global-symbols`, the list is
`tools/ffi-symbols.sh`: one name per `shim!`), so nothing of Rust's
runtime shows in `libsystemd-shared`'s symbols. The object becomes part of
`libbasic`, which is compiled with `-DSD_OXIDE=1`, and the C definitions of
the same functions sit between `#ifndef SD_OXIDE` and `#endif`. The swap
is function by function: the rest of a C file stays, and calls the Rust.

Swapped (`swapped` in `port-map.tsv`; `tools/progress.py --check` fails
unless the exported functions and the compiled-out ones are the same
set):

- `src/basic/unit-name.c`, 25 of its 29 public functions: validation
  (`unit_name_is_valid()`, `unit_prefix_is_valid()`,
  `unit_instance_is_valid()`, `unit_suffix_is_valid()`), taking names apart
  and building them (`unit_name_to_prefix()`, `_to_instance()`,
  `_to_prefix_and_instance()`, `_to_type()`, `_change_suffix()`,
  `_build()`, `_build_from_type()`, `_replace_instance_full()`,
  `_template()`, `_prefix_equal()`), escaping (`unit_name_escape()`,
  `_unescape()`, `_path_escape()`, `_path_unescape()`), long names
  (`unit_name_is_hashed()`, `_hash_long()`), paths
  (`unit_name_from_path_instance()`, `unit_name_to_path()`) and slices
  (`slice_build_parent_slice()`, `slice_build_subslice()`,
  `slice_name_is_valid()`);
- `src/basic/extract-word.c`: `extract_first_word()`;
- `src/libsystemd/sd-daemon/sd-daemon.c`: all 20 exported functions, and
  `src/libsystemd/sd-id128/sd-id128.c`: all 12. These are the functions
  of `crates/libsystemd`, linked into `libsystemd_static`, so the build's
  `libsystemd.so.0` and `libsystemd-shared` both carry them, and PID 1,
  `systemd-notify` and everything else in the tree calls the Rust. The
  internal `id128_get_machine()`, `id128_get_machine_at()` and
  `id128_get_boot()` stay C and call the swapped
  `sd_id128_get_machine()`. `sd_notifyf()`, `sd_pid_notifyf()` and
  `sd_pid_notifyf_with_fds()` are `variadic.c`: `vasprintf()` in C, the
  rest in Rust;
- of sd-bus, the functions that look at a string or a type code and
  nothing else: all 10 of `src/libsystemd/sd-bus/bus-type.c`
  (`bus_type_is_valid()`, `_is_basic()`, `_is_trivial()`,
  `_is_container()`, `_get_alignment()`, `_get_size()`, and the exported
  `sd_bus_interface_name_is_valid()`, `sd_bus_service_name_is_valid()`,
  `sd_bus_member_name_is_valid()`, `sd_bus_object_path_is_valid()`), the
  four of `bus-signature.c` (`signature_element_length()`,
  `signature_is_single()`, `signature_is_pair()`,
  `signature_is_valid()`) and the four name validators of
  `bus-internal.c` (`object_path_is_valid()`,
  `interface_name_is_valid()`, `service_name_is_valid()`,
  `member_name_is_valid()`). Only the four `sd_bus_*` are symbols of
  `libsystemd.so.0`; the others are internal to systemd, and its
  sd-bus, PID 1 and `busctl` call the Rust for them. The message code
  itself (`bus-message.c`) stays C: it reaches into `struct
  sd_bus_message` from many files, so it cannot be swapped function by
  function.

Ported but not swapped, and why:

- `unit_name_from_path()` and `unit_name_mangle_with_suffix()` log
  through upstream's variadic `log_internal()`; the ports return what to
  log instead, and a shim would have to call back into C's logging. They
  stay C and call the swapped functions.
- `extract_first_word_and_warn()` logs as well, and
  `extract_many_words_internal()` is variadic; both stay C on top of the
  swapped `extract_first_word()`.
- `specifier_printf()` (`src/shared/specifier.c`): its C interface is a
  table of C callbacks called lazily with `void *userdata`; the verified
  port is a closed function of a table of values. Swapping needs a
  verified loop that drives C callbacks, which is not written.
  `specifier_escape()` could be swapped and is not yet.
- Drop-ins and `conf_files_list*()`: the C functions read directories and
  order the result in one call; the port has the ordering as a verified
  function of listings, with the reading outside it, so there is no C
  function with the port's shape.
- `unit_name_to_app_id()` and `xdg_app_id_is_valid()` have no port.

Files of upstream's tree that differ from v263 for this, and nothing
else outside `sd-oxide/` does:

- `meson_options.txt`: the option `sd-oxide`;
- `src/basic/meson.build`: the cargo step, the object and `-DSD_OXIDE=1`
  for `libbasic`, all under the option;
- `src/basic/unit-name.c`: four `#ifndef SD_OXIDE` ... `#endif` pairs;
- `src/basic/extract-word.c`: one pair;
- `src/libsystemd/meson.build`: a second cargo step
  (`tools/build-ffi-object.sh ... libsystemd`), its object,
  `sd-oxide/crates/libsystemd/src/variadic.c` as a source and
  `-DSD_OXIDE=1` for `libsystemd_static`, all under the option;
- `src/libsystemd/sd-daemon/sd-daemon.c`: one pair around all of its
  functions;
- `src/libsystemd/sd-id128/sd-id128.c`: three pairs around its public
  functions and the two static helpers of `sd_id128_get_invocation()`;
- `src/libsystemd/sd-bus/bus-type.c` and
  `src/libsystemd/sd-bus/bus-signature.c`: one pair each around all of
  their functions;
- `src/libsystemd/sd-bus/bus-internal.c`: two pairs, around
  `object_path_is_valid()` and around the three name validators.

What the swapped build was tested with, and how to repeat it: build two
trees, `-Dsd-oxide=true` and without, both with `-Dtests=true`, run
`meson test` in each and compare `meson-logs/testlog.json`;
`SD_SWAP_BUILD_ON=... SD_SWAP_BUILD_OFF=... tools/stats.sh` records the
counts as a `swap-tests` row. A third tree with `-Db_sanitize=address`
runs the tests of the swapped areas under AddressSanitizer. Do this in
build directories of their own (`/build*` is ignored by git), not in the
one that holds the oracles.

Booting it: `tools/vm-test/` boots a systemd built with the option as
PID 1 of a QEMU guest and runs a script of about 110 commands on it
(`sdo-test.sh`: `systemd-escape` in every mode, template instances whose
`ExecStart=`, `Environment=` and `Description=` print every unit
specifier, drop-ins at the unit, template, instance, name-prefix and
type level, quoted word lists, mangled names given to `systemctl`,
nested slices made by `systemd-run`, `systemctl enable` with
`DefaultInstance=` and `Alias=`, `systemd-analyze verify` on a broken
unit, and the lists of all units and unit files). `build.sh` builds both
variants from a clone of this branch, `image.sh` puts each over an Arch
`base` tree and packs it as an initramfs, which is the root file system,
`boot.sh` runs QEMU without KVM, and `normalize.py` prints the test's
lines for comparison. It needs root in a container and nothing else;
`pod.yaml` is the pod it was run in. `expected.txt` is the outcome on
v263, the same with the option on and off. This is not upstream's
`test/integration-tests`: those need mkosi with privileges this setup
does not have.

Limits to know: the Rust object carries the parts of Rust's `std` it
needs, about 17 MB before the final link drops unused sections; a failed
allocation inside a port stops the process where C returns `-ENOMEM`
(only the allocation of the returned string is reported); the
sanitizers do not instrument the Rust code, only the allocations it makes
through `malloc()`.

## Progress numbers

`tools/progress.py` prints two numbers, and `tools/stats.sh` appends them to
`stats/history.jsonl` on each run as the rows `converted` and `verified`.

    tools/progress.py             # both summaries, by directory
    tools/progress.py --check     # annotations, port map and property list agree with the code
    tools/progress.py --write     # regenerate port-map.tsv
    tools/progress.py --functions # every Rust function and how it counts
    tools/progress.py --api       # every exported symbol of libsystemd.so.0 with its API and status

**Converted** is the share of upstream's C code, at v263, that has a Rust
port, in lines of code per function.

- In scope: every `.c` and `.h` file of `src/basic`, `src/core`,
  `src/fundamental` and `src/shared`, compiled into our 263 build or not,
  and the parts of `src/libsystemd` PID 1 needs. Left out: `test-*` and
  `fuzz-*`, the BPF programs (`*.bpf.c`, `bpf/`), and the copies of kernel
  and libc headers in `src/basic/include`.
- Two decisions about the scope, made by Cole on 2026-12-20:
  `src/fundamental` is in scope, counted like `src/basic` (libbasic is
  built on it, although the brief for these numbers did not name it); and
  the libsystemd part is derived from what `src/core` reaches only, so
  libsystemd files that only `src/shared` code outside that closure uses
  stay out.
- The libsystemd part is `tools/libsystemd-scope.txt`: the 65 of its 79
  source files whose objects are reached from the objects of `src/core`
  (libsystemd-core, `systemd`, `systemd-executor`) by following undefined
  symbols through libbasic, libsystemd-shared and libsystemd, one object
  file at a time. `tools/progress.py --libsystemd-scope BUILD` recomputes
  it from a build that has the `systemd` executable.
- A function is a definition with a body at file level, `static` and
  header `inline` ones included. Its size is its lines from the first line
  of the definition to the closing brace, without blank and comment-only
  lines. A name defined twice in a file, under different `#if` branches,
  is one function with the lines of both.
- Functions that a macro defines count as one function of as many lines
  as the invocation has (normally one), under the name the macro gives
  them, for the macros `FUNCTION_MACROS` in the script knows: the string
  table lookups, `DEFINE_CONFIG_PARSE*`, the cleanup and ref/unref
  functions, the bus property getters and a few more. About 1100
  invocations of other such macros (mostly varlink and hash-ops
  definitions) are not counted. Tables are data and not counted either,
  which includes the gperf tables generated at build time, such as the
  one `settings_table.rs` is a port of.
- The scanner is checked against a build with `tools/progress.py --nm
  BUILD`: of the 19364 function symbols in the objects of in-scope
  sources, 17727 are found by name in the scope and 1069 in inline
  headers outside it; the other 568 (2.9%) come from macros that are not
  expanded, gperf and library headers.
- A function counts as ported when a Rust item carries an annotation
  naming it, in the comment lines directly above the item:

      // port: src/basic/unit-name.c unit_name_is_valid tested=name_differential
      // port: src/basic/path-util.c path_simplify_full partial

  `partial` says the port leaves out part of what the upstream function
  does (a flag, a parameter, an output); it is listed but does not count.
  `tested=T` says `tests/T.rs` compares the item with 263; the script
  checks that `T` is a differential test and that the item's name is
  reachable from the functions the test file mentions. That check is by
  name only: it catches a claim about a test that never gets near the
  item, not one about a test that does not look at its result.
- `port-map.tsv` is generated from the annotations and the upstream tree:
  one row per in-scope upstream function with its lines, status
  (`not-started`, `partial`, `ported`, `tested`, and `swapped` for a
  ported function that the build with `-Dsd-oxide=true` takes from Rust:
  exported by a `shim!` and compiled out of the C file), the Rust items
  and the tests. `--check` fails when an annotation names a function that is not
  in that upstream file, does not sit on an item, claims a test that does
  not reach it, or when the committed map differs from a regeneration.
  The annotations are placed by hand: that a port is complete is a
  judgement, the script only keeps the bookkeeping straight.

**Verified** is the share of our executable Rust that Verus checks.

- Counted: the lines of executable functions in `crates/*/src`, signature
  to closing brace, without blank and comment lines, tests, and the lines
  inside them that are only specification or proof (`requires`,
  `ensures`, loop invariants, `proof` blocks, assertions). Not counted on
  either side, and reported separately: `spec fn` and `proof fn`, type
  definitions, constants and tables.
- *Proved not to panic*: the function is inside `verus!`, has no
  `external_body`, `external` or similar attribute, and no `assume` or
  `admit`. Verus then proves every index in bounds, no overflow, every
  `unwrap` justified and every loop finite. Executable code in `verus!`
  that Verus does not check counts as not verified, like code outside.
- *Independent property*: the function is also covered by a proved row of
  `docs/properties/`. Its files list, one per module, properties that can
  be judged without reading the code (round trips, bounds, "no
  duplicates", "sorted and nothing lost"), each with its source in
  upstream's documentation or `code only`, the lemma or `ensures` clause
  that proves it and the functions it covers. `--check` confirms that
  everything a row names exists inside `verus!`, that what proves a
  proved row is checked by Verus without `assume` or `admit`, and that
  each covered function is tied to the lemma through a spec fn in its
  postcondition. Whether a property is worth the name is for a reader of
  those files to judge; the script cannot. `docs/properties/README.md`
  explains the columns and has an index with the counts per module, which
  `--write` generates and `--check` verifies. A `trusted` row names a
  function whose contract Verus takes on trust; it covers nothing.
- *Mirror spec* is a third, weaker figure: the function's `ensures` calls
  a spec fn of the crate. Most of those specifications restate upstream's
  algorithm step by step, so this says "the code does what the
  transcription says" and no more. It is recorded but is not the
  headline.
- The numbers hold only if the proofs pass. With `$VERUS` set the script
  runs `tools/verus.sh` and records `"verus":"ok N verified"` with
  Verus's own count, or `failed`; without it the row says `unchecked`.

## The public library

`crates/libsystemd` is a second track next to the service manager: a Rust
replacement for the public library `libsystemd.so.0` of v263, API by API.
It has sd-daemon and sd-id128: the 20 and the 12 functions that
`src/libsystemd/libsystemd.sym` exports for them, each with upstream's
name, prototype, behaviour and symbol version; and of the 308 functions
of sd-bus the four that validate a name
(`sd_bus_interface_name_is_valid()`, `sd_bus_service_name_is_valid()`,
`sd_bus_member_name_is_valid()`, `sd_bus_object_path_is_valid()`). The
other 874 symbols (the rest of sd-bus, sd-event, sd-journal, sd-device,
sd-login, sd-json, sd-varlink, sd-hwdb, sd-path) are not there.

**The library is partial.** A program that needs any symbol outside
these does not start with it, and it must not be
installed in place of the real one. It is useful in two ways, and both
are tested: programs that use only these functions run on it through
`LD_LIBRARY_PATH`, and systemd's own build links the same Rust in place
of its C functions (`-Dsd-oxide=true`, "Swapping C for Rust" above), in
which case the library stays complete.

    tools/build-libsystemd.sh                  # target/libsystemd/libsystemd.so.0
    tools/check-libsystemd-abi.sh BUILD/libsystemd.so.0
    cc prog.c -I ../src -L target/libsystemd -lsystemd
    LD_LIBRARY_PATH=target/libsystemd ./prog

`build-libsystemd.sh` builds the crate as a static library, compiles
`variadic.c` with the system's `cc`, and links both with a version script
that is upstream's `libsystemd.sym` with the symbols the library lacks
taken out and nothing else changed, so each symbol has the version node
it has upstream (`sd_notify@@LIBSYSTEMD_209`,
`sd_pidfd_get_inode_id@@LIBSYSTEMD_258`) and all 44 nodes are defined.
The SONAME is `libsystemd.so.0`. It needs libc and libgcc_s only.
`check-libsystemd-abi.sh` compares SONAME, exported functions with their
versions and the version nodes with those of a real v263 library using
readelf.

How it is built up:

- `daemon.rs` (in `verus!`) and `sd_verified::id128`, `::sha256`,
  `::hmac` hold everything that is a function of bytes: what
  `$LISTEN_PID`, `$LISTEN_PIDFDID`, `$LISTEN_FDS`, `$LISTEN_FDNAMES`,
  `$WATCHDOG_USEC` and `$WATCHDOG_PID` amount to, which address
  `$NOTIFY_SOCKET` names, the control message of a notification, the
  comparison of socket addresses, the formats of an ID. Verus proves
  these cannot panic, and the properties in `docs/properties/daemon.md`
  and `id128.md`. HMAC-SHA256 is a port into `sd-verified` and no new
  dependency; for it and SHA-256 only the absence of panics is proved,
  the values are tested (FIPS 180-4, RFC 4231, upstream's `test-sha256.c`
  and `test-hmac.c`, and against v263 through the application-specific
  IDs).
- `sd_bus.rs` has the sd-bus functions that are swapped so far (see
  "Swapping C for Rust"): each is one call into `sd_verified`'s
  `bus_signature` or `bus_names`, where Verus proves that a signature or
  a name is accepted exactly when the grammar of the D-Bus specification
  with v263's limits accepts it (`docs/properties/bus_signature.md`,
  `bus_names.md`, with the places where v263 is not the specification).
- `sd_daemon.rs` and `sd_id128.rs` are the exported functions: `shim!`s
  with safe bodies, outside `verus!`, that read the environment and
  files, make the system calls and call the verified code. They are
  tested, not proved.
- `sys.rs` is the edge to the C library: `extern "C"` declarations written
  by hand and one safe function around each call, whose argument types
  (`Fd`, slices, `&CStr`, fixed-size arrays) leave no pointer or length
  for the caller to get wrong. No crate is used for this: `rustix` covers
  most of the calls but not `mq_getattr()`, `secure_getenv()`, the keyring
  calls or a raw `getsockname()`, so `unsafe` would remain, and it would
  add three crates to a library that every program links and to the Verus
  run, which works without cargo. The declarations are those of Linux on
  x86-64 and aarch64, and the crate refuses to build elsewhere. `statx()`
  is used instead of `stat()` so that no `struct stat` layout is declared.
- `cabi.rs` is the edge to the C caller: the argument types of the
  `shim!`s (`OptStr`, `Out`, `OutBuf`, `OutNames`, `FdsPtr` with its
  count, `SockAddrPtr` with its length, `PathPtr`), each a pointer that
  only C can make, converted once to a slice, a `&CStr` or a typed
  out-parameter. The helpers the functions end in are proved in `verus!`
  over `external_body` primitives, as in `cmem.rs`
  (`docs/properties/cabi.md`): an out-parameter is written only on
  success, and `sd_listen_fds_with_names()` hands out all names or none.
- `variadic.c`: `sd_notifyf()`, `sd_pid_notifyf()` and
  `sd_pid_notifyf_with_fds()` take a `printf()` format and `...`. The
  formatting is libc's `vasprintf()` in upstream, and has to be here. So
  these three are a small C file: each formats the string and calls the
  Rust function under `sd_pid_notify_with_fds()`. It is compiled by the
  script above with `cc`, or by meson in the swapped build; no `cc` crate
  and no `build.rs`. Rust could define them: not with the 1.85 that
  upstream's `.clippy.toml` names as the minimum, but rustc 1.100 accepts a
  C-variadic definition, as an `unsafe extern "C" fn` that passes its
  `VaList` to `vasprintf()` in an `unsafe` block. That would trade the C
  file for three unsafe functions and a newer compiler; it has not been
  done.

The rule for `unsafe` is the one of "The C interface": only in `cabi.rs`
(18 blocks: reads of C strings and arrays the caller passed, writes
through out-parameters, `malloc()`, `strdup()`-style copies and `free()`
for the name list) and `sys.rs` (30 blocks, one or two per wrapped call),
each block with a `// SAFETY:` comment, no `pub unsafe fn`, the crate
denies `unsafe_code` and these two modules allow it, `daemon.rs` forbids
it, and a `shim!` forbids it in its body.

Tests (`SD_ORACLE_LIBSYSTEMD` names the directory of a real v263
`libsystemd.so.0`, built without `-Dsd-oxide=true`; without it the
differential tests are skipped, because a distribution's library of
another version answers differently):

- `tests/id128_differential.rs`, `tests/daemon_differential.rs`: the
  same generated calls into upstream's library and into ours, through
  `tools/oracle/libsystemd-driver.c`, one process per library: return
  values, what is written through out-parameters and into buffers, which
  variables are left in the environment, close-on-exec flags, and for the
  notification functions the datagrams, descriptors and credentials that
  arrive at a socket. Descriptors of every kind (files, FIFOs, sockets of
  each family and type, message queues, pidfds), valid and invalid
  environments, NULL where it may be passed. They build the library and
  the driver themselves (`SD_OXIDE_LIBSYSTEMD` names a directory that has
  both instead).
- `tests/bus_names_differential.rs`: generated and mutated signatures
  (nesting and length around the limits, dict entries in and out of
  arrays), names and paths (lengths around 255 and 65536 bytes) and all
  256 type codes, through v263's own functions and through ours. The
  internal functions are not symbols of `libsystemd.so.0`, so the
  oracle is `tools/oracle/bus-oracle.c`, compiled with the flags of the
  reference build's `test-bus-signature` and linked against that
  build's `libsystemd-shared` (`tools/oracle/build-bus-oracle.sh`; it
  builds nothing inside the build directory). The second test plants
  five bugs in our answers, three of them rules of the D-Bus
  specification that v263 does not follow, and fails unless the
  comparison notices each.
- `tests/cabi.rs`: the argument types and the functions that make no
  system call, from Rust. `tools/miri.sh` runs it under Miri. Miri cannot
  run `sys.rs` (calls into the C library), so the system call wrappers
  are covered by the differential tests only.
- upstream's tests on the swapped build, next to the same tests on a
  build without the option (`swap-tests` in the statistics): all of
  `meson test`, which includes `test-daemon`, `test-id128`,
  `test-libsystemd-sym` and everything that calls `sd_notify()` or reads
  the machine ID. (`test-hmac` and `test-sha256` test upstream's C, which
  is not swapped: other C code still calls it.) A build with
  `-Db_sanitize=address` runs `test-daemon`, `test-id128`, the
  `test-bus-*` that need no bus (`-signature`, `-marshal`, `-address`,
  `-match`, `-objects`, `-vtable`, `-introspect`) and `fuzz-bus-message`
  on the 20 files of `test/fuzz/fuzz-bus-message/`; in a
  container without ptrace the leak checker has to be off
  (`ASAN_OPTIONS=detect_leaks=0`).
- `tools/libsystemd-programs.py REF_BUILD SWAPPED_BUILD`: real programs.
  Upstream's example `man/id128-app-specific.c` and a small
  socket-activated service (`tools/oracle/libsystemd-example.c`) linked
  against the partial library alone and run with each library;
  `systemd-notify` and `systemd-socket-activate` of the swapped build
  next to those of the reference build, with a socket of the script as
  `$NOTIFY_SOCKET`.

- `tests/fork_safety.rs`: see "After `fork()`" below.

**After `fork()`.** A program with several threads may fork and call the
library in the child before `exec()`. The C does nothing there that could
wait for another thread, except what the C library does itself, and the
Rust must not add to that. It reads the environment with the C library's
`getenv()` and `secure_getenv()` and removes variables with its
`unsetenv()` (`sys::env()`, `sys::secure_env()`, `sys::env_unset()`), each
where upstream calls the same function; `std::env` is not used, because it
takes a lock of Rust's standard library that a thread missing in the child
may hold forever. `tests/fork_safety.rs` forks a process in which four
threads hold that lock almost all the time and calls `sd_listen_fds()`,
`sd_listen_fds_with_names()`, `sd_watchdog_enabled()`, `sd_notify()`,
`sd_pid_notify()`, `sd_pid_notify_with_fds()`,
`sd_id128_get_invocation()` and `sd_id128_get_invocation_app_specific()`
in the child, 100 times; with `std::env` in the library the first child
hangs. What else was looked at, in all of the crate and what it calls of
`sd-verified` and `sd-unit-file`:

- no lock, `Once`, lazily initialised static or hash map anywhere; the
  only statics are the per-thread caches of the three IDs, which are
  `const`-initialised `Cell`s without destructor, as upstream's
  `thread_local` variables are, and like them are inherited by the child;
- the process ID is `getpid()` on every call (`sys::pid()`), not a cached
  value, where upstream has a cache that it resets in the child;
- files are opened with `std::fs`, which takes no lock; times are
  `clock_gettime()`;
- memory: the Rust allocates with `malloc()` where upstream works in
  place: a copy of each variable read, the path of `$NOTIFY_SOCKET`, the
  names of `sd_listen_fds_with_names()`. glibc's `malloc()` is usable in
  the child of a fork, but it is not async-signal-safe, and upstream's
  `sd_listen_fds()` and `sd_watchdog_enabled()` do not call it. So in a
  signal handler, or in a forked child with a C library whose `malloc()`
  is not usable there, these are not as safe as the C;
- a panic would write through a lock of the standard library. The
  verified code is proved not to panic, the workspace lints deny `unwrap`,
  `expect` and `panic!`, and the build ends the process on a panic
  (`panic = "abort"`); nothing formats or prints;
- `unsetenv()` takes glibc's own lock of the environment, in upstream's C
  as here: a child forked while another thread is inside `setenv()` waits
  on it in both;
- the sd-bus functions of `sd_bus.rs` read their argument and nothing
  else: no environment, no allocation, no lock.

So all 32 functions of sd-daemon and sd-id128 are as safe after `fork()` as upstream's with glibc,
with the one difference in the use of `malloc()` named above.

Not covered: `sd_id128_get_machine()` with a machine ID present (the
test machine has no `/etc/machine-id`, and the function reads no other
path; what it does with the file's contents is `id128::read_contents()`,
proved against its specification and unit-tested);
`sd_id128_get_invocation()` from the kernel keyring; `sd_booted()` on a
booted system; `AF_VSOCK` notification sockets beyond the parsing of the
address; sending credentials for another process, which needs privilege.

**The libsystemd track** has the same two numbers for a second, separate
scope: the public library `libsystemd.so.0`. The summary prints them after
the ones above, `tools/stats.sh` records them as a second `converted` row
(corpus `upstream v263 public libsystemd.so.0`), a second `verified` row
(corpus `sd-oxide libsystemd crates`) and one `exported-api` row per API,
and its port map is `port-map-libsystemd.tsv`, in the format of
`port-map.tsv`.

- In scope: every `.c` and `.h` file of `src/libsystemd` (tests left out
  as above), and the sources outside it that the exported symbols need,
  each with the header of its name. Those are
  `tools/libsystemd-public-scope.txt`, derived from the build: the library
  is linked from all of `libsystemd_static.a` and what that needs of
  `libbasic.a` (the objects of `src/basic` and `src/fundamental`) and
  `libc-wrapper.a` (`src/libc`); starting from the 27 objects that define
  the 910 symbols of `src/libsystemd/libsystemd.sym`, undefined symbols
  are followed to the objects that define them, one object at a time. That
  reaches 68 of the 79 objects of libsystemd, 113 of the 135 of libbasic
  (108 sources of `src/basic`, 4 of `src/fundamental`, one object the
  build generates) and 10 of the 17 of libc-wrapper: 190 sources.
  `tools/progress.py --public-libsystemd-scope BUILD` recomputes the file.
  The 11 libsystemd sources not reached (`sd-network`, `sd-resolve`,
  journal verification and a few more, none of which exports a symbol)
  are in the scope all the same, as part of `src/libsystemd`.
- At v263 that is 5491 functions and 98433 lines in 288 files with
  functions. The two scopes overlap: 5102 of those functions (90345 lines)
  are rows of `port-map.tsv` as well, and a function in both counts in
  both, with the same status. What only this scope has is 41 files of
  `src/libsystemd` that PID 1 does not reach, and `src/libc`, whose
  syscall wrappers are almost all defined by a macro and so are not rows.
- An annotation may name a function of either scope. The swapped set is
  one set for both (`swapped_functions()` in the script).
- The summary also lists the exported symbols by API, which is the
  directory of `src/libsystemd` whose file defines the function
  (`sd-daemon`, `sd-id128`, `sd-bus`, ...): how many are exported, and of
  those ported, tested and swapped. Three of the 910 symbols are not rows
  of the port map and can only count as exported: the variable
  `sd_bus_object_vtable_format`, and `sd_json_variant_type_to_string()`
  and `_from_string()`, which a macro defines.
- Verified, for this track, is counted over the Rust the library is made
  of: every module of the crates in `LIBSYSTEMD_TRACK_CRATES`
  (`crates/libsystemd`) and the modules of the other crates that they
  name (`sd_verified::hex`), followed through those crates
  (`crate::bytes`). The levels are the ones above; the properties are
  counted once, for all crates.

Licence: LGPL-2.1-or-later, see `LICENSE.LGPL2.1` at the repository root.
