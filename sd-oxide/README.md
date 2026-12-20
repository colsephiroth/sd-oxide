# sd-oxide

An independent, piece-by-piece reimplementation of the systemd service manager
in Rust. Placeholder name. This is not an upstream effort.

The branch this lives on is based on the upstream `v263` tag, which is the
compatibility reference. Everything outside `sd-oxide/` is upstream's tree,
unchanged, and serves as read-only reference: source, tests and fuzz corpora.

## Layout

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
  One dependency, `vstd`, which erases the Verus annotations in a plain build.
- `crates/sd-unit`: CLI. `sd-unit show FILE`, `sd-unit lex FILE...`,
  `sd-unit escape [-p] [-u] STRING...`, `sd-unit name NAME...`,
  `sd-unit unit-paths`, `sd-unit unit-files`, `sd-unit resolve NAME...`
  `sd-unit printf UNIT STRING...` and `sd-unit settings UNIT...` (the
  loaded unit as `Key=value` lines, the way `systemctl show` prints them),
  each with `[--user|--global] [--root DIR]`.
- `tools/oracle/`: small C programs linked against a v263 build.
  `extract-word-oracle.c` runs upstream's `extract_first_word()` for the
  word splitting differential test; `build-extract-word-oracle.sh BUILD_DIR`
  builds it. `unit-oracle.c` is a v263 manager in test mode, as the system
  or the user manager, that takes commands on stdin: make or load a unit,
  expand a string for it (`unit_full_printf()`, `unit_name_printf()`,
  `install_name_printf()`, `specifier_printf()`), dump it (`unit_dump()`),
  list its dependencies and conditions, and serve the manager's private
  D-Bus socket, so that 263's `systemctl show` can read the properties of
  the units it loaded.
  It needs neither root nor a booted systemd; `build-unit-oracle.sh
  BUILD_DIR` builds it. The file's header has the protocol.
- `tools/convert-extract-word-test.py`: turns upstream's
  `src/test/test-extract-word.c` into `tests/extract_word_upstream.rs`.
- `tools/convert-load-fragment-table.py`: turns the build's
  `src/core/load-fragment-gperf.gperf` into `settings_table.rs`.
- `docs/upstream-issues.md`: things in upstream that look like bugs, for
  Cole to verify before anything is reported.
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
    SD_ORACLE_UNIT=build/sd-oxide-unit-oracle SD_CORPUS=/path/to/corpus \
        cargo test --test specifier_differential
                                                # SD_CORPUS is optional
    SD_ORACLE_UNIT=build/sd-oxide-unit-oracle SD_ORACLE_ANALYZE=build/systemd-analyze \
        SD_ORACLE_SYSTEMCTL=build/systemctl SD_CORPUS=/path/to/corpus \
        cargo test --test settings_differential
                                                # needs all three; SD_CORPUS is optional
    tools/stats.sh && tools/stats.sh --show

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

`cargo build` does not need Verus: the `vstd` crate's macro drops
specifications and proofs.

To check the proofs, get the Verus release that matches the pinned `vstd`
version (0.2026.12.13.c2ee748; it bundles Z3 and names the Rust toolchain
to install with rustup), then:

    VERUS=/path/to/verus tools/verus.sh

It takes about three seconds. A change to the code inside `verus!` must keep this
passing as well as `cargo test`.

Licence: LGPL-2.1-or-later, see `LICENSE.LGPL2.1` at the repository root.
