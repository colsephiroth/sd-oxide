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
  follows `src/basic/extract-word.c`), merged view (`unit.rs`). One
  dependency, `vstd`, which erases the Verus annotations in a plain build.
- `crates/sd-unit`: CLI. `sd-unit show FILE`, `sd-unit lex FILE...`,
  `sd-unit escape [-p] [-u] STRING...`, `sd-unit name NAME...`.
- `tools/oracle/`: a small C program that runs upstream's
  `extract_first_word()` from a v263 build, for the word splitting
  differential test. `build-extract-word-oracle.sh BUILD_DIR` builds it.
- `tools/convert-extract-word-test.py`: turns upstream's
  `src/test/test-extract-word.c` into `tests/extract_word_upstream.rs`.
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
    tools/stats.sh && tools/stats.sh --show

The oracle should be systemd 263. Older versions differ: 255 accepts `\x00`
in `systemd-escape --unescape`, for example. To build 263 oracles from this
tree:

    meson setup build -Dmode=release -Dtests=false
    ninja -C build systemd-escape systemd-analyze
    sd-oxide/tools/oracle/build-extract-word-oracle.sh build

## Verified code

`escape.rs` and the path functions it needs in `path.rs` are written inside
`verus!` and checked by [Verus](https://github.com/verus-lang/verus): no
panics, `unescape(escape(x)) == x`, and the character set of escaped names.
The top of `escape.rs` lists exactly what is proved. `cargo build` does not
need Verus: the `vstd` crate's macro drops specifications and proofs.

To check the proofs, get the Verus release that matches the pinned `vstd`
version (0.2026.12.13.c2ee748; it bundles Z3 and names the Rust toolchain
to install with rustup), then:

    VERUS=/path/to/verus tools/verus.sh

It takes about a second. A change to the code inside `verus!` must keep this
passing as well as `cargo test`.

Licence: LGPL-2.1-or-later, see `LICENSE.LGPL2.1` at the repository root.
