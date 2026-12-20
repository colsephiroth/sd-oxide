# sd-oxide

An independent, piece-by-piece reimplementation of the systemd service manager
in Rust. Placeholder name. This is not an upstream effort.

The branch this lives on is based on the upstream `v263` tag, which is the
compatibility reference. Everything outside `sd-oxide/` is upstream's tree,
unchanged, and serves as read-only reference: source, tests and fuzz corpora.

## Layout

- `crates/sd-unit-file`: library for the unit file syntax layer. Lexer
  (`lexer.rs`, follows `src/shared/conf-parser.c`), unit names: escaping,
  validation, templates and instances, names from paths, mangling, slices
  (`name.rs`, follows `src/basic/unit-name.c`), unit types (`unit_type.rs`,
  follows `src/basic/unit-def.c`), splitting values into words (`words.rs`,
  follows `src/basic/extract-word.c`), merged view (`unit.rs`). No
  dependencies.
- `crates/sd-unit`: CLI. `sd-unit show FILE`, `sd-unit lex FILE...`,
  `sd-unit escape [-p] [-u] STRING...`, `sd-unit name NAME...`.
- `tools/oracle/`: a small C program that runs upstream's
  `extract_first_word()` from a v263 build, for the word splitting
  differential test. `build-extract-word-oracle.sh BUILD_DIR` builds it.
- `tools/convert-extract-word-test.py`: turns upstream's
  `src/test/test-extract-word.c` into `tests/extract_word_upstream.rs`.
- `docs/upstream-issues.md`: things in upstream that look like bugs, for
  Cole to verify before anything is reported.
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

Licence: LGPL-2.1-or-later, see `LICENSE.LGPL2.1` at the repository root.
