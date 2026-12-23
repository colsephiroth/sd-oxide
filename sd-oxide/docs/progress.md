# Progress numbers

`tools/progress.py` prints two numbers, and `tools/stats.sh` appends them to
`stats/history.jsonl` on each run as the rows `converted` and `verified`.

## Keeping the numbers current

The figures and the graph in `README.md` come from `stats/history.jsonl`
alone, through `tools/readme-status.py`, and only from rows measured on what
`sd-oxide` holds (`"merged":true`). A branch measures its own work and not
that of the branches next to it, so its rows would make the graph go up and
down.

- A pull request adds no rows. Its numbers go in its description.
- After a merge, or a batch of them, whoever merged runs this on a new
  branch from `sd-oxide` and opens a pull request with the result:

      git fetch origin sd-oxide
      sd-oxide/tools/stats.sh --counts

  It takes seconds and brings the graph, the ported share, the symbols and
  the findings up to date. The README then says that the figures of Verus
  and of the comparisons are older.
- Those come from a full run. The gate workflow does one on `sd-oxide` after
  a merge (only the last of a batch finishes) and prints their totals as a
  notice. It fails, and prints none, when one of its tests fails or gives no
  result. Once it has finished, this adds the totals, in the same or a later
  pull request:

      sd-oxide/tools/stats.sh --from-gate

  The rows of every single comparison are in the run's `stats` artifact, for
  `tools/stats.sh --add` where they are wanted.

  Without the workflow, `tools/gate.sh` and then `tools/stats.sh`, on a clean
  checkout of `sd-oxide`, do the same.
- A pull request that only changes `stats/` and `README.md` starts no new
  measurement when it is merged.

The graph shows the functions of the service manager that are ported and,
of those, the ones a differential test compares with 263 (`ported_functions`
and `tested_functions` below), one dot per measurement. The bar above it is
the ported share of all functions in scope.

## What is counted

    tools/progress.py             # both summaries, by directory
    tools/progress.py --check     # annotations, port map and property list agree with the code
    tools/progress.py --write     # regenerate port-map.tsv
    tools/progress.py --inspections # who last inspected each property, and when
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
