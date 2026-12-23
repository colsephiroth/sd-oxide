<!-- SPDX-License-Identifier: LGPL-2.1-or-later -->
# Compatibility contract: `parse_size()` and drop-in ordering

**Status: proposed.** This is a draft for agreement on
[#57](https://github.com/colsephiroth/systemd/issues/57). The *form* of a
compatibility contract is still open there, so both the shape of this file and
its wording may change once #57 settles them. Two small pieces are written up
here as the first worked example.

A compatibility contract states, for a ported piece:

- **(a) Rely on** — the behaviour a caller may depend on sd-oxide keeping,
  byte for byte with systemd 263.
- **(b) From** — where that behaviour comes from: a man page section, or the
  C function in `src/…` it was read off (upstream's code wins over its docs).
- **(c) Held by** — what guards it today: a Verus property row, a differential
  test against a 263 oracle, or nothing yet.

The compatibility reference is systemd 263 (see
[`../../CONTRIBUTING.md`](../../CONTRIBUTING.md)). "Matches upstream" below
always means "matches 263", including 263's tolerances and quirks.

---

## 1. `parse_size()`

Ported in [`parse.rs`](../../crates/sd-unit-file/src/parse.rs) as
`parse::parse_size`, following `src/basic/parse-util.c parse_size()`. The
function's postcondition pins it exactly to the `size_spec()` model
(`number_view(r) == size_spec(s@, iec)`), so the model *is* the contract; the
clauses below call out the parts a caller is most likely to lean on and the
parts that are easy to get wrong.

### (a) Rely on

- **Suffixes and base.** `K M G T P E B` and no suffix, scaled by powers of
  1024 (`iec == true`) or 1000 (`iec == false`); `B` and "none" are factor 1.
  The documented set is only `K M G T`; `P E B` are accepted because the code
  accepts them.
- **Sums.** Several terms add up (`1G 512M`), but only with *non-increasing*
  suffixes (`1G 512M` is `1·G + 512·M`; `512M 1G` is rejected).
- **Fractions.** A decimal fraction is allowed on each term (`1.5G`); its value
  is computed in `double` the way upstream does and its whole part is added.
- **Range.** A term, or the running sum, that does not fit 64 bits is
  `-ERANGE`; the no-fraction, single-suffix case never wraps.
- **A leading sign.** A `-` at the position upstream's `strspn(WHITESPACE)`
  reaches is `-ERANGE` (a negative size is refused). **But** a `-` sitting just
  behind a byte that `isspace` skips and `WHITESPACE` does not (`\v`, `\f`)
  reaches `strtoull` as a sign, and the unsigned result then *wraps*: `"\v-N"`
  with no suffix reads back as `2^64 − N`. This is a 263 quirk, not a designed
  feature; the contract is to reproduce it, not to rely on it.

### (b) From

- Suffix letters, base and fractions: systemd.resource-control(5), `MemoryMin=`
  and neighbours; the full behaviour from `src/basic/parse-util.c parse_size()`
  (and `parse_size_full()`), which reads `K M G T P E B`, fractions and sums
  that the man page does not mention.
- The sign handling is `strtoull()` inside `parse_size()` versus
  `parse_size()`'s own `strspn(s, WHITESPACE)`: the two whitespace sets differ
  (`isspace` ⊃ `WHITESPACE`), which is what lets a sign slip past the explicit
  `-` check.

### (c) Held by

- `size_spec()` model + `parse::parse_size` postcondition: the exact reference.
- Verus rows in [`../properties/parse.md`](../properties/parse.md):
  - *digits + one suffix* (`lemma_size_plain`) — proved, no wrapping.
  - *K M G T plus P E B, fractions, falling sums* — `contradicted` (documents
    where 263 goes past the man page; the code is followed).
  - *a signed size wraps* (`lemma_size_signed`) — proved: the `2^64 − N`
    identity above.
  - *the fraction value* (`parse::fraction`) — `trusted`: the `double`
    arithmetic is an `external_body` function, so its value is assumed, not
    proved.
- Differential test: `settings_differential` runs `parse_size` against the 263
  oracle over the unit-file corpus (`SD_ORACLE_ANALYZE`, `SD_ORACLE_SYSTEMCTL`,
  `SD_ORACLE_UNIT`; see [`../testing.md`](../testing.md)).

### Open

- No differential test aims the `\v`/`\f` sign-wrap edge at the oracle yet; the
  wrap is pinned only by `lemma_size_signed` against the model. A targeted
  oracle case would close the loop.

---

## 2. Drop-in directory ordering

Ported in [`resolve.rs`](../../crates/sd-unit-file/src/resolve.rs), following
`unit_file_expand_dropin_names()` and `unit_file_find_dropin_dirs()` in
`src/shared/dropin.c` and the merge of `conf_files_list_strv()` in
`src/basic/conf-files.c`. Two things are being contracted: the *names* whose
`.d/` directories are consulted and their order (`resolve::dropin_names`), and
how files found across those directories are merged (`resolve::merge_dropins`).

### (a) Rely on

- **Names, most specific first.** For `foo-bar-baz.service` the names are the
  unit's own name, then the dash-cut prefixes with the type kept
  (`foo-bar-.service`, then `foo-.service`): strictly shorter each step, so the
  most specific directory is consulted first and no name repeats.
- **Instances.** An instance also pulls in its template's directories, and —
  per the man page — the instance `.d/` is read before the template `.d/`.
- **Merge order.** Across all those directories, the `.conf` files are applied
  in lexicographic order of file name, regardless of which directory each came
  from; the first directory that has a given file name wins for that name.
- **Not contracted (a known 263 defect).** When two *different* names of one
  unit (two aliases, or an instance vs. its template under `systemctl --global`
  / `--root=`) each have a `.d/` directory holding the *same* file name, which
  one wins depends on a per-process random hash order. This is
  [`../upstream-issues.md`](../upstream-issues.md) entry 6. sd-oxide should
  **not** promise to reproduce the randomness; the contract is the man page's
  stated order (instance before template; own name before aliases), and the
  alias-vs-alias tie is left explicitly unspecified until upstream fixes it.

### (b) From

- Name list and the instance-before-template rule: systemd.unit(5),
  "Description"; code in `unit_file_expand_dropin_names()`.
- Lexicographic merge, first directory wins: systemd.unit(5), "Description"
  ("applied in lexicographic order, regardless of which of the directories they
  reside in"); code in `conf_files_list_strv()`.
- The alias tie: `unit_file_find_dropin_dirs()` walking a `Set` in random hash
  order — behaviour, not documentation.

### (c) Held by

- Verus rows in [`../properties/resolve.md`](../properties/resolve.md):
  - *drop-ins applied in lexicographic order, nothing lost*
    (`lemma_merge_dropins`) — proved.
  - *non-`@` name: own name first, every name a prefix-cut of the unit's
    prefix, strictly decreasing* (`lemma_dropin_names_plain`,
    `lemma_expand_plain`) — proved. Which prefixes appear, and the instance /
    template interleaving, are fixed by `expand_spec` and left to the test.
- Differential test: `resolve_differential` compares `dropin_names` and the
  directory list with 263 (`SD_ORACLE_UNIT`, `SD_ORACLE_SYSTEMCTL`).

### Open

- The man page's instance-before-template order is pinned by `expand_spec` and
  the differential test, not yet by a Verus row; a row stating it would make
  the instance half of the contract proof-backed.
- The alias-vs-alias tie stays unspecified by design. If upstream fixes
  entry 6, revisit and promise the fixed order.
