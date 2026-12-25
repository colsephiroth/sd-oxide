# Properties of `env_file`

The columns and the statuses are explained in [README.md](README.md).

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| Every key is non-empty and holds no line end (`\n` or `\r`) | os-release(5), Description | `env_file::parse` | `env_file::parse` | proved | not recorded |
| A single plain `KEY=value` line — a non-empty run of ordinary bytes, then `=`, then a non-empty run of ordinary bytes, then a final newline — gives exactly the pair `(KEY, value)` | os-release(5), Description | `env_file::parse`, `env_file::lemma_eq_unique` | `env_file::parse` | proved | not recorded |

## Notes

The first row was once "No key is empty or holds `=`, whitespace or a line
end". That is **false as stated**, as [#192] found: the parser keeps
whitespace and `=` inside a key, trimming only a run of trailing whitespace
and the leading whitespace that the `PreKey` state skips. Two inputs show it:
`A B=1` parses to the key `A B` (internal whitespace is kept), and `=a=b`
parses to the key `=a` (the first `=` opens the key in `PreKey`, so a key may
even begin with `=`; only a *later* `=` ends it). What survives, and what the
`ensures` of `env_file::parse` proves, is that a key is non-empty and holds no
line-ending byte: `PreKey` enters `Key` only on a non-whitespace byte, `Key`
resets on a newline rather than storing it, and the trailing-whitespace trim
never removes the whole key.

The second row's original wording was "A file of plain `KEY=value` lines gives
exactly those pairs, in order". It is proved here for the single-line case:
the hypothesis `env_file::plain_line_at` fixes the shape `KEY=value\n` with
`KEY` and `value` non-empty runs of *ordinary* bytes (`env_file::plain_byte`:
not whitespace, `=`, `'`, `"`, `\` or NUL, and `KEY` not opening with `#` or
`;`, so none of the quoting, comment, continuation or escape branches fire),
and the `ensures` of `env_file::parse` gives `out = [(KEY, value)]` for every
split that satisfies it (unique by `env_file::lemma_eq_unique`). The
multi-line generalisation — several such lines yielding their pairs *in
order* — is left to a follow-up; it needs the parser's line-to-line
composition, which this single-line form does not cover.

[#192]: https://github.com/colsephiroth/sd-oxide/pull/192
