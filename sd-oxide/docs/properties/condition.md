# Properties of `condition`

The columns and the statuses are explained in [README.md](README.md).

`condition` (in `sd_unit_file`) tests `Condition…=` and `Assert…=`. The
part in `verus!` is proved not to panic; the properties below are about
`combine()`, which turns the results of the conditions of a list into the
result of the list. The tests that read the host are outside `verus!` and
are compared with v263 (`tests/condition_differential.rs`).

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| A list holds only if every plain (non-triggering) condition of it held; one that failed or could not be tested is enough for it not to hold | systemd.unit(5), "Conditions and Asserts" | `condition::combine` | `condition::combine` | proved | not recorded |
| A list with triggering conditions (`\|`) holds only if one of them held | systemd.unit(5), "Conditions and Asserts" | `condition::combine` | `condition::combine` | proved | not recorded |
| A list without conditions holds | code only | `condition::combine` | `condition::combine` | proved | not recorded |
| The other direction: if every plain condition held and, where there are triggering ones, one of them held, the list holds | systemd.unit(5), "Conditions and Asserts" | `condition::combine` | `condition::combine` | proved | not recorded |
| An operator is recognised only at the cursor, and the cursor moves past it by one to three bytes | code only | `condition::parse_compare_operator` | `condition::parse_compare_operator` | proved | not recorded |
