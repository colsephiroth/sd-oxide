# Properties of `percent`

The columns and the statuses are explained in [README.md](README.md).

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| A plain number N with `%`, `‰` or `‱` is N hundred, N ten or N ten-thousandths, and `N.DE%` is N hundred and DE; out of range is only what is more than an `int` holds | code only | `percent::parse_permyriad_unbounded` | `percent::parse_permyriad_unbounded` | proved | not recorded |
| A part of a whole is never more than the whole | code only | `percent::parse_permyriad` | `percent::parse_permyriad` | proved | not recorded |
| N percent, put on the scale from 0 to 2^32-1 and shown again, is N percent, for 0 to 100 | code only | `percent::lemma_percent_round_trip` | `percent::scale_from_permyriad`, `percent::scale_to_percent`, `percent::format_percent` | proved | not recorded |
| "Takes a percentage value, suffixed with "%"": the code also takes `‰` and `‱`, and up to two decimal places | systemd.resource-control(5), CPUQuota= | | `percent::parse_permyriad_unbounded` | contradicted | not recorded |
| What is taken is optional leading ASCII white space, then one or more decimal digits, then an optional dot with one or two more digits (two only before `%`, one before `‰`, none before `‱`), then one of the three signs `%`, `‰`, `‱` | code only | `percent::parse_permyriad_unbounded` | `percent::parse_permyriad_unbounded` | proved | not recorded |

The last row's "Nothing but digits" was reworded: the whole part may begin
with ASCII white space, because `parse_parts_integer` calls `safe_atou`
without `refuse_leading_whitespace`. For example `"  5%"` is taken (as 5%),
so white space, not only digits, is read before the signs. The dot and the
digits after it depend on the sign: `‱` (permyriad) takes an integer only,
`‰` (permille) at most one digit after the dot, and `%` one or two. The
property is in the `ensures` of `parse_permyriad_unbounded`, as the spec
`percent::percent_shape`: `r is Ok ==> percent_shape(p@)`.
