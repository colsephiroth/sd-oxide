# Properties of `percent`

The columns and the statuses are explained in [README.md](README.md).

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| A plain number N with `%`, `‰` or `‱` is N hundred, N ten or N ten-thousandths, and `N.DE%` is N hundred and DE; out of range is only what is more than an `int` holds | code only | `percent::parse_permyriad_unbounded` | `percent::parse_permyriad_unbounded` | proved | not recorded |
| A part of a whole is never more than the whole | code only | `percent::parse_permyriad` | `percent::parse_permyriad` | proved | not recorded |
| N percent, put on the scale from 0 to 2^32-1 and shown again, is N percent, for 0 to 100 | code only | `percent::lemma_percent_round_trip` | `percent::scale_from_permyriad`, `percent::scale_to_percent`, `percent::format_percent` | proved | not recorded |
| "Takes a percentage value, suffixed with "%"": the code also takes `‰` and `‱`, and up to two decimal places | systemd.resource-control(5), CPUQuota= | | `percent::parse_permyriad_unbounded` | contradicted | not recorded |
| Nothing but digits, one dot with one or two digits after it, and one of the three signs is taken | code only | | `percent::parse_permyriad_unbounded` | wanted | - |
