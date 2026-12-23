# Properties of `civil`

The columns and the statuses are explained in [README.md](README.md).

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| The day count is the calendar's: 1970-01-01 is day 0, and the day after a date is the next day of its month, or the first of the next month after day 28, 29, 30 or 31 by the month and the rule of leap years, or the first of January after the 31st of December | code only | `civil::lemma_days_epoch`, `civil::lemma_days_next` | `civil::days_from_civil`, `civil::gmtime`, `civil::timegm` | proved | not recorded |
| A day number gives a date that exists, and that date gives the day number back | code only | `civil::lemma_civil_days` | `civil::civil_from_days`, `civil::gmtime` | proved | not recorded |
| The fields `gmtime()` returns are within their ranges and stand for the second it was given | code only | `civil::gmtime` | `civil::gmtime` | proved | not recorded |
| Fields within their ranges, for a year from 1970 to 1,001,900, give `timegm()` the second they stand for, where it does not fail | code only | `civil::timegm` | `civil::timegm` | proved | not recorded |
| `timegm()` does not fail for fields that `gmtime()` returned, and returns them unchanged | code only | `civil::lemma_timegm_inverts_gmtime` | `civil::gmtime`, `civil::timegm` | proved | not recorded |
| `timegm()` puts fields outside their ranges where glibc puts them: month 12 is January of the next year, day 0 the last day of the month before | code only | `civil::timegm`, `civil::lemma_timegm_total` | `civil::timegm` | proved | not recorded |
| The day of the week `gmtime()` and `timegm()` return is the calendar's: one further each day, Thursday on 1970-01-01 | code only | `civil::gmtime`, `civil::timegm`, `civil::lemma_wday_epoch`, `civil::lemma_wday_step` | `civil::gmtime`, `civil::timegm` | proved | not recorded |
