# Properties of `timestamp`

The columns and the statuses are explained in [README.md](README.md).

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| "The result of this function can be parsed with parse_sec": what `format_timespan()` prints with an accuracy of 0, `parse_sec()` reads back as the same number of microseconds | `src/basic/time-util.c`, comment in `format_timespan()` | | `timestamp::format_timespan`, `parse::parse_sec` | wanted | - |
| What `format_timestamp_style()` prints, `parse_timestamp()` reads back as the same time, to the second, or to the microsecond in the styles that print them | systemd.time(7), Parsing Timestamps | | `timestamp::format_timestamp_style`, `timestamp::parse_timestamp_in` | wanted | - |
| A timestamp's result grows with the clock it is read at: a later `now` never gives an earlier time | code only | | `timestamp::parse_timestamp_in` | wanted | - |
| An offset `parse_gmtoff()` accepts is at most 100 hours either way | code only | `timestamp::parse_gmtoff` | `timestamp::parse_gmtoff` | proved | not recorded |
