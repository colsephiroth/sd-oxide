# Properties of `timestamp`

The columns and the statuses are explained in [README.md](README.md).

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| "The result of this function can be parsed with parse_sec", in the range where it holds: at an accuracy of 0 and `1 <= t < (u64::MAX / USEC_PER_YEAR) * USEC_PER_YEAR`, what `format_timespan()` prints, `parse_sec()` reads back as the same number of microseconds. At the `584542y` boundary and above, the year count overflows the parser (`-ERANGE`), so the unbounded claim is false; see the `parse.rs` format_timespan round-trip note. | `src/basic/time-util.c`, comment in `format_timespan()` | `timestamp::format_timespan`, `timestamp::lemma_span_state_terms`, `parse::lemma_format_timespan_round_trip` | `timestamp::format_timespan`, `parse::parse_sec` | proved | not recorded |
| What `format_timestamp_style()` prints, `parse_timestamp()` reads back as the same time, to the second, or to the microsecond in the styles that print them | systemd.time(7), Parsing Timestamps | | `timestamp::format_timestamp_style`, `timestamp::parse_timestamp_in` | wanted | - |
| A timestamp's result grows with the clock it is read at: a later `now` never gives an earlier time | code only | | `timestamp::parse_timestamp_in` | wanted | - |
| An offset `parse_gmtoff()` accepts is at most 100 hours either way | code only | `timestamp::parse_gmtoff` | `timestamp::parse_gmtoff` | proved | not recorded |
