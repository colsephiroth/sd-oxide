# Properties of `calendar`

The columns and the statuses are explained in [README.md](README.md).

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| A normalized chain is sorted by start, stop and repeat and has no two equal components; it holds every component given, normalized, and nothing else | code only | `calendar::normalize_chain` | `calendar::normalize_chain` | proved | not recorded |
| A normalized component is a single value or a range whose stop lies after its start; a range with a repetition value ends on a whole step, less than one step before the stop that was written ("ending at the end value the latest") | systemd.time(7), Calendar Events | `calendar::lemma_norm_component` | `calendar::normalize_chain` | proved | not recorded |
| Every component of a specification that is accepted lies in its field's range: years 1970 to 2199, months 1 to 12, days 1 to 31, or 1 to 28 counted from the end of the month, hours 0 to 23, minutes 0 to 59, less than 60 seconds; a range does not end before its first step | code only | `calendar::lemma_valid_bounds` | `calendar::chain_valid`, `calendar::calendar_spec_valid`, `calendar::calendar_spec_from_string` | proved | not recorded |
| A number of a component is the number its digits spell; of seconds, the fraction adds at most one second ("All fractions are rounded to 6 decimal places") | systemd.time(7), Calendar Events | `calendar::parse_component_decimal` | `calendar::parse_component_decimal` | proved | not recorded |
| "A date specification may use `~` to indicate the last day in a month", and values may be listed with commas: of a list of days counted from the end, the second value may be 25 at most, the third 22, three less for each further one (`*-*~27,28` is refused, `*-*~27..28` is not) | systemd.time(7), Calendar Events | | `calendar::chain_valid` | contradicted | not recorded |
| What `calendar_spec_to_string()` prints, `calendar_spec_from_string()` reads back as the same specification ("normalized form") | systemd.time(7), Calendar Events | | `calendar::calendar_spec_to_string`, `calendar::calendar_spec_from_string` | wanted | - |
| The next elapse lies after the time given and matches every field and the day of the week of the specification, and no time between the two does | systemd.time(7), Calendar Events | | `calendar::calendar_spec_next_usec_impl` | wanted | - |
| The expressions that are accepted are those of a grammar written next to the parser, and the specification returned is what the grammar says they mean | systemd.time(7), Calendar Events | | `calendar::calendar_spec_from_string` | wanted | - |
| The days of the week that are printed are the days that were given, as the shortest list of days and ranges | code only | | `calendar::calendar_spec_to_string` | wanted | - |
