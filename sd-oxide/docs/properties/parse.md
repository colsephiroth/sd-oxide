# Properties of `parse`

The columns and the statuses are explained in [README.md](README.md).

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| A boolean that is taken is one to five bytes long: nothing around the word is skipped or trimmed | systemd.syntax(7), Introduction | `parse::lemma_boolean_length` | `parse::parse_boolean` | proved | not recorded |
| A boolean that is taken starts with one of `1 0 y n t f o` in either case, and no word that means yes starts like one that means no (`on` and `off` share their `o`) | systemd.syntax(7), Introduction | `parse::lemma_boolean_first_byte` | `parse::parse_boolean` | proved | not recorded |
| ASCII case never matters to a boolean | code only | `parse::lemma_boolean_case` | `parse::parse_boolean` | proved | not recorded |
| "Boolean arguments ... can be written in various formats": the page names `1`, `yes`, `true`, `on` and `0`, `no`, `false`, `off`; the code also takes `y`, `t`, `n`, `f`, in any case (`RemainAfterExit=T`) | systemd.syntax(7), Introduction | | `parse::parse_boolean` | contradicted | not recorded |
| "All specified time values are meant to be added up": each further term can only raise a time span, and the sum stays below infinity, so nothing wraps around | systemd.time(7), Parsing Time Spans | `parse::lemma_terms_bounds` | `parse::parse_time` | proved | not recorded |
| A time span is at most 64 bits wide, and it is infinity only if it starts with the word `infinity` | code only | `parse::lemma_time_infinity` | `parse::parse_time` | proved | not recorded |
| "A stand-alone number specifies a time in seconds": digits alone are that number times the unit, or `-ERANGE` if that is above `INT64_MAX` or does not fit | systemd.syntax(7), Introduction | `parse::lemma_time_plain_number` | `parse::parse_time` | proved | not recorded |
| The syntax of "Parsing Time Spans" is all there is: the code also takes decimal fractions (`RestartSec=1.5h`) and `µs` with U+00B5, and refuses 2^63 microseconds and more | systemd.time(7), Parsing Time Spans | | `parse::parse_time` | contradicted | not recorded |
| A time span of several terms, or with a fraction, is the sum of its terms' values, stated without `terms_spec()` | systemd.time(7), Parsing Time Spans | | `parse::parse_time` | wanted | - |
| A longer time span is not a shorter time: adding a term never lowers the result (follows from the bounds for one call, not stated for two inputs) | code only | | `parse::parse_time` | wanted | - |
| What `format_timespan()` prints, `parse_time()` reads back as the same number | systemd.time(7), Description | | `parse::parse_time` | wanted | - |
| "If the value is suffixed with K, M, G or T, the specified memory size is parsed as Kilobytes, Megabytes, Gigabytes, or Terabytes (with the base 1024)": digits with one suffix, or none, are the number times the suffix's factor, or `-ERANGE` exactly when that does not fit 64 bits | systemd.resource-control(5), MemoryMin= | `parse::lemma_size_plain` | `parse::parse_size` | proved | not recorded |
| K, M, G and T are the suffixes of a memory size: the code also takes `P`, `E` and `B`, fractions (`MemoryLow=1.5G`) and sums whose suffixes fall (`1G 512M`, not `512M 1G`) | systemd.resource-control(5), MemoryMin= | | `parse::parse_size` | contradicted | not recorded |
| A size with a sign reads as the two's-complement wrap of the number written: behind a `\v`/`\f` that `isspace` skips but `WHITESPACE` does not, `-N` with no suffix is `0u64.wrapping_sub(N)` = `2^64 − N`. A fraction's value is `double` arithmetic, kept in the trusted `fraction_spec` (the `parse::fraction` row), so it is outside this proof | code only | `parse::lemma_size_signed` | `parse::parse_size` | proved | not recorded |
| Of a command's first word only prefix characters are taken, at most six and one for each prefix set; `+`, `!` and `!!` exclude each other; what is left starts with no prefix that could still be taken | systemd.service(5), Special executable prefixes | `parse::lemma_exec_prefix` | `parse::exec_prefix` | proved | not recorded |
| The prefixes of a state, written out and followed by a path, are read back as that state | code only | `parse::lemma_exec_prefix_round_trip` | `parse::exec_prefix` | proved | not recorded |
| `@`, `\|`, `-`, `:` and one of `+`/`!` "may be used together and they can appear in any order", with the same result | systemd.service(5), Special executable prefixes | | `parse::exec_prefix` | wanted | - |
| The parameter of a condition starts inside the value, after at most a `\|` and then a `!` | systemd.unit(5), Conditions and Asserts | `parse::lemma_condition_prefix` | `parse::condition_prefix` | proved | not recorded |
| A command separator is only found where the bytes `;` or `\;` are | systemd.service(5), Command lines | `parse::lemma_exec_separator` | `parse::exec_separator` | proved | not recorded |
| Decimal digits without a sign or a zero in front are read as the number they spell, or `-ERANGE` exactly when that is above the bound | code only | `parse::safe_atou` | `parse::safe_atou` | proved | not recorded |
| The same for every other spelling: signs, prefixes, other bases (today: no panic, and a result within the bounds given) | code only | | `parse::safe_atou`, `parse::safe_atoi`, `parse::parse_mode` | wanted | - |
| The fraction of a size (`1.5G`) is what upstream's `double` arithmetic makes of it; the specification only names that value (`fraction_spec()`), and the code that computes it is outside the proofs | code only | | `parse::fraction` | trusted | not recorded |
| A user id that is read is never one of the two that mean "no user", 65535 and 4294967295 | code only | `parse::parse_uid` | `parse::parse_uid` | proved | not recorded |
| A host name is accepted exactly when it is made of labels of letters, digits and inner hyphens with single dots between and has at most 64 bytes | code only | | `parse::hostname_is_valid` | wanted | - |
