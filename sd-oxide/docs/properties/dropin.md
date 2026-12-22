# Properties of `dropin`

The columns and the statuses are explained in [README.md](README.md).

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| A drop-in is written directly into the drop-in directory of its unit, whatever its name is: the path is `DIR/UNIT.d`, made of the directory and the unit that were given, then a slash, then one file name. That has no slash and no NUL byte, ends in `.conf` and has something in front of it, so it is neither empty nor `.` nor `..` | code only | `dropin::drop_in_file` | `dropin::drop_in_file` | proved | not recorded |
| The only error for a drop-in's name is `EINVAL` | code only | `dropin::drop_in_file` | `dropin::drop_in_file` | proved | not recorded |
| `xescape()` puts out only bytes it lets through and the bytes of `\xHH`, at most four for each byte | code only | `dropin::xescape` | `dropin::xescape` | proved | not recorded |
| `cescape()` puts out printable ASCII only, between one and four bytes for each byte | code only | `dropin::cescape` | `dropin::cescape` | proved | not recorded |
| The file name of a drop-in with a level starts with the decimal digits of that level, without zeros in front, and a dash | code only | `dropin::drop_in_file`, `sd_verified::num::lemma_digits_round_trip` | `dropin::drop_in_file` | proved | not recorded |
| "Two words on the same line are joined": a line that ends in a backslash does not join the next when written, since a space follows the backslash | code only | | `dropin::unit_escape_line_continuations` | wanted | - |
| What `unit_escape_setting()` returns is read back as the string it was given, by the parser of the setting it was escaped for | code only | | `dropin::unit_escape_setting` | wanted | - |
