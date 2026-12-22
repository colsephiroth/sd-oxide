# Properties of `dropin`

The columns and the statuses are explained in [README.md](README.md).

| Property | Source | Proved by | Covers | Status |
|---|---|---|---|---|
| A drop-in is written directly into the unit's drop-in directory, whatever its name is: the path starts with the directory, then a slash, and has no slash after that | code only | `dropin::drop_in_file` | `dropin::drop_in_file` | proved |
| The only error for a drop-in's name is `EINVAL` | code only | `dropin::drop_in_file` | `dropin::drop_in_file` | proved |
| `xescape()` puts out only bytes it lets through and the bytes of `\xHH`, at most four for each byte | code only | `dropin::xescape` | `dropin::xescape` | proved |
| `cescape()` puts out printable ASCII only, between one and four bytes for each byte | code only | `dropin::cescape` | `dropin::cescape`, `dropin::cescape_char` | proved |
| A level is written as one to ten decimal digits | code only | `dropin::decimal` | `dropin::decimal` | proved |
| "Two words on the same line are joined": a line that ends in a backslash does not join the next when written, since a space follows the backslash | code only | | `dropin::unit_escape_line_continuations` | wanted |
| What `unit_escape_setting()` returns is read back as the string it was given, by the parser of the setting it was escaped for | code only | | `dropin::unit_escape_setting` | wanted |
| The decimal digits are those of the number | code only | | `dropin::decimal` | wanted |
