# Properties of `specifier`

The columns and the statuses are explained in [README.md](README.md).

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| `%%` stands for a single percent sign: expanding a string with every `%` doubled gives the string back, whatever the table and the facts, if it fits the limit | systemd.unit(5), Specifiers | `specifier::lemma_escape_roundtrip` | `specifier::escape`, `specifier::printf` | proved | not recorded |
| A successful expansion is never longer than the limit | code only | `specifier::lemma_printf_len` | `specifier::printf` | proved | not recorded |
| A string without `%` expands to itself | systemd.unit(5), Specifiers | `specifier::lemma_printf_no_percent` | `specifier::printf` | proved | not recorded |
| An expansion depends only on the facts its specifiers name | code only | | `specifier::printf`, `specifier::lookup` | wanted | - |
| Each specifier of the table in the man page is known to the unit table, and no other | systemd.unit(5), Specifiers | | `specifier::lookup` | wanted | - |
