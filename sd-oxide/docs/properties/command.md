# Properties of `command`

The columns and the statuses are explained in [README.md](README.md).

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| "The first item becomes the command to execute, and the subsequent items the arguments": every command of a line has an `argv[0]`; a command has at most three arguments more than the value has bytes and a line one command more; a line that ended badly was logged about | systemd.service(5), Command lines | `command::parse_exec` | `command::parse_exec` | proved | not recorded |
| No argument holds a NUL byte, provided no specifier expands to a value that contains one. Splitting and unescaping never add a NUL (v263 refuses `\x00`, `\000`, `\u0000`, `\U00000000`); a NUL can reach an argument only through a specifier's `Facts` value, which the model leaves unconstrained (`specifier::facts_no_nul`). Unconditionally the claim is false, e.g. `ExecStart=/bin/echo %m` when the machine-id `Facts` value holds a `\0`. | code only | `command::parse_exec` | `command::parse_exec` | proved | not recorded |
| The path of a command is not empty | systemd.service(5), Command lines | `command::parse_exec` | `command::parse_exec` | proved | not recorded |
| The loops end because each word takes at least a byte: whenever `extract_first_word()` returns a word the cursor strictly advances, so the budget of one round per byte of the value is never exhausted before the input is | code only | `command::next_word` | `command::next_word` | proved | not recorded |
