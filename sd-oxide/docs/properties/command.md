# Properties of `command`

The columns and the statuses are explained in [README.md](README.md).

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| "The first item becomes the command to execute, and the subsequent items the arguments": every command of a line has an `argv[0]`; a command has at most three arguments more than the value has bytes and a line one command more; a line that ended badly was logged about | systemd.service(5), Command lines | `command::parse_exec` | `command::parse_exec` | proved | not recorded |
| No argument holds a NUL byte | code only | | `command::parse_exec` | wanted | - |
| The path of a command is not empty | systemd.service(5), Command lines | | `command::parse_exec` | wanted | - |
| The loops end because each word takes at least a byte (today they are given a budget of one round per byte) | code only | | `command::parse_exec` | wanted | - |
