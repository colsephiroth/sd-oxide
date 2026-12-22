# Properties of `env`

The columns and the statuses are explained in [README.md](README.md).

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| "The names of the variables can contain ASCII letters, digits, and the underscore character. Variable names cannot be empty or start with a digit": a name is accepted exactly if that holds and it is at most `ARG_MAX` - 2 bytes long | systemd.exec(5), Environment= | `env::name_is_valid` | `env::name_is_valid` | proved | not recorded |
| No name has a `=` in it, so that nothing can be read both as a name and as an assignment | code only | `env::name_is_valid` | `env::name_is_valid` | proved | not recorded |
| "a variable name, followed by `=`, followed by its value": an assignment is accepted exactly if what stands before its first `=` is a name, what follows is UTF-8, and it is shorter than `ARG_MAX` | systemd.exec(5), UnsetEnvironment= | `env::assignment_is_valid` | `env::assignment_is_valid` | proved | not recorded |
| "This option may be specified more than once, in which case all listed variables will be passed": the names that were there stay, in their order | systemd.exec(5), PassEnvironment= and UnsetEnvironment= | `env::names_parse` | `env::names_parse` | proved | not recorded |
| "Takes a space-separated list of variable names", or "variable names or variable assignments": every word that is one once its specifiers are replaced is in the list, up to a word that cannot be read; every entry added is such a word, and they are in the order of the words | systemd.exec(5), PassEnvironment= and UnsetEnvironment= | `env::names_parse` | `env::names_parse` | proved | not recorded |
| No name is in the list twice | code only | `env::names_parse` | `env::names_parse` | proved | not recorded |
| "setting ExecSearchPath= to a value multiple times will append to the previous setting" | systemd.exec(5), ExecSearchPath= | `env::search_path_parse` | `env::search_path_parse` | proved | not recorded |
| "Takes a colon separated list of absolute paths": one absolute path without `..` for each entry between colons, in their order, up to a word that cannot be read; if fewer were added, the complaint is about the first entry that has none | systemd.exec(5), ExecSearchPath= | `env::search_path_parse` | `env::search_path_parse` | proved | not recorded |
