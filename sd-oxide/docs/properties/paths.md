# Properties of `paths`

The columns and the statuses are explained in [README.md](README.md).

`paths` (in `libsystemd`) is the pure part of sd-path, the two functions
`sd_path_lookup()` and `sd_path_lookup_strv()`: how a suffix is put behind
a directory, what a line of `user-dirs.dirs` says, and how a search list
is made of the values of the environment. The two tables in front of its
`verus!` block, which say where the directory or list of each type comes
from, are data and not proved; `path_differential` compares every type
with v263. Reading the environment, the user database and the files is
in `libsystemd::sd_path`, outside Verus.

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| A path with a suffix behind it is absolute after simplifying if and only if it was before | code only | `paths::simplify_keep` | `paths::simplify_keep` | proved | not recorded |
| Without a suffix, `NULL` or empty, the directory of a type is returned as it is, not simplified | sd-path.c, get_path_alloc | `paths::suffixed` | `paths::suffixed` | proved | not recorded |
| A suffix changes the entries of a search list and not their number, and without one (`NULL`) the list is returned as it is | sd-path.c, sd_path_lookup_strv | `paths::extended` | `paths::extended` | proved | not recorded |
| A directory that `user-dirs.dirs` gives as a path of its own is absolute ("Three syntaxes permitted: relative to $HOME, $HOME itself, and absolute path") | sd-path.c, from_xdg_user_dir | `paths::user_dir_line` | `paths::user_dir_line` | proved | not recorded |
| Where the variable of a search list is not set, the list is the compiled-in one, whole and in its order, behind at most one directory of the user's: the home variable if that is an absolute path, else the type's directory below `$HOME` if the type has one and `$HOME` is an absolute path | sd-path.c, search_from_environment | `paths::search_from_env` | `paths::search_from_env` | proved | not recorded |
| The default `$PATH` has four, three or two entries, as `/usr/sbin`, only `/usr/local/sbin`, or neither is a directory of its own | path-util.c, default_PATH | `paths::default_path` | `paths::default_path` | proved | not recorded |
| A list of one entry joined with colons is that entry, and an empty list the empty string | code only | `paths::join_colon` | `paths::join_colon` | proved | not recorded |
| A path with a suffix ends in a slash if the suffix ended in `/` or `/.`, unless a component is too long for a file name | path-util.c, path_simplify_full | | `paths::simplify_keep` | wanted | - |
| A list with its variable set is the entries of the value between colons, in order, with the empty ones dropped | code only | | `paths::search_from_env` | wanted | - |
