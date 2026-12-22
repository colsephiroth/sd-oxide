# Properties of `path`

The columns and the statuses are explained in [README.md](README.md).

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| A component that is found lies inside the path and is 1 to 255 bytes long | code only | `path::find_first_component` | `path::find_first_component` | proved | not recorded |
| The last component that is found lies inside the path and is 1 to 255 bytes long | code only | `path::find_last_component` | `path::find_last_component` | proved | not recorded |
| A file name that is extracted lies inside the path and is 1 to 255 bytes long | code only | `path::extract_filename` | `path::extract_filename` | proved | not recorded |
| Taking the directory of a path fails only with `EINVAL`, `EADDRNOTAVAIL` or `EDESTADDRREQ` | code only | `path::extract_directory` | `path::extract_directory` | proved | not recorded |
| Simplifying twice is simplifying once; the result has no `//`, no `/./` and no trailing slash | code only | | `path::simplify` | wanted | - |
| A path that passes `path_is_normalized()` is unchanged by simplifying | code only | | `path::is_normalized`, `path::simplify` | wanted | - |
| A path starts with itself, and with each of its prefixes that ends at a component boundary | code only | | `path::startswith_at` | wanted | - |
| Of a path that `path_is_normalized()` accepts no component is `..`, no two slashes follow each other, and it is 1 to 4095 bytes long | code only | `path::is_normalized` | `path::is_normalized` | proved | not recorded |
| Simplifying makes no path longer, and leaves an absolute path absolute and a relative one relative | code only | `path::simplify` | `path::simplify` | proved | not recorded |
| A path a setting takes is absolute, or relative where the setting asks for that, has no `..` component, no `//`, and is no longer than what was written | code only | `path::check_setting` | `path::check_setting` | proved | not recorded |
