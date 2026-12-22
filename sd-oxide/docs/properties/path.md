# Properties of `path`

The columns and the statuses are explained in [README.md](README.md).

| Property | Source | Proved by | Covers | Status |
|---|---|---|---|---|
| A component that is found lies inside the path and is 1 to 255 bytes long | code only | `path::find_first_component` | `path::find_first_component` | proved |
| The last component that is found lies inside the path and is 1 to 255 bytes long | code only | `path::find_last_component` | `path::find_last_component` | proved |
| A file name that is extracted lies inside the path and is 1 to 255 bytes long | code only | `path::extract_filename` | `path::extract_filename` | proved |
| Taking the directory of a path fails only with `EINVAL`, `EADDRNOTAVAIL` or `EDESTADDRREQ` | code only | `path::extract_directory` | `path::extract_directory` | proved |
| Simplifying twice is simplifying once; the result has no `//`, no `/./` and no trailing slash | code only | | `path::simplify` | wanted |
| A path that passes `path_is_normalized()` is unchanged by simplifying | code only | | `path::is_normalized`, `path::simplify` | wanted |
| A path starts with itself, and with each of its prefixes that ends at a component boundary | code only | | `path::startswith_at` | wanted |
