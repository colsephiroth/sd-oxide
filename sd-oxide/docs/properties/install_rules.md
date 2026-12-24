# Properties of `install_rules`

The columns and the statuses are explained in [README.md](README.md).

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| A unit is not reported as enabled, enabled at runtime or static by its symlinks unless a directory of the search path holds a symlink for it | code only | `install_rules::lemma_no_symlink_no_flag`, `install_rules::lemma_enabled_needs_symlink` | `install_rules::ScopeFindings::add`, `install_rules::ScopeFindings::state` | proved | 2026-12-24 04:21Z c87e655b1ef1 |
| With a root directory, the part of a path below it starts at a `/` inside the path | code only | `install_rules::skip_root` | `install_rules::skip_root` | proved | 2026-12-24 04:21Z 567da4b30863 |
| A name is a dependency directory's exactly when it ends in `.wants`, `.requires` or `.upholds`, and the suffix found is one of the three | code only | `install_rules::dependency_dir_suffix` | `install_rules::dependency_dir_suffix` | proved | 2026-12-24 04:21Z c2ee8b97c7ed |
| A unit's own name is always one of the names enabling gives it | code only | `install_rules::known_name` | `install_rules::known_name` | proved | 2026-12-24 04:21Z a29d1d12885c |
| A symlink that was found to be a mask counts as one whether its target is in the search path or not. That it leads to /dev/null or to an empty file is found by `install.rs`, outside the proof | code only | `install_rules::symlink_mode` | `install_rules::symlink_mode` | proved | 2026-12-24 04:21Z 474fc39a1eb3 |
| What stands in for a file while it is replaced has a name of at most 255 bytes, starts with `.#` and is in the same directory: there is no `/` in it unless the file's name has one | code only | `install_rules::temporary_name` | `install_rules::temporary_name` | proved | 2026-12-24 04:21Z db9bb702dddc |
| A symlink in the persistent configuration directory outweighs one in a runtime directory, and that one the vendor's | code only | | `install_rules::ScopeFindings::add`, `install_rules::ScopeFindings::state` | wanted | - |
