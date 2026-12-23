# Properties of `cgroup`

The columns and the statuses are explained in [README.md](README.md).

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| A name that needs no escaping is a valid file name and does not start with `_` | `src/basic/cgroup-util.c`, comment in `cg_needs_escape()` | `cgroup::needs_escape` | `cgroup::needs_escape` | proved | not recorded |
| "The control group name must be usable as filename and avoid conflicts with the kernel's control group attribute files (i.e. cgroup.procs is not an acceptable name)": a name that is taken is a file name of at most 255 bytes without a slash, and starts neither with `_` nor `.` nor `cgroup.` | systemd.resource-control(5), DelegateSubgroup= | `cgroup::needs_escape` | `cgroup::needs_escape` | proved | not recorded |
| "Any name which might conflict with a kernel name or is prefixed with '_' is prefixed with a '_'": what `escape` gives is the name or `_` and the name, and is a valid file name | `src/basic/cgroup-util.c`, comment in `cg_escape()` | `cgroup::escape` | `cgroup::escape` | proved | not recorded |
| "When reading cgroup names it is sufficient to remove a single prefixing underscore if there is one": `unescape` of what `escape` gives is the name | `src/basic/cgroup-util.c`, comment in `cg_escape()` | `cgroup::escape`, `cgroup::lemma_unescape_escaped` | `cgroup::escape`, `cgroup::unescape` | proved | not recorded |
| The path up to a unit is a prefix of the path it was taken from | code only | `cgroup::path_get_unit_path`, `cgroup::path_get_user_unit_path` | `cgroup::path_get_unit_path`, `cgroup::path_get_user_unit_path` | proved | not recorded |
| The path below the root starts inside the path | code only | `cgroup::shift_path` | `cgroup::shift_path` | proved | not recorded |
| No name of the form CONTROLLER`.`… is taken for a control group | systemd.resource-control(5), DelegateSubgroup= | | `cgroup::needs_escape` | wanted | - |
| A name of the kernel's (`cgroup.*`, `CONTROLLER.*`, `tasks`, ...) never comes out of `escape` unprefixed | `src/basic/cgroup-util.c`, comment in `cg_escape()` | | `cgroup::escape` | wanted | - |
| `mask_from_string` of `mask_to_string` of a mask is the mask | code only | `cgroup::lemma_mask_roundtrip` | `cgroup::mask_to_string`, `cgroup::mask_from_string` | proved | not recorded |
| The unit `path_get_unit_full` gives is a valid unit name and not a slice; the slice `path_get_slice` gives is a valid slice name | systemd.slice(5); code | | `cgroup::path_get_unit_full`, `cgroup::path_get_slice` | wanted | - |
| `slice_to_path` of a slice is the path `path_get_slice` reads the slice back from | systemd.slice(5), "the name of the slice encodes the location in the tree" | | `cgroup::slice_to_path`, `cgroup::path_get_slice` | wanted | - |
