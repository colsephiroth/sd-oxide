# Properties of `cpu_set`

The columns and the statuses are explained in [README.md](README.md).

| Property | Source | Proved by | Covers | Status |
|---|---|---|---|---|
| "CPU ranges are specified by the lower and upper CPU indices separated by a dash": adding a range puts every number from the lower to the upper one into the set, takes none out, and puts nothing else in | systemd.exec(5), CPUAffinity= | `cpu_set::CpuSet::add_range` | `cpu_set::CpuSet::add_range` | proved |
| "This option may be specified more than once, in which case the specified CPU affinity masks are merged": the union has every number of both sets | systemd.exec(5), CPUAffinity= | `cpu_set::CpuSet::add_set` | `cpu_set::CpuSet::add_set` | proved |
| What is allocated only grows, in whole words of 64 bits, never past 8192; a number of 8192 or more is refused and changes nothing | code only | `cpu_set::CpuSet::realloc`, `cpu_set::CpuSet::add_range` | `cpu_set::CpuSet::realloc`, `cpu_set::CpuSet::add_range` | proved |
| Every range that is written lies within the set, its start at or before its end | code only | `cpu_set::CpuSet::ranges` | `cpu_set::CpuSet::ranges` | proved |
| The ranges written are the set: every number of the set is in exactly one, they rise, and no two touch | code only | | `cpu_set::CpuSet::ranges` | wanted |
| The bytes on D-Bus are the set: bit `i % 8` of byte `i / 8` is there exactly when `i` is in the set | code only | | `cpu_set::CpuSet::to_bytes` | wanted |
