# Properties of `cpu_set`

The columns and the statuses are explained in [README.md](README.md).

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| "CPU ranges are specified by the lower and upper CPU indices separated by a dash": adding a range puts every number from the lower to the upper one into the set, takes none out, and puts nothing else in | systemd.exec(5), CPUAffinity= | `cpu_set::CpuSet::add_range` | `cpu_set::CpuSet::add_range` | proved | not recorded |
| "This option may be specified more than once, in which case the specified CPU affinity masks are merged": the union has every number of both sets and no other | systemd.exec(5), CPUAffinity= | `cpu_set::CpuSet::add_set` | `cpu_set::CpuSet::add_set` | proved | not recorded |
| What is allocated only grows, in whole words of 64 bits, never past 8192; a number of 8192 or more is refused and changes nothing | code only | `cpu_set::CpuSet::realloc`, `cpu_set::CpuSet::add_range` | `cpu_set::CpuSet::realloc`, `cpu_set::CpuSet::add_range` | proved | not recorded |
| The ranges written are the set: every number of the set is in exactly one and no other number is, they rise, and no two touch | code only | `cpu_set::CpuSet::ranges` | `cpu_set::CpuSet::ranges` | proved | not recorded |
| The bytes on D-Bus are the set: bit `i % 8` of byte `i / 8` is there exactly when `i` is in the set | code only | `cpu_set::CpuSet::to_bytes` | `cpu_set::CpuSet::to_bytes` | proved | not recorded |
| A range that is written, `a` or `a-b`, is read back as that range, for every two 32 bit numbers | code only | `cpu_set::parse_range` | `cpu_set::parse_range` | proved | not recorded |
| A whole set that is written as ranges is read back as that set | code only | | `cpu_set::CpuSet::to_range_string`, `cpu_set::parse_cpu_set` | wanted | - |
| Every number of a set that was read is in a range the text names | code only | | `cpu_set::parse_cpu_set` | wanted | - |
