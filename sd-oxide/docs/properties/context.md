# Properties of `context`

The columns and the statuses are explained in [README.md](README.md).

| Property | Source | Proved by | Covers | Status |
|---|---|---|---|---|
| A list of names gives the bit of each name that is in it and no other, whatever the order and however often a name comes; a word that is no name is noticed | code only | `context::listed_flags` | `context::listed_flags` | proved |
| Only the twelve secure bits can be set | systemd.exec(5), SecureBits= | `context::secure_bits_from_string` | `context::secure_bits_from_string` | proved |
| "This option may appear more than once, in which case the secure bits are ORed": the last assignment replaces what was there (docs/upstream-issues.md, 47) | systemd.exec(5), SecureBits= | | `context::secure_bits_from_string` | contradicted |
| "Takes a whitespace-separated combination of mapping type names or numbers": every type that is named is in the mask, whatever stands before and after it, `all` puts every type in and `default` the kernel's own choice | systemd.exec(5), CoredumpFilter= | `context::coredump_mask` | `context::coredump_mask` | proved |
| A bit of the mask that no word asked for is not set | systemd.exec(5), CoredumpFilter= | | `context::coredump_mask` | wanted |
| Setting the level of a syslog priority leaves its facility alone, setting the facility leaves the level alone, and each reads back as what it was set to | systemd.exec(5), SyslogFacility= and SyslogLevel= | `context::lemma_syslog_priority` | `context::set_syslog_level`, `context::set_syslog_facility`, `context::format_syslog_parts` | proved |
| "an integer between 1 (lowest priority) and 99 (highest priority)" for the real-time policies: those two have the range 1 to 99, every other policy allows only 0, and the priority after a change of policy lies within that range, unchanged where it was in it already | systemd.exec(5), CPUSchedulingPriority= | `context::sched_priority_range`, `context::clamp_priority` | `context::sched_priority_range`, `context::clamp_priority` | proved |
| A weight is 1 to 10000; anything else that is taken is no text at all, for no weight, or for the CPU the word `idle` | systemd.resource-control(5), CPUWeight= and IOWeight= | `context::cg_weight_parse` | `context::cg_weight_parse` | proved |
| `CPUQuota=N%` is N hundredths of a second of CPU time in a second, for every N above 0 that fits; no quota is taken that is zero or infinite | systemd.resource-control(5), CPUQuota= | `context::cpu_quota_parse` | `context::cpu_quota_parse` | proved |
| "Must be set to either empty or a value of at least 1s", and never infinity | systemd.resource-control(5), ManagedOOMMemoryPressureDurationSec= | `context::managed_oom_duration_parse` | `context::managed_oom_duration_parse` | proved |
| The number that marks "no size" is never taken as the size of a quota | code only | `context::exec_quota_parse` | `context::exec_quota_parse` | proved |
| No table has a name twice, so that a name stands for one thing (the proofs know the length of a byte string and not its bytes) | code only | | `context::listed_flags` | wanted |
| "Prepending the list with a single tilde character (~) inverts the effect": a list with `~` only takes flags away, from those set before or from the default, and one without only adds to those set before; a boolean is all of them or none | systemd.service(5), RefreshOnReload= | `context::refresh_on_reload_parse` | `context::refresh_on_reload_parse` | proved |
| The names shown for a set of flags are read back as these flags | code only | | `context::refresh_on_reload_to_strv` | wanted |
| "two expressions are supported": `…/NAME.v`, and `….v/NAME` with a triple underscore in the final component; no other path has versions | systemd.v(7), Description | `context::path_uses_vpick` | `context::path_uses_vpick` | proved |
| A name that is taken for a log namespace has only letters, digits and `:-_.@`, is the instance of a unit name, and leaves room in a file name of 255 bytes for a machine ID and a dot | systemd.exec(5), LogNamespace= | `context::log_namespace_name_valid` | `context::log_namespace_name_valid` | proved |
| "x86-64 systems support the x86-64 and x86 personalities but no others", and so for the other architectures | systemd.exec(5), Personality= | | `context::personality_is_known` | wanted |
| "If the special value infinity is specified, no concurrency limit is enforced": `infinity` and no text at all are no limit, and decimal digits are the number they spell, or `-ERANGE` above 2^32-1 | systemd.slice(5), ConcurrencyHardMax= | `context::concurrency_max_parse` | `context::concurrency_max_parse` | proved |
| Every rule that is taken from `OOMRules=` can name a file: no slash, no control character, quote, backslash or glob character, at most 255 bytes | code only | `context::oom_rules_parse` | `context::oom_rules_parse` | proved |
| The path of the root control group is cut out of one line of `/proc/1/cgroup`, right after a colon | cgroups(7), /proc/PID/cgroup | `context::cgroup_root` | `context::cgroup_root` | proved |
| A host has the memory controller exactly when the word `memory` is on the first line of `cgroup.controllers` | code only | `context::has_memory_controller`, `cgroup::mask_from_string` | `context::has_memory_controller`, `cgroup::mask_from_string` | proved |
