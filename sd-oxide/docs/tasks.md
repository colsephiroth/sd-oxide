# Tasks open to be claimed

Larger pieces of the remaining work, each sized for one or a few pull
requests. Sizes are upstream C in scope, from `port-map.tsv` and
`port-map-libsystemd.tsv` at the time of writing (function count, lines).

**To claim one:** open a draft pull request against `sd-oxide` that puts
your GitHub name in the task's "Claimed by" cell, then keep working on that
branch or on follow-up branches. One claim per person at a time unless
agreed. A claim with no pushed work for two weeks is free again.

Every task ends at the same bar: the standard and the gate in
[`../CONTRIBUTING.md`](../CONTRIBUTING.md), with `// port:` annotations, a
property file for each new module, and a differential test at 0
differences. "Oracle" below names what the differential test compares
against, always from the 263 build.

## In progress (not claimable)

| Work | Who |
|---|---|
| sd-bus message marshalling (signatures, wire parser, builder, C ABI) | Cole's sessions |
| mkosi integration tests with the option on and off | Cole's sessions |

## Unit files and the manager

| # | Task | Size | Oracle | Depends on | Claimed by |
|---|---|---|---|---|---|
| U1 | **Remaining `[Service]` settings.** 209 of 304 parse today; add the other 95 and `Tags=` in `[Unit]`, with their parsers in `parse.rs` or new verified modules. | rest of `load-fragment.c` (169 fn, 5587 lines; 68 ported) | `systemctl show` through `sd-oxide-unit-oracle`, as `settings_differential.rs` does | none | |
| U2 | **Other unit types' sections:** `[Socket]`, `[Timer]`, `[Mount]`, `[Automount]`, `[Swap]`, `[Path]`, `[Slice]`, `[Scope]`. Extend the generated settings table and the typed settings. | same table; shares parsers with U1 | same as U1 | coordinate with U1 on shared parsers | |
| U3 | **Time expressions in local time.** `OnCalendar=` parses, normalises, prints and finds its next elapse (`calendar.rs`), and time spans and timestamps are printed and parsed (`timestamp.rs`), all in UTC. Open: local time and named zones, which need a reader for TZif files and glibc's `mktime()` and `localtime_r()` on top of it (`mktime_or_timegm_usec()`, `localtime_or_gmtime_usec()`, the `tm_isdst` handling of `find_next()` and of `parse_timestamp_impl()`, the zone name `format_timestamp_style()` prints). The oracle's C library is glibc 2.39, whose `mktime()` starts each search from the offset the last call found (a static variable in `time/mktime.c`), so for a local time that exists twice or not at all the answer can depend on the calls before it: port `__mktime_internal()`, `tzfile.c` and `tzset.c` with that state, and compare call sequences, not single calls. Its own pull request; wiring `OnCalendar=` into `[Timer]` (with U2). | rest of `calendarspec.c` (34 fn, 1098; 31 ported, 7 of them for UTC only), `time-util.c` (56 fn, 1345; 14 ported, 5 of them for UTC only) | `systemd-analyze calendar` and `tools/oracle/time-oracle.c` with `TZ` set | none | Cole's sessions (branch `claude/kind-brahmagupta-lcf5ej`) |
| U4 | **Conditions and asserts:** parsing every `Condition*=`/`Assert*=`, and evaluating the ones that are pure or read only files. | `condition.c` (64 fn, 1123) | `systemd-analyze condition`, `systemctl show` | none | |
| U5 | **Drop-ins, completed:** `unit.d/*.conf`, type-level and prefix drop-ins, `.wants`/`.requires` directories, merge order. | `dropin.c` (11 fn, 341; 3 ported), `load-dropin.c` (3 fn, 105) | `systemctl cat`, `systemctl show` with `--root` | none (upstream-issues entry 6 is in this code) | |
| U6 | **Install logic:** enable, disable, preset, mask, link, `is-enabled`, against a root directory. | `install.c` (121 fn, 3679; 1 ported) | `systemctl --root=DIR enable/…` and the resulting tree | none | |
| U7 | **cgroup path helpers:** path building, escaping, slice-to-path, unit-from-path, controller names. Pure parts first. | `cgroup-util.c` (92 fn, 1368; 3 ported) | a small oracle program like `tools/oracle/extract-word-oracle.c` | none | |
| U8 | **Jobs and transactions:** the job types, merging, cycle breaking and ordering of a transaction over a unit graph, as a pure model first. | `job.c` (54 fn, 1164), `transaction.c` (32 fn, 894), `unit-dependency-atom.c` | `systemd-analyze verify`, `systemctl list-jobs` under the unit oracle | talk to Cole first: this fixes the shape of the manager core | |

## The public library (`libsystemd.so.0`)

Each of these adds to `crates/libsystemd` behind the existing C ABI
(`cabi.rs`, `sys.rs`, `tools/check-libsystemd-abi.sh`), with pure logic in
`sd-verified` or a verified module.

| # | Task | Size | Oracle | Depends on | Claimed by |
|---|---|---|---|---|---|
| L1 | **sd-json:** parser, builder, formatter, variant accessors. | 256 fn, 6589 lines | `tools/oracle/libsystemd-driver.c` extended to round-trip JSON through 263 | none | |
| L2 | **sd-varlink:** message framing and IDL validation first, then client and server. | 278 fn, 6002 lines | driver against 263's `varlinkctl` and a 263 server | L1; L3 for the asynchronous parts | |
| L3 | **sd-event:** event loop with io, time, signal, child, defer and exit sources and priorities. | 255 fn, 4595 lines | a driver that runs the same scripted sources against both libraries and compares dispatch order | none | |
| L4 | **sd-login:** the query functions that read `/run/systemd/{sessions,seats,users,machines}` and cgroup paths. | 79 fn, 1007 lines | driver with a fake `/run` tree, both libraries | U7 helps for the cgroup-based calls | |
| L5 | **sd-journal reading:** the journal file format reader, iteration, seeking, matches. No writing. | 384 fn, 9928 lines (plus `compress.c`) | `journalctl -o export`/`json` from 263 over fixed journal files | none; a large task, split by stage | |
| L6 | **sd-device:** enumeration and properties from sysfs and the udev database. | 272 fn, 4600 lines | driver with a fake `/sys` tree | none | |
| L7 | **sd-bus beyond messages:** connection setup, authentication, matching, tracking, the vtable dispatcher. | rest of 650 fn, 15444 lines | the unit oracle's private bus | the message layer merging; L3 | |

## Evidence for upstream findings

No filing; these only raise entries in `docs/upstream-issues.md` to the
evidence bar.

| # | Task | Depends on | Claimed by |
|---|---|---|---|
| E1 | A reproducer for entry 8 (`unit_file_build_name_map()` and the root directory). | none | |
| E2 | A candidate patch for entry 21 under `upstream-repro/patches/`, tested on v263 and on main. | none | |
| E3 | Check the documentation-only entries 22 to 27 against current main and batch them into one write-up. | none | |
| E4 | Entry 30 (`~` with a list in a calendar expression): search upstream's tracker, build current main and run `upstream-repro/30-calendar-end-of-month-list.sh` on it, and prove the two `wanted` rows of `docs/properties/calendar.md` (printing parses back; the next elapse is the earliest match). | none | |
