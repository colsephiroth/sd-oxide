# Testing against upstream

`tools/gate.sh` builds the 263 oracles into `build-gate/` and runs all the
tests below with them, as part of the gate (see "The gate" in
[`CONTRIBUTING.md`](../CONTRIBUTING.md)). To run them one by one:

    cargo test                                  # uses systemd-escape from $PATH
    SD_ORACLE_ESCAPE=/path/to/systemd-escape cargo test
    SD_ORACLE_SKIP=1 cargo test                 # no systemd on this machine
    SD_ORACLE_NAMES=names.txt cargo test --test name_differential
                                                # also compare a list of unit names
    SD_ORACLE_EXTRACT=build/sd-oxide-extract-word-oracle cargo test --test words_differential
    SD_ORACLE_CGROUP=build/sd-oxide-cgroup-oracle cargo test --test cgroup_differential
                                                # or SD_ORACLE_LIBSYSTEMD=build: the test builds its oracle
    SD_ORACLE_ANALYZE=build/systemd-analyze SD_ORACLE_SYSTEMCTL=build/systemctl \
        cargo test --test resolve_differential
    SD_ORACLE_ANALYZE=build/systemd-analyze cargo test --test calendar_differential
                                                # systemd-analyze calendar, under 23 values of TZ
    SD_ORACLE_TIME=build/sd-oxide-time-oracle cargo test --test time_differential
                                                # time spans and timestamps, under 14 values of TZ
    SD_ORACLE_TIME=build/sd-oxide-time-oracle cargo test --test tz_differential
                                                # localtime_r(), mktime() and the like against
                                                # glibc, in sequences of calls: the zones of
                                                # /usr/share/zoneinfo, TZ strings, generated
                                                # and damaged zone files
                                                # (both build the oracle from the build in
                                                # SD_ORACLE_LIBSYSTEMD if SD_ORACLE_TIME is unset)
    cargo test --test local_zone_changes        # when a new /etc/localtime is seen; no oracle
    SD_ORACLE_UNIT=build/sd-oxide-unit-oracle cargo test --test specifier_differential
                                                # SD_CORPUS=/path names another corpus
    SD_ORACLE_UNIT=build/sd-oxide-unit-oracle cargo test --test dropin_differential
    SD_ORACLE_UNIT=build/sd-oxide-unit-oracle SD_ORACLE_ANALYZE=build/systemd-analyze \
        SD_ORACLE_SYSTEMCTL=build/systemctl cargo test --test settings_differential
                                                # needs all three
    SD_ORACLE_ANALYZE=build/systemd-analyze cargo test --test condition_differential
    SD_ORACLE_SYSTEMCTL=build/systemctl cargo test --test install_differential
    tools/stats.sh && tools/stats.sh --show

The corpus of real unit files is `corpus/` (see its README); the corpus
halves of the specifier and settings tests and `tools/stats.sh` use it
unless `SD_CORPUS` names another directory of the same layout.

The settings test loads units into the oracle's manager, as the system and
as the user manager, and compares what 263's `systemctl show` prints for
them over the manager's private socket, the dependencies and conditions the
manager holds, and the file and line of every complaint of `systemd-analyze
verify` with its warnings about the entries of `.wants`, `.requires` and
`.upholds` directories, for generated units and for every unit of the
corpus, the enablement symlinks packages ship included. It also plants ten
kinds of bugs in our result and expects each to be noticed.

The drop-in test compares the escapes of a setting and the path of a
drop-in on generated strings, and then writes drop-ins: the oracle with
upstream's `write_drop_in()` and we with ours, each into its own copy of a
prepared directory below the temporary directory (nothing there, parts
there, a file or a symlink in the way, a file to replace, a default ACL),
under six umasks. The results and every name, kind, mode and content
afterwards have to agree. It writes nowhere else. The default ACLs are set
with Python; where that or the file system cannot do it, the test says so
and does without.

The condition test gives `systemd-analyze condition` and `sd-unit
condition` the same `Condition…=` and `Assert…=` lines, generated over a
scratch directory of files, links and sockets, os-release and machine-info
files named by `SYSTEMD_OS_RELEASE` and `SYSTEMD_ETC_MACHINE_INFO`, and
what this host is (its users, kernel, command line, CPUs), and compares
what each condition came to, the verdict and the exit status. It fails
unless every ported type came out both true and false, and it plants five
kinds of bugs and expects each to be noticed.

The oracle should be systemd 263. Older versions differ: 255 accepts `\x00`
in `systemd-escape --unescape`, for example. To build 263 oracles from this
tree:

    meson setup build -Dmode=release -Dtests=false
    ninja -C build systemd-escape systemd-analyze systemctl
    sd-oxide/tools/oracle/build-extract-word-oracle.sh build
    sd-oxide/tools/oracle/build-cgroup-oracle.sh build
    sd-oxide/tools/oracle/build-time-oracle.sh build
    sd-oxide/tools/oracle/build-unit-oracle.sh build

## In a virtual machine

Two manual tests boot a whole system. Neither is part of CI or of the gate.

- `tools/vm-test/`: a systemd built with `-Dsd-oxide=true` as PID 1 of a
  QEMU guest without KVM, about 110 commands, compared with a saved
  outcome. See "Booting it" in [`swapping.md`](swapping.md).
- [`tools/vm-test/mkosi/`](../tools/vm-test/mkosi/README.md): upstream's own
  integration tests (`test/integration-tests`), each in a KVM guest, on an
  image built with the option and on one without, and a comparison of the
  two. It needs a privileged pod and about four hours for the whole suite.
