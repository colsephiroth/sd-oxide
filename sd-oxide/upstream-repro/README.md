# Reproducers for docs/upstream-issues.md

One script per entry of [`../docs/upstream-issues.md`](../docs/upstream-issues.md)
that has got as far as a reproducer. Each shows the problem from scratch on a
systemd build, so that an entry can be checked against a new version before
anybody is asked to look at it. Nothing here has been sent upstream.

## Running

    ./16-show-quota-usage.sh BUILD      # one reproducer
    ./run-all.sh BUILD                  # all of them, with a summary table
    ./run-all.sh BUILD LABEL            # also saves results/NN-name.LABEL.txt

`BUILD` is a meson build directory of the systemd tree to test, with at
least `ninja -C BUILD systemd systemd-executor systemctl systemd-analyze
systemd-escape` built (`meson setup BUILD -Dmode=release -Dtests=false` is
enough). An install prefix or `DESTDIR` works for the scripts that use
stock binaries only; 16 and 20 need the build directory.

Exit status and the last line of output:

| status | last line | meaning |
|---|---|---|
| 0 | `RESULT: present` | the bug shows on this build |
| 1 | `RESULT: absent` | the script ran, its controls behaved, the bug did not show |
| 2 | `RESULT: error …` | the script could not give a verdict (missing binary, failed compile, a control that misbehaved) |

`run-all.sh` exits 2 if any reproducer ended in `error`.

## What a script does

- Works in a fresh `mktemp -d` directory (below `$TMPDIR`), removed on exit.
  The unit path is `$SYSTEMD_UNIT_PATH` in that directory; `$HOME` and the
  `XDG_*` directories point there too, and every other environment variable
  is dropped.
- Runs only programs of `BUILD` (and coreutils). It never talks to a running
  systemd and reads none of the host's unit directories. `systemd --user
  --test` does read `/proc/self/mountinfo` and makes mount units of it, as
  any manager does; the scripts print only the sections of their own units.
- Prints each command and its output (`$S` stands for the scratch
  directory, `$BUILD` for the build), then a verdict. Every script has a
  control: the same thing done to a neighbouring input that is handled
  properly. If the control misbehaves the verdict is `error`.

Routes, in order of preference:

1. Stock command lines: `systemd-analyze --user verify`, `systemctl --global
   cat`, `systemd-escape`, and `systemd --user --test`, which loads
   `default.target` and what it wants, starts nothing, and dumps what the
   manager parsed. No root, no booted systemd.
2. `harness/user-manager.c` for what only a manager's D-Bus property getters
   reach (16 and 20): a user manager in test mode, as upstream's
   `test-load-fragment.c` makes one, that loads the units, listens on
   `$XDG_RUNTIME_DIR/systemd/private` and is read with `BUILD`'s own
   `systemctl --user show`. `lib.sh` compiles it against `BUILD`'s
   `libsystemd-core-*.so` and `libsystemd-shared-*.so` with the flags from
   `compile_commands.json`. On a booted system the same thing is seen with
   plain `systemctl`; the entries say how.

`lib.sh` holds what the scripts share; they are bash.

## What was tested

| | commit | date | build |
|---|---|---|---|
| v263 | `43cffb16c8` (tag `v263`) | 2026-12-17 | this tree, `meson setup build-v263 -Dmode=release -Dtests=false` |
| main | `d478e6a6fd` | 2026-12-20 | fresh clone of `github.com/systemd/systemd`, same options; 263 commits after v263 |

Run on 2026-12-20 on x86-64 Arch Linux in an unprivileged container (uid
1000, no systemd running), gcc, glibc. Transcripts are in `results/`.

| reproducer | entry | route | v263 | main `d478e6a6` | with `patches/` |
|---|---|---|---|---|---|
| `06-dropin-order-between-names` | 6 | stock | present | present | absent |
| `08-root-symlink-leaves-root` | 8 | stock | present | not run | no patch |
| `09-specifier-f-hashed-looking-name` | 9 | stock | present | present | absent |
| `13-invalid-utf8-line` | 13 | stock | present | present | absent |
| `16-show-quota-usage` | 16 | harness | present | present | absent |
| `17-parse-size-minus-after-vt` | 17 | stock | present | present | absent |
| `18-parse-size-overflow-fraction` | 18 | stock | present | present | absent |
| `19-pidfile-refused-path` | 19 | stock | present | present | absent |
| `20-watchdog-usec-before-start` | 20 | harness | present | present | absent |
| `21-verify-colon-in-unit-name` | 21 | stock | present | present | no patch |
| `28-id128-read-einval` | 28 | harness | present | present | no patch |
| `29-listen-fdnames-backslash` | 29 | stock and harness | present | present | no patch |
| `30-sd-bus-message-not-the-specification` | 30 to 35 | the build's `fuzz-bus-message` | present | not run (no test programs in the main build; same source) | no patch |
| `37-calendar-end-of-month-list` | 37 | stock | present | not run | no patch |
| `47-seat-get-sessions-uids-overflow` | 47 | `tools/oracle/login-oracle.c` | present | not run | no patch |

08 was written later, on 2026-12-22, and run only on a v263 build of this tree (configured
without `-Dsd-oxide=true`, root in a container); it has no transcript for main yet.

47 was written on 2026-12-22 and run only on a v263 build of this tree, as
root in a container; it has no transcript for main yet. It compiles
`tools/oracle/login-oracle.c` against the build's `libsystemd.so.0` and
needs a build directory.

28 and 29 were run on this tree's `build-ref` (v263 plus sd-oxide, configured
without `-Dsd-oxide=true`, so every function is upstream's C) and on the same
main build, in which `systemd-socket-activate` and `libsystemd.so.0` had to be
built for 29. Both link a few lines of C (`harness/id128-read.c`,
`harness/listen-names.c`) against a library of the build and need a build
directory.

30 was run on 2026-12-21 on the v263 build only (this tree without
`-Dsd-oxide=true`, Ubuntu 24.04, root in a container); main was read
(`0f21734f61`, the same lines in `chain_valid()`), not built.

## patches/

Candidate fixes against main at `d478e6a6fd`, one per entry (17 and 18
share one; 21 has none). They are there to show that the cause named in the entry is the
cause: with all of them applied the reproducers say `absent`
(`results/*.main-d478e6a6+patches.txt`), and `test-parse-util` and
`test-unit-name` pass with the cases the patches add. They are not applied to
this tree and have not been sent anywhere.
