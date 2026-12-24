# Contributing to sd-oxide

sd-oxide is a Rust reimplementation of the systemd service manager, checked
piece by piece against systemd 263. This file is the standard every change
is held to, whoever writes it. The root `CLAUDE.md` holds the same rules in
the form the coding agents read; `README.md` and the files it links explain the tools named here.

Work is claimed and tracked in the
[GitHub project](https://github.com/users/colsephiroth/projects/2) and its
[issues](https://github.com/colsephiroth/sd-oxide/issues), one for each
task. Names such as U1 or L3 in commits and pull requests are the start of an
issue's title.

## Tasks

- **Claiming.** Pick an issue that is Ready in the project and has no
  assignee, and check that no open pull request already ports the same
  upstream file. Assign yourself and set it to In progress; if you cannot, say
  in a comment that you want it. The first claim on the issue holds. Have one
  claim at a time unless agreed; a claim with no pushed work for two weeks is
  free again. To share a large task, split it into sub-issues, one for each
  part and each naming its upstream files. Where a task has sub-issues, claim
  one of them and not the task itself.
- **Review.** When you take the pull request out of draft, set the task to
  Waiting for review. The reviewer sets In review on starting, and In progress
  again when asking for changes.
- **After the merge.** A pull request that finishes its issue says
  `Closes #NUMBER` in its description: the merge then closes the issue, and
  the project sets Done. One that leaves part of the issue says
  `Task: #NUMBER`, and no closing word (`Closes`, `Fixes`, `Resolves`) before
  the number there or in a commit message, since GitHub would close the issue
  all the same. After its merge, narrow the issue to what is left and correct
  its size, and if you are not going on with it, unassign yourself and set it
  to Ready. Close a task that has sub-issues by hand, once all of them are
  closed and nothing else is left in it.
- **New tasks.** Work uncovered on the way gets its own issue, with an `area:`
  and a `size:` label, and names in its text the tasks it depends on. The
  project adds it as Ready; set it to Blocked if it waits for another task.
- **Size** goes by the lines of upstream C in scope, from the port maps: S
  under 500, M up to 1500, L up to 5000, XL above. Without a line count, judge
  it.

Only people Cole invited can change the project itself, but whoever can label an
issue sets these fields of it with labels, spelled exactly like this:

| Label | Values |
|---|---|
| `status:` | `Ready`, `Blocked`, `In progress`, `Waiting for review`, `In review` |
| `area:` | `Unit files and manager`, `Public library`, `Upstream evidence`, `Tests and tooling`, `Specification and design` |
| `size:` | `S`, `M`, `L`, `XL` |

To claim issue 84, for example:

    gh issue edit 84 --add-assignee @me --add-label 'status:In progress' --remove-label status:Ready

or, in a session where only `gh api` works (a 404 from the second line means
that the issue had no such label):

    gh api repos/colsephiroth/sd-oxide/issues/84/assignees -f 'assignees[]=YOUR_LOGIN'
    gh api -X DELETE repos/colsephiroth/sd-oxide/issues/84/labels/status:Ready
    gh api repos/colsephiroth/sd-oxide/issues/84/labels -f 'labels[]=status:In progress'

Most issues have no such labels, and the project then keeps its own values;
removing a label changes nothing there. Use one label of each kind: with two,
the `sd-oxide board` workflow fails and says so. Once an issue has a label, change
the label and not the project, or the two disagree. A `status:` label on a
closed issue is ignored: if you reopen the issue, remove the label and add the
one that holds. The fields Dependencies and Pull requests are set on the project
only.

## What a change must be

1. **A port of named upstream code.** Read the C in this tree (`src/`, at
   v263) and the man pages; do not write from memory. Each ported function
   carries `// port: FILE FUNCTION [partial] [tested=TEST]`, and
   `tools/progress.py --write` regenerates the port maps from those lines.
2. **Proved where it is pure.** Parsing, formatting, validation and other
   logic without I/O goes inside `verus!{}` on byte slices, following
   `escape.rs` and `resolve.rs`. I/O stays in a thin layer outside.
   - No `assume`, no `admit`.
   - `external_body` only for a trusted primitive, and each one gets a
     `trusted` row in the module's property file.
   - Every function proved panic-free. Beyond that, state properties that
     do not restate the code (round trips, bounds, agreement with a rule
     in the documentation) in `docs/properties/<module>.md`, and prove
     them. A spec that mirrors the implementation does not count as a
     property.
   - Whoever reads a property and its specification against the C and the
     source it cites records that with `tools/progress.py --inspected`
     ([`docs/properties/README.md`](/sd-oxide/docs/properties/README.md),
     "Inspections"). Proofs passing is not an inspection.
   - Reusable primitives belong in `crates/sd-verified`.
3. **Differentially tested against 263.** Same input into upstream and into
   ours, compare the output. Generated inputs plus the corpus in `corpus/`
   where it applies. The oracle must be the 263 build, never the
   distribution's systemd. The result has to be 0 differences; a
   difference is either our bug or an upstream finding (see below), never
   an accepted failure.
4. **Free of `unsafe` outside the edge modules.** `unsafe` lives only in
   `crates/sd-oxide-ffi/src/cmem.rs` and `crates/libsystemd/src/cabi.rs`
   and `src/sys.rs`. There, every unsafe operation is wrapped in a safe
   function whose types and checks make a wrong call impossible, every
   block has a `// SAFETY:` comment naming the invariant, and there is no
   `pub unsafe fn` apart from `extern "C"` entry points (written with
   `shim!`). Everything else starts with `#![forbid(unsafe_code)]`.
5. **Unable to panic.** The workspace lints deny `unwrap`, `expect` and
   `panic!` outside tests. Return errors.
6. **Light on dependencies.** A new crate needs a reason written in the
   pull request.
7. **LGPL-2.1-or-later.**

## Documentation and upstream findings

The man pages are part of the specification. Where the code, the
documentation and observed behaviour disagree, add an entry to
`docs/upstream-issues.md` (read its evidence bar first) with status
`suspected` or `confirmed against 263`, and a reproducer under
`upstream-repro/` when you can. Reproducers never run against the host's
own systemd.

Nothing from this project is filed, commented on or posted at
systemd/systemd for now. Only Cole sets an entry to `ready to file`.

### Bugs that stay private

Some bugs in upstream's code could be used to do harm, and those get no entry
and no reproducer here:

- memory corruption, such as a read or write out of bounds or a use after free
- a crash or a hang that somebody else can cause, with a message, a file or an
  image they control
- writing or deleting outside the directory a command was given
- gaining privileges, or getting out of a sandbox
- anything you are not sure about
- anything where a model's safety guardrails stop the checking or verifying of
  it: leave it at that, and do not try the stopped step again in other words

This repository is public, and what is pushed stays readable even after it is
removed. So do not describe such a bug, or hint at it, in code, comments,
tests, commit messages, branch names, pull requests, reviews, issues,
`docs/upstream-issues.md` or `upstream-repro/`. Instead:

1. **Report it to Cole privately.** If Cole gave you a private place for these
   bugs, add it there. Otherwise send a
   [private report on `colsephiroth/sd-oxide`](https://github.com/colsephiroth/sd-oxide/security/advisories/new),
   or run `gh api --method POST
   repos/colsephiroth/sd-oxide/security-advisories/reports -f summary=TEXT
   -F description=@FILE`. Give the upstream file and function, the input, what
   happens and how you ran it. The security policy GitHub shows beside the form
   is upstream's: do not follow its links to systemd/systemd. If GitHub does
   not offer or accept the report, tell Cole outside GitHub, and do not open an
   issue to ask where to send it. A coding agent tells the person it works for
   first and sends the report with their yes.
2. **Keep it out of the change.** If code or a test would show the bug, do not
   push that part. Port the safe behaviour, leave out the case that shows the
   difference, and say what you left out in the private report, not in the
   pull request; here this comes before the rule that a pull request lists what
   was not tested. If the rest makes no sense without it, keep the branch on
   your machine until Cole has answered.
3. **If it is already public,** report that privately too and change nothing
   until Cole has answered. Editing or deleting it draws attention, and the
   history keeps it.

## Branches and pull requests

- `sd-oxide` is the main branch and the repository's default. `main` tracks
  upstream and is left alone.
- One short-lived branch and one pull request per area of work, against
  `sd-oxide`. Open it as a draft early, and name the issue of its task in
  the description: `Closes #NUMBER` if it finishes the issue, `Task: #NUMBER`
  if part of it is left ("After the merge", above).
- Do not push to `sd-oxide` directly. Do not amend, rebase or force-push a
  pushed branch; add commits.
- The pull request description lists what was tested and what was not.
- It leaves `stats/history.jsonl` and the "Status" section of `README.md`
  alone. They are refreshed after the merge, by whoever merged
  ([`docs/progress.md`](/sd-oxide/docs/progress.md), "Keeping the numbers current").
- Merges are merge commits.

## The gate

A pull request merges only when all of this passes on its head commit
(`tools/gate.sh` runs every row):

| Check | Command | Pass |
|---|---|---|
| Proofs | `tools/verus.sh` | 0 errors |
| Lints | `cargo clippy --all-targets` | no warnings |
| Tests and differentials | `cargo test --release` with every `SD_ORACLE_*` variable set to the 263 build ([`docs/testing.md`](/sd-oxide/docs/testing.md)) | all pass, 0 differences |
| Port maps | `tools/progress.py --check` | exit 0 |
| Links of `README.md` and this file, and its copy in `.github/` | `tools/readme-status.py --links` | exit 0 |
| Undefined behaviour | `tools/miri.sh` | exit 0 |
| Swapped C tests | upstream unit tests with `-Dsd-oxide=true` and without, when the change touches a swapped function or the C interface | same results both ways |

`tools/gate.sh` runs all of it and prints one table, a line per check, and
fails if any check does. It builds the 263 oracles it needs from the tree
into `build-gate/` and never uses the distribution's systemd.
`tools/gate.sh --quick` leaves out the swapped C tests, for a change that
does not touch them; `--help` lists the steps and the variables it reads.
The first full run took 6 minutes with 10 jobs on a 32-core machine, most
of it building systemd three times and running upstream's tests twice;
expect several times that on a laptop. `--quick` with the oracles already
built takes under a minute.

`.github/workflows/sd-oxide-gate.yml` runs the gate, without the `vm` step,
in the development container on every pull request into `sd-oxide`, on a
GitHub-hosted runner. It takes 13 to 20 minutes; the table is in the run's
summary and the logs of every step are its `gate-logs` artifact. It then
runs `tools/stats.sh`, whose rows are its `stats` artifact. That runs most of
the differential tests once more, many with fewer cases, and the check fails if
one of them does. The whole workflow runs again on `sd-oxide` after a merge.

Verus is pinned (see `tools/verus.sh`); use that release.

## The development container

`tools/dev/Dockerfile` is an image with everything the gate needs: the
compilers and libraries to build systemd, the pinned Verus with its Z3, the
Rust it runs on, the nightly for Miri, mkosi and QEMU. Nothing has to be
installed on the host but docker or podman.

    docker build -t sd-oxide-dev sd-oxide/tools/dev
    docker run --rm -it -v "$PWD":/src sd-oxide-dev sd-oxide/tools/gate.sh

from the root of a clone. With podman: `podman build` likewise, and
`podman run --rm -it --userns=keep-id -v "$PWD":/src:Z sd-oxide-dev
sd-oxide/tools/gate.sh`. The image's user has uid 1000; if yours differs,
build with `--build-arg UID=$(id -u)` so the container can write to the
clone.

The VM tests are not part of the gate: they are run by hand, on a machine
with KVM, and the `vm` step reports `skip`. To have the gate run a VM test,
name a program with `GATE_VM_TESTS` and pass the device in:

    docker run --rm -it -v "$PWD":/src --device /dev/kvm \
        --group-add "$(stat -c %g /dev/kvm)" -e GATE_VM_TESTS=/src/PROGRAM \
        sd-oxide-dev sd-oxide/tools/gate.sh

The image is reproducible as far as an image of a rolling distribution can
be: Arch has no versioned releases, so the base image is pinned by digest
and every package is installed from the
[Arch Linux Archive](https://archive.archlinux.org/) as it was on one day
(`ARCH_SNAPSHOT`), not from the current mirrors. Verus and rustup are
downloaded by version and checked against a SHA-256, the two Rust
toolchains are named by version and by date. Moving a pin is a change to
the Dockerfile, reviewed like any other.

The gate does not need the container: on a machine that has the tools,
run `tools/gate.sh` directly, with `VERUS` naming the `verus` binary and
`MIRI_TOOLCHAIN` as `tools/miri.sh` describes.

## Review

Every pull request is reviewed before it merges. One that does not come
from Cole's own sessions gets the full gate run on it and a code review
against this file, with the findings posted on the pull request, and it
merges only after it passes and Cole has approved that pull request.
