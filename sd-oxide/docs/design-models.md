# Design models

A design model is a small TLA+ specification of how a piece of the manager
is meant to behave, checked by TLC, written before the Rust of that piece.
It answers questions about the design ("does the order matter?") by trying
every case of a model small enough to try them all.

It is a pilot, with one model so far. It does not replace anything: the
Rust that follows is still proved with Verus where it is pure and compared
with systemd 263 by a differential test. A model is not the code. What
ties this one to the C code is that its functions are compared with the C
functions of a 263 build, value by value, and that every claim it checks
is quoted from upstream's source.

The models are in `models/`, one directory each. `tools/check-models.py`
runs them:

    TLA2TOOLS=/path/to/tla2tools.jar \
        SD_ORACLE_JOB_TYPE=build/sd-oxide-job-type-oracle tools/check-models.py

`TLA2TOOLS` defaults to `/opt/tla/tla2tools.jar`, where the development
image has it (TLC 2.19, from the TLA+ tools 1.7.4, pinned by SHA-256 in
`tools/dev/Dockerfile`; it needs a Java runtime). The oracle is built with
`tools/oracle/build-job-type-oracle.sh BUILD_DIR` from a 263 build, like
the unit oracle. Without `SD_ORACLE_JOB_TYPE` the comparison with the C
code is skipped and the table says so; with it, both sides have to have
all 297 values. `--mutants` plants changes in the model and expects each to
be noticed. A run of TLC is stopped after ten minutes and its step fails;
`--timeout SECONDS` changes that. The script is not a step of
`tools/gate.sh`.

## `models/job-merge`: two jobs for one unit

Upstream: `src/core/job.c`, `job_merging_table`, `job_type_lookup_merge()`,
`job_type_collapse()`, `job_type_merge_and_collapse()`.

`JobTypes.tla` has the table, with upstream's arithmetic for the index
into its lower triangle, and the three functions. The claims are
assumptions, which TLC checks when it loads the module, for all five types
that merge and all eight active states of a unit. Upstream's
`src/test/test-job-type.c` checks them for two states of a service.

| Claim | From | Holds |
|---|---|---|
| The table has an entry for every pair of different types | `assert_cc` in `job_type_lookup_merge()` | yes |
| A merge that is collapsed gives a type that can be merged again | the comment above the table: collapsing gets rid of `reload-or-start`, "which lies outside the lookup function's domain" | yes |
| Collapsing gives a type that can be in a transaction and changes none that can | `job_type_collapse()` | yes |
| "Merging is commutative" | the comment | yes |
| "A merged with A is simply A" | the comment | yes |
| "Merging is associative! A merged with B, and then merged with C is the same as A merged with the result of B merged with C." Read with failures: if one side cannot be merged, neither can the other | the comment | yes |
| "Mergeability is transitive! If A can be merged with B and B with C then A also with C." | the comment | yes |
| "if A merged with B cannot be merged with C, then either A or B cannot be merged with C either" | the comment | yes |
| What A or B can be merged with, A merged with B can be too | `test-job-type.c` | yes |
| Whether a merged type can be merged on does not depend on the state it was collapsed in | ours | yes |

`JobMerge.tla` merges up to four requested jobs for one unit in every
order. `nop` jobs are left out (they have a slot of their own), and so is
what becomes of a conflict: here it stays a conflict, whatever is merged
after it. Upstream does something else in each of the two places that
merge. A transaction drops one of the jobs or fails. `job_install()`
cancels the installed job and installs the new one in its place, so
`start` and then `stop` leaves `stop`, and `stop` and then `start` leaves
`start`. (A transaction in mode `fail` or `lenient`, or against an
`irreversible` job, does not get that far.) So the answers about an
installed job below are for requests that do not conflict with it.

| Question | Answer | Checked by |
|---|---|---|
| A transaction merges its jobs for a unit in the order of a list built from a hash map, in one go. Does that order change the job? | No. With the same state at every merge, every order gives the same job, or the same conflict | `JobMerge.cfg`, `OrderDoesNotMatter` |
| Can an order hide a conflict, or make one? | Not as long as a conflict stays one, as in a transaction before it is resolved. There is a conflict exactly when two of the requests do not merge with each other, whatever the order and the states | `ConflictIsBetweenTwoRequests`, both configurations |
| An installed job takes in later jobs as they are installed, and the unit can change state in between. Does the order matter then? | Yes, already without a conflict. `start`, `start`, `reload` with the unit active, then inactive, then active: merged as written the job is `reload`, with the last two swapped it is `start` | `JobMergeInstalledOrder.cfg`: TLC has to find a counterexample |
| How far can the result drift, if no two requests conflict? | Only between `start` and `reload`, and only when both were requested and `restart` was not. The job is always one that some single state would have given | `JobMergeInstalled.cfg`, `OnlyStartOrReloadIsOpen`, `OpenOnlyWithStartAndReload`, `SomeStateGivesTheSameJob` |

What this says for the job engine (U8):

- Within a transaction the types of a unit's jobs can be folded in any
  order: nothing has to reproduce the order of upstream's hash map to get
  the same type or the same conflict. Which job object survives the merge
  is another matter, and not modelled.
- Merging into an installed job has to happen when the new job is
  installed, with the unit's state at that moment. Putting several
  installs together and merging them later can give `start` where upstream
  gives `reload`, or the reverse.
- A new job that conflicts with the installed one replaces it: the
  installed one is finished as canceled, and later jobs merge into the new
  one. With a `stop` among the requests the order therefore decides far
  more than between `start` and `reload`: the last conflict settles what
  the later requests merge into. None of this is in the model.
- Whether two jobs conflict can be decided from their types alone.

The third answer is no finding against upstream: `job.h` says that
`reload-or-start` "can result from a merge during job installation, but
then it will immediately collapse into one of the two simpler types".

The `installed` configurations run with three jobs, since every
combination of states at every merge is tried. With four,
`JobMergeInstalled.cfg` was run once by hand: 41,941,440 distinct states,
no error, in ten minutes.

### What is not shown

- That the Rust of the job engine does what the model does. There is no
  such Rust yet.
- What becomes of the installed job at a conflict (see above).
- Anything about a job but its type: its state, its result, which of two
  merged jobs is kept, `irreversible`, `ignore_order`.
- More than four jobs. For the questions about order three are enough to
  show every effect found; that is an observation, not a proof.
