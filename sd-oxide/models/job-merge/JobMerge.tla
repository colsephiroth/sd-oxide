------------------------------ MODULE JobMerge ------------------------------
(***************************************************************************)
(* SPDX-License-Identifier: LGPL-2.1-or-later                              *)
(*                                                                         *)
(* Jobs for one unit, merged one after the other in an order nobody       *)
(* chose. The question is what the claims of JobTypes.tla buy: does the   *)
(* job that results depend on the order?                                   *)
(*                                                                         *)
(* Two places in v263 merge like this. A transaction merges all its jobs  *)
(* for a unit in the order of a list built from a hash map                 *)
(* (transaction_merge_jobs() in src/core/transaction.c), in one go, so    *)
(* the unit's state is the same for all of them: StateMayChange = FALSE.   *)
(* A job that is installed merges every later one for its unit into       *)
(* itself when that one is installed (job_merge_into_installed() in       *)
(* src/core/job.c), and the unit can change state in between:              *)
(* StateMayChange = TRUE.                                                  *)
(*                                                                         *)
(* The requests and the state the unit has at each merge are chosen at    *)
(* the start, every combination of them. Which request each merge takes   *)
(* is left open. So an invariant about the finished job that names the    *)
(* written order compares every order with that one, under the same       *)
(* states.                                                                 *)
(*                                                                         *)
(* Left out: "nop" jobs, which have a slot of their own and merge with     *)
(* nothing; everything else about a job but its type; and what happens to  *)
(* a conflict. Here a conflict stays one, whatever is merged after it. In  *)
(* v263 a transaction drops a job or fails. job_install() does neither: it *)
(* cancels the installed job and installs the new one in its place, so     *)
(* "start" and then "stop" leaves "stop", and the other way round "start". *)
(* With StateMayChange = TRUE the model is therefore the installed job     *)
(* only as long as no request conflicts with it. After a conflict the      *)
(* merging starts again from the request that conflicted.                  *)
(***************************************************************************)
EXTENDS JobTypes, FiniteSets

CONSTANTS
    MaxJobs,        \* the most jobs requested for the unit
    StateMayChange  \* whether the unit changes state between two merges

ASSUME MaxJobs \in Nat \ {0}
ASSUME StateMayChange \in BOOLEAN

VARIABLES
    requests,  \* the types requested, in the order they would be merged
               \* if nothing shuffled them; fixed from the start
    states,    \* states[k]: the unit's state when the k-th merge happens,
               \* whichever request that merge takes; fixed from the start
    todo,      \* which requests are not merged yet
    job        \* the job so far: NoJob, a type, or Conflict

vars == <<requests, states, todo, job>>

NoJob == "no job"
Conflict == "conflict"

(* The same state at every step.                                           *)
Always(s, n) == [k \in 1..n |-> s]

Init ==
    /\ requests \in UNION {[1..n -> MergingTypes] : n \in 1..MaxJobs}
    /\ states \in IF StateMayChange
                  THEN [DOMAIN requests -> UnitStates]
                  ELSE {Always(s, Len(requests)) : s \in UnitStates}
    /\ todo = DOMAIN requests
    /\ job = NoJob

(* One merge of a job x, or none yet, with a request of type t in state s. *)
(* The first request is taken as it is: a type that depends on the state   *)
(* is collapsed before it gets here. A conflict stays one.                 *)
Step(x, t, s) ==
    IF x = NoJob THEN t
    ELSE IF x = Conflict THEN Conflict
    ELSE LET m == MergeAndCollapse(x, t, s) IN IF m = None THEN Conflict ELSE m

(* The job takes in request i, as the next merge.                          *)
Merge(i) ==
    /\ i \in todo
    /\ todo' = todo \ {i}
    /\ job' = Step(job, requests[i], states[Len(requests) - Cardinality(todo) + 1])
    /\ UNCHANGED <<requests, states>>

Next == \E i \in todo : Merge(i)

Spec == Init /\ [][Next]_vars

-----------------------------------------------------------------------------
TypeOK ==
    /\ DOMAIN states = DOMAIN requests
    /\ \A k \in DOMAIN states : states[k] \in UnitStates
    /\ todo \subseteq DOMAIN requests
    /\ job \in MergingTypes \cup {NoJob, Conflict}
    /\ (job = NoJob) = (todo = DOMAIN requests)

(* The first n requests merged in the order they are written, the k-th    *)
(* merge in state st[k].                                                   *)
RECURSIVE InOrder(_, _, _)
InOrder(r, n, st) ==
    IF n = 0 THEN NoJob ELSE Step(InOrder(r, n - 1, st), r[n], st[n])

Done == todo = {}
Merged == DOMAIN requests \ todo

(* There is a conflict as soon as, and only if, two of the requests       *)
(* merged so far do not merge with each other: no order hides one or      *)
(* makes one, and neither does the unit's state.                           *)
ConflictIsBetweenTwoRequests ==
    (job = Conflict) = (\E i, j \in Merged : ~Mergeable(requests[i], requests[j]))

(* In whatever order the requests were merged, the job is the one the     *)
(* written order gives with the same state at each step. Holds while the  *)
(* state stays the same; see JobMergeInstalledOrder.cfg for when it does  *)
(* not.                                                                    *)
OrderDoesNotMatter ==
    Done => job = InOrder(requests, Len(requests), states)

(* When the state changes in between, the job is still one that some      *)
(* state alone would have given.                                           *)
SomeStateGivesTheSameJob ==
    Done => \E s \in UnitStates :
        job = InOrder(requests, Len(requests), Always(s, Len(requests)))

(* Without a conflict, the only choice the states and the order make       *)
(* together is between "start" and "reload". With one, the job is Conflict *)
(* here for every order and state; what job_install() leaves then depends  *)
(* on the order and is not in the model.                                   *)
OnlyStartOrReloadIsOpen ==
    Done => \A s \in UnitStates :
        LET other == InOrder(requests, Len(requests), Always(s, Len(requests)))
        IN  job = other \/ {job, other} = {"start", "reload"}

(* And that choice is open only when both were requested, with nothing    *)
(* that settles it: "restart" wins over both, and "stop" conflicts, which  *)
(* ends the comparison here (see above).                                   *)
OpenOnlyWithStartAndReload ==
    Done /\ job # InOrder(requests, Len(requests), states) =>
        /\ \E i \in DOMAIN requests : requests[i] = "start"
        /\ \E i \in DOMAIN requests : requests[i] = "reload"
        /\ \A i \in DOMAIN requests : requests[i] \notin {"restart", "stop"}
=============================================================================
