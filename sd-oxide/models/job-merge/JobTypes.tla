------------------------------ MODULE JobTypes ------------------------------
(***************************************************************************)
(* SPDX-License-Identifier: LGPL-2.1-or-later                              *)
(*                                                                         *)
(* How two jobs for one unit merge, as systemd v263 has it in              *)
(* src/core/job.c: job_merging_table, job_type_lookup_merge(),             *)
(* job_type_collapse() and job_type_merge_and_collapse().                  *)
(*                                                                         *)
(* This module has no variables: it is the table and the functions, and    *)
(* the claims of the comment above the table as assumptions, which TLC     *)
(* checks for every type and every state of a unit when it loads the       *)
(* module. JobMerge.tla puts jobs that arrive in some order on top of it.  *)
(*                                                                         *)
(* A type is the string upstream's job_type_to_string() gives, a state the *)
(* one unit_active_state_to_string() gives. tools/check-models.py compares *)
(* the functions here with the C functions of a 263 build, value by value. *)
(***************************************************************************)
EXTENDS Naturals, Sequences

(* enum JobType, in its order. The first five are the types that merge    *)
(* (below _JOB_TYPE_MAX_MERGING).                                          *)
MergingOrder == <<"start", "verify-active", "stop", "reload", "restart">>

MergingTypes == {MergingOrder[i] : i \in 1..Len(MergingOrder)}

(* What can be in a transaction (below _JOB_TYPE_MAX_IN_TRANSACTION).      *)
TransactionTypes == MergingTypes \cup {"nop"}

(* Every type (below _JOB_TYPE_MAX).                                       *)
JobTypes == TransactionTypes \cup {"try-restart", "try-reload", "reload-or-start"}

(* enum UnitActiveState.                                                   *)
UnitStates == {"active", "reloading", "inactive", "failed", "activating",
               "deactivating", "maintenance", "refreshing"}

(* Upstream's -1: the two types do not merge.                              *)
None == "none"

(* The value of a merging type in the enum, 0 to 4.                        *)
Value(t) == (CHOOSE i \in 1..Len(MergingOrder) : MergingOrder[i] = t) - 1

(* job_merging_table: the lower triangle of the matrix, row by row,       *)
(* without the diagonal.                                                   *)
MergingTable == <<
    (* verify-active with start                         *)
    "start",
    (* stop with start, verify-active                   *)
    None, None,
    (* reload with start, verify-active, stop           *)
    "reload-or-start", "reload", None,
    (* restart with start, verify-active, stop, reload  *)
    "restart", "restart", None, "restart"
>>

(* job_type_lookup_merge(), with its index into the triangle. Sequences   *)
(* count from 1, hence the + 1.                                            *)
LookupMerge(a, b) ==
    IF a = b THEN a
    ELSE LET hi == IF Value(a) > Value(b) THEN Value(a) ELSE Value(b)
             lo == IF Value(a) > Value(b) THEN Value(b) ELSE Value(a)
         IN  MergingTable[((hi - 1) * hi) \div 2 + lo + 1]

(* The macros of src/core/unit.h.                                          *)
IsActiveOrReloading(s) == s \in {"active", "reloading", "refreshing"}
IsActiveOrActivating(s) == s \in {"active", "activating", "reloading", "refreshing"}

(* job_type_collapse(): a type that depends on the unit's state becomes   *)
(* one that does not.                                                      *)
Collapse(t, s) ==
    CASE t = "try-restart"     -> IF IsActiveOrActivating(s) THEN "restart" ELSE "nop"
      [] t = "try-reload"      -> IF IsActiveOrReloading(s) THEN "reload" ELSE "nop"
      [] t = "reload-or-start" -> IF IsActiveOrReloading(s) THEN "reload" ELSE "start"
      [] OTHER                 -> t

(* job_type_merge_and_collapse(): None is its -EEXIST.                     *)
MergeAndCollapse(a, b, s) ==
    LET t == LookupMerge(a, b) IN IF t = None THEN None ELSE Collapse(t, s)

(* job_type_is_mergeable().                                                *)
Mergeable(a, b) == LookupMerge(a, b) # None

(* Merging on with the result of a merge that may have failed: a failure  *)
(* stays one.                                                              *)
Then(x, c, s) == IF x = None THEN None ELSE MergeAndCollapse(x, c, s)

-----------------------------------------------------------------------------
(* The table has an entry for every pair of different types.               *)
ASSUME TableIsATriangle ==
    Len(MergingTable) = (Len(MergingOrder) * (Len(MergingOrder) - 1)) \div 2

(* job_type_lookup_merge() asserts that both types are merging types. A   *)
(* merge that is collapsed gives one again, so its result can be merged   *)
(* on. Without collapsing it does not: reload with start gives             *)
(* reload-or-start, which is outside the table.                            *)
ASSUME MergeStaysInTheTable ==
    \A a, b \in MergingTypes : \A s \in UnitStates :
        MergeAndCollapse(a, b, s) \in MergingTypes \cup {None}

(* Collapsing gives a type that can be in a transaction, and changes none *)
(* that can.                                                               *)
ASSUME CollapseGivesTransactionTypes ==
    \A t \in JobTypes : \A s \in UnitStates :
        /\ Collapse(t, s) \in TransactionTypes
        /\ t \in TransactionTypes => Collapse(t, s) = t

(* "Merging is commutative."                                               *)
ASSUME Commutative ==
    \A a, b \in MergingTypes : LookupMerge(a, b) = LookupMerge(b, a)

(* "A merged with A is simply A."                                          *)
ASSUME Idempotent ==
    \A a \in MergingTypes : \A s \in UnitStates : MergeAndCollapse(a, a, s) = a

(* "Merging is associative! A merged with B, and then merged with C is    *)
(* the same as A merged with the result of B merged with C." Read with    *)
(* failures: if one side cannot be merged, neither can the other.          *)
ASSUME Associative ==
    \A a, b, c \in MergingTypes : \A s \in UnitStates :
        Then(MergeAndCollapse(a, b, s), c, s) =
            (LET bc == MergeAndCollapse(b, c, s)
             IN  IF bc = None THEN None ELSE MergeAndCollapse(a, bc, s))

(* "Mergeability is transitive! If A can be merged with B and B with C    *)
(* then A also with C."                                                    *)
ASSUME Transitive ==
    \A a, b, c \in MergingTypes :
        Mergeable(a, b) /\ Mergeable(b, c) => Mergeable(a, c)

(* "Also, if A merged with B cannot be merged with C, then either A or B  *)
(* cannot be merged with C either."                                        *)
ASSUME MergedIsNoLessMergeable ==
    \A a, b, c \in MergingTypes : \A s \in UnitStates :
        LET ab == MergeAndCollapse(a, b, s)
        IN  ab # None /\ ~Mergeable(ab, c) => ~Mergeable(a, c) \/ ~Mergeable(b, c)

(* The other direction, which src/test/test-job-type.c also checks: what  *)
(* either can be merged with, the merged type can be too.                  *)
ASSUME MergedIsNoMoreMergeable ==
    \A a, b, c \in MergingTypes : \A s \in UnitStates :
        LET ab == MergeAndCollapse(a, b, s)
        IN  ab # None /\ Mergeable(ab, c) => Mergeable(a, c) /\ Mergeable(b, c)

(* Whether two merged types can be merged on with a third does not depend *)
(* on the state they were collapsed in.                                    *)
ASSUME MergeabilityIgnoresTheState ==
    \A a, b, c \in MergingTypes : \A s1, s2 \in UnitStates :
        LET x == MergeAndCollapse(a, b, s1)
            y == MergeAndCollapse(a, b, s2)
        IN  /\ (x = None) = (y = None)
            /\ x # None => Mergeable(x, c) = Mergeable(y, c)
=============================================================================
