---------------------------- MODULE JobTypesDump ----------------------------
(***************************************************************************)
(* SPDX-License-Identifier: LGPL-2.1-or-later                              *)
(*                                                                         *)
(* Prints every value of the functions of JobTypes.tla, a tuple each, for  *)
(* tools/check-models.py to compare with what the C functions of a 263     *)
(* build return (tools/oracle/job-type-oracle.c prints the same).          *)
(***************************************************************************)
EXTENDS JobTypes, TLC

ASSUME \A a, b \in MergingTypes :
    PrintT(<<"merge", a, b, LookupMerge(a, b)>>)

ASSUME \A t \in JobTypes, s \in UnitStates :
    PrintT(<<"collapse", t, s, Collapse(t, s)>>)

ASSUME \A a, b \in MergingTypes : \A s \in UnitStates :
    PrintT(<<"merge-collapse", a, b, s, MergeAndCollapse(a, b, s)>>)
=============================================================================
