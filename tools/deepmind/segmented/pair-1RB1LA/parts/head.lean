/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Most of this file is Google DeepMind's segmented-reduction proof of
`1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---` (google-deepmind/cryptids PR 71,
`BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RBHHH/Proof.lean`,
commit 6718bbb), whose text is also its proof of `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC---` (PR 72).
Changes made for the pair theorem (busy-beaver-explorer): the successor map `next` written out from
the case analysis, step lemmas restated with explicit targets, and the final section.
-/
module

public import BusyBeaver.Defs
import Mathlib.Tactic.Ring
public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.WordRunStack
public import BusyBeaver.Calculi.ProofKit

/-!
# `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---` halts iff `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC---` halts

The two machines differ only in the F0 transition (`0RB` against `1RC`). DeepMind's proofs that each
is an `IsSegmentedCryptid` are the same text. This file runs that text once per machine, with every
step lemma naming its target through one shared map `next : SegState → Option SegState`, and proves

* `halts_iff_next : IsHalt target_A ↔ ∃ k, iterWordMacro next k s0 = none`
* `halts_iff_pair : IsHalt target_A ↔ IsHalt target_B`
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.SegPair_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF

