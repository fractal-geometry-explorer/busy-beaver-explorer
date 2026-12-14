(* Letter laws of two open BB(6) tables as Gears (no decision): a call enters the
   right half-tape at the hub and returns; each letter is a gear (Gears.v). *)
From BusyCoq Require Import Individual62 Longitudinal Gears.
Require Import String List PeanoNat Lia.
Open Scope list.

(* 1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC, also open from E and D
   (1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD, 1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE).
   Calls enter in A with 1 on the left and return in B leaving 0. *)
Module Tern.
Definition tm := Eval compute in (TM_from_str "1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC").
Notation h := [((A,<[1]),(B,[0]))].
Notation gear := (@Gears.gear tm).
Notation seg k j := (segRLs tm (h^^k) (h^^j)).
Notation dbl := [1;1;0;1;1;0]. Notation tr := [1;1;0;0].
(* ternary digit 0110 -> 0010 -> 1110; two-phase letter 00110 <-> 11110 *)
Definition tern (i:nat) := match i with O => [0;1;1;0] | S O => [0;0;1;0] | _ => [1;1;1;0] end.
Definition pair2 (i:nat) := match i with O => [0;0;1;1;0] | _ => [1;1;1;1;0] end.
Lemma blank_end : seg 1 0 [0;0] [1;1]. Proof. gear_small. Qed.
Open Scope nat.

Lemma gT : gear h h 3 1 tern. Proof. check_gear. Qed.
Lemma gP : gear h h 2 2 pair2. Proof. check_gear. Qed.
Lemma twice k : seg k (k*2) dbl dbl. Proof. apply fixed. check_gear. Qed.
Lemma pass k : seg k (k*1) tr tr. Proof. apply fixed. check_gear. Qed.
Lemma digit3 k : seg k (k/3) (tern 0) (tern (k mod 3)). Proof. exact (digit _ _ _ _ k gT ltac:(lia)). Qed.
Lemma half k : seg k (k/2*2) (pair2 0) (pair2 (k mod 2)). Proof. exact (turns _ _ _ _ _ 0 k gP ltac:(lia)). Qed.
End Tern.

(* 1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE: calls enter in A and return in C
   one cell further left. Binary digit 000 / 010 behind doublers 1110. *)
Module BinDbl.
Definition tm := Eval compute in (TM_from_str "1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE").
Notation h := [((A,@nil Sym),(C,@nil Sym))].
Notation gear := (@Gears.gear tm).
Notation seg k j := (segRLs tm (h^^k) (h^^j)).
Notation dbl := [1;1;1;0]. Notation tr := [0;1;1;1;0].
Definition bit (i:nat) := match i with O => [0;0;0] | _ => [0;1;0] end.
Lemma blank_end : seg 1 0 [0;0] [0;1]. Proof. gear_small. Qed.
Open Scope nat.

Lemma gB : gear h h 2 1 bit. Proof. check_gear. Qed.
Lemma twice k : seg k (k*2) dbl dbl. Proof. apply fixed. check_gear. Qed.
Lemma pass k : seg k (k*1) tr tr. Proof. apply fixed. check_gear. Qed.
Lemma bin k : seg k (k/2) (bit 0) (bit (k mod 2)). Proof. exact (digit _ _ _ _ k gB ltac:(lia)). Qed.
End BinDbl.
