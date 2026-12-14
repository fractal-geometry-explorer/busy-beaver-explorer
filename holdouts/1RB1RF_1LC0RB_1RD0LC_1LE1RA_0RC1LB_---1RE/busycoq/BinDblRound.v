(* Round laws of 1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE.
   Two call kinds into a right half-tape X, both returning in C on the
   cell left of X:  V enters X in A;  P enters X in C with 110 on its left
   (an A-call on 110 X).  Each law says what one call does to a word
   prefix and which calls it forwards to the rest, in order. *)
From BusyCoq Require Import Individual62 Longitudinal.
Require Import String List.
Open Scope list.
Module BinDblRound.
Definition tm := Eval compute in (TM_from_str "1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE").
Notation hR := (A,@nil Sym).
Notation hQ := (C,[0;1;1]).
Notation hL := (C,@nil Sym).
Notation cV := (hR,hL).
Notation cP := (hQ,hL).
Ltac small := apply BoundedConfig.segRLs_c_spec with (T:=200); vm_compute; reflexivity.
Ltac edge := eapply sideRLs_c_spec with (T:=400); [vm_compute; reflexivity|st; reflexivity].
(* P(000 X) = 0 01110  X *)
Lemma P_000 : segRLs tm [cP] [] [0;0;0] [0;0;1;1;1;0].
Proof. small. Qed.
(* P(010 000 000 X) = 01110 000 010 0  X *)
Lemma P_010_000_000 : segRLs tm [cP] [] [0;1;0;0;0;0;0;0;0] [0;1;1;1;0;0;0;0;0;1;0;0].
Proof. small. Qed.
(* P(010 000 010 X) = 01110 000 0110  X *)
Lemma P_010_000_010 : segRLs tm [cP] [] [0;1;0;0;0;0;0;1;0] [0;1;1;1;0;0;0;0;0;1;1;0].
Proof. small. Qed.
(* P(010 000 01110 X) = 01110 000 01 1110  X *)
Lemma P_010_000_01110 : segRLs tm [cP] [] [0;1;0;0;0;0;0;1;1;1;0] [0;1;1;1;0;0;0;0;0;1;1;1;1;0].
Proof. small. Qed.
(* P(010 000 1110 X) = 01110 000 01110 V X *)
Lemma P_010_000_1110 : segRLs tm [cP] [cV] [0;1;0;0;0;0;1;1;1;0] [0;1;1;1;0;0;0;0;0;1;1;1;0].
Proof. small. Qed.
(* P(010 010 X) = 01110 1110 V V X *)
Lemma P_010_010 : segRLs tm [cP] [cV;cV] [0;1;0;0;1;0] [0;1;1;1;0;1;1;1;0].
Proof. small. Qed.
(* P(010 01110 X) = 01110 000 P V X *)
Lemma P_010_01110 : segRLs tm [cP] [cV;cP] [0;1;0;0;1;1;1;0] [0;1;1;1;0;0;0;0].
Proof. small. Qed.
(* P(010 1110 X) = 01110 01110 V V X *)
Lemma P_010_1110 : segRLs tm [cP] [cV;cV] [0;1;0;1;1;1;0] [0;1;1;1;0;0;1;1;1;0].
Proof. small. Qed.
(* P(01110 X) = 01110 V P X *)
Lemma P_01110 : segRLs tm [cP] [cP;cV] [0;1;1;1;0] [0;1;1;1;0].
Proof. small. Qed.
(* P(1110 X) = 1110 V P V X *)
Lemma P_1110 : segRLs tm [cP] [cV;cP;cV] [1;1;1;0] [1;1;1;0].
Proof. small. Qed.
(* V(0 000 X) = 010 0  X *)
Lemma V_0_000 : segRLs tm [cV] [] [0;0;0;0] [0;1;0;0].
Proof. small. Qed.
(* V(0 010 X) = 0110  X *)
Lemma V_0_010 : segRLs tm [cV] [] [0;0;1;0] [0;1;1;0].
Proof. small. Qed.
(* V(0 01110 X) = 01 1110  X *)
Lemma V_0_01110 : segRLs tm [cV] [] [0;0;1;1;1;0] [0;1;1;1;1;0].
Proof. small. Qed.
(* V(0 1110 X) = 01110 V X *)
Lemma V_0_1110 : segRLs tm [cV] [cV] [0;1;1;1;0] [0;1;1;1;0].
Proof. small. Qed.
(* V(000 X) = 010  X *)
Lemma V_000 : segRLs tm [cV] [] [0;0;0] [0;1;0].
Proof. small. Qed.
(* V(01 1110 X) = 000 P V X *)
Lemma V_01_1110 : segRLs tm [cV] [cV;cP] [0;1;1;1;1;0] [0;0;0].
Proof. small. Qed.
(* V(010 X) = 000 V X *)
Lemma V_010 : segRLs tm [cV] [cV] [0;1;0] [0;0;0].
Proof. small. Qed.
(* V(0110 X) = 1110 V V X *)
Lemma V_0110 : segRLs tm [cV] [cV;cV] [0;1;1;0] [1;1;1;0].
Proof. small. Qed.
(* V(01110 X) = 01110 V X *)
Lemma V_01110 : segRLs tm [cV] [cV] [0;1;1;1;0] [0;1;1;1;0].
Proof. small. Qed.
(* V(1110 X) = 1110 V V X *)
Lemma V_1110 : segRLs tm [cV] [cV;cV] [1;1;1;0] [1;1;1;0].
Proof. small. Qed.
(* P(010 000 01 |end) = 01110 000 011  *)
Lemma P_010_000_01_end : sideRLs tm [cP] ([0;1;0;0;0;0;0;1] *> 0inf) ([0;1;1;1;0;0;0;0;0;1;1] *> 0inf).
Proof. edge. Qed.
(* P(010 000 011 |end) = 01110 000 0111  *)
Lemma P_010_000_011_end : sideRLs tm [cP] ([0;1;0;0;0;0;0;1;1] *> 0inf) ([0;1;1;1;0;0;0;0;0;1;1;1] *> 0inf).
Proof. edge. Qed.
(* P(010 01 |end) = 01110 1110 000 01  *)
Lemma P_010_01_end : sideRLs tm [cP] ([0;1;0;0;1] *> 0inf) ([0;1;1;1;0;1;1;1;0;0;0;0;0;1] *> 0inf).
Proof. edge. Qed.
(* V(0 01 |end) = 011  *)
Lemma V_0_01_end : sideRLs tm [cV] ([0;0;1] *> 0inf) ([0;1;1] *> 0inf).
Proof. edge. Qed.
(* V(001 |end) = 011  *)
Lemma V_001_end : sideRLs tm [cV] ([0;0;1] *> 0inf) ([0;1;1] *> 0inf).
Proof. edge. Qed.
(* V(01 |end) = 000 01  *)
Lemma V_01_end : sideRLs tm [cV] ([0;1] *> 0inf) ([0;0;0;0;1] *> 0inf).
Proof. edge. Qed.
(* V(011 |end) = 1110 000 01  *)
Lemma V_011_end : sideRLs tm [cV] ([0;1;1] *> 0inf) ([1;1;1;0;0;0;0;0;1] *> 0inf).
Proof. edge. Qed.
(* V(0111 |end) = 01110 01  *)
Lemma V_0111_end : sideRLs tm [cV] ([0;1;1;1] *> 0inf) ([0;1;1;1;0;0;1] *> 0inf).
Proof. edge. Qed.

(* The round: the configuration K Z (head in C on the 0 left of 1110 Z,
   all zeros further left) comes back as K Z' after one P-call on Z.
   So the machine runs forever if every reachable word admits a P-call. *)
Definition K Z := 0inf {{C}}> [0;1;1;1;0] *> Z.
Lemma round Z Z' : sideRLs tm [cP] Z Z' -> K Z -[tm]->+ K Z'.
Proof. intro H; unfold K; er. follow100 (sideRLs_1 _ _ _ _ _ H). cbn[to_DH_config]; er. Qed.
End BinDblRound.
