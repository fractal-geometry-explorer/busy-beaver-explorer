(* Frozen-prefix round laws of 1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE.
   The left part of the round word never changes once formed.  For a prefix pi of it,
   one port call on pi X leaves pi unchanged and forwards a calls, the port, then b calls
   to the rest X:   P(pi X) = pi V^b P V^a X   (busycoq segRLs, ops in time order). *)
From BusyCoq Require Import Individual62 Longitudinal BinDblRound.
Require Import String List.
Open Scope list.
Module BinDblFrozen.
Import BinDblRound.
Ltac big := apply BoundedConfig.segRLs_c_spec with (T:=100000); vm_compute; reflexivity.

(* DoDoD1oDooDD : a = 47, b = 63 *)
Definition pi12 : list Sym := [1;1;1;0;0;1;1;1;0;1;1;1;0;0;1;1;1;0;1;1;1;0;0;1;0;0;1;1;1;0;1;1;1;0;0;1;1;1;0;0;1;1;1;0;1;1;1;0;1;1;1;0].
Lemma P_pi12 : segRLs tm [cP] ([cV]^^47 ++ [cP] ++ [cV]^^63) pi12 pi12.
Proof. unfold pi12; big. Qed.

(* DoDoD1oDooDD1o1oo0oooDoooooooooooDoooooooooooooDoooo1D1oD1oD1ooooo1ooD1ooooD1ooo : a = 27, b = 47 *)
Definition pi80 : list Sym := [1;1;1;0;0;1;1;1;0;1;1;1;0;0;1;1;1;0;1;1;1;0;0;1;0;0;1;1;1;0;1;1;1;0;0;1;1;1;0;0;1;1;1;0;1;1;1;0;1;1;1;0;0;1;0;0;1;1;1;0;0;1;0;0;1;1;1;0;0;1;1;1;0;0;0;0;0;1;1;1;0;0;1;1;1;0;0;1;1;1;0;1;1;1;0;0;1;1;1;0;0;1;1;1;0;0;1;1;1;0;0;1;1;1;0;0;1;1;1;0;0;1;1;1;0;0;1;1;1;0;0;1;1;1;0;0;1;1;1;0;0;1;1;1;0;0;1;1;1;0;1;1;1;0;0;1;1;1;0;0;1;1;1;0;0;1;1;1;0;0;1;1;1;0;0;1;1;1;0;0;1;1;1;0;0;1;1;1;0;0;1;1;1;0;0;1;1;1;0;0;1;1;1;0;0;1;1;1;0;0;1;1;1;0;0;1;1;1;0;1;1;1;0;0;1;1;1;0;0;1;1;1;0;0;1;1;1;0;0;1;1;1;0;0;1;0;1;1;1;0;0;1;0;0;1;1;1;0;1;1;1;0;0;1;0;0;1;1;1;0;1;1;1;0;0;1;0;0;1;1;1;0;0;1;1;1;0;0;1;1;1;0;0;1;1;1;0;0;1;1;1;0;0;1;0;0;1;1;1;0;0;1;1;1;0;1;1;1;0;0;1;0;0;1;1;1;0;0;1;1;1;0;0;1;1;1;0;0;1;1;1;0;1;1;1;0;0;1;0;0;1;1;1;0;0;1;1;1;0;0;1;1;1;0].
Lemma P_pi80 : segRLs tm [cP] ([cV]^^27 ++ [cP] ++ [cV]^^47) pi80 pi80.
Proof. unfold pi80; big. Qed.

(* The round on the frozen prefix: K (pi X) comes back as K (pi X') whenever
   the rest X, given a calls, the port, then b calls, becomes X'. *)
Lemma frozen_round80 X X' :
  sideRLs tm ([cV]^^27 ++ [cP] ++ [cV]^^47) X X' ->
  K (pi80 *> X) -[tm]->+ K (pi80 *> X').
Proof. intro H. apply round. eapply segRLs_sideRLs_concat; [apply P_pi80|exact H]. Qed.

Lemma frozen_round12 X X' :
  sideRLs tm ([cV]^^47 ++ [cP] ++ [cV]^^63) X X' ->
  K (pi12 *> X) -[tm]->+ K (pi12 *> X').
Proof. intro H. apply round. eapply segRLs_sideRLs_concat; [apply P_pi12|exact H]. Qed.
End BinDblFrozen.
