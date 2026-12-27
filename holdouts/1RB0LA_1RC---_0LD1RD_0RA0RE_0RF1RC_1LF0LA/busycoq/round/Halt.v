(* The one distance that halts.  A walker with n digits that lacks w to its maximum dies in a gap of 2 w + Z2 n + 9 blanks or
   more (NearEnd.cycle).  If the mark stands 5 cells nearer than that, the machine halts, whatever stands behind the mark. *)
From BusyCoq Require Import Individual62 ES_v3 TCGenD ExhaustD RPXr RPX RPXE IncXr IncX IncX2 TC_Borrow BorXr
  OddX OddX2 Climb MarkX Bridge GapStep Middle LeadDesc Overflow OverSmall TailH HoldRound.
From BusyCoq Require NearEnd.
From Coq Require Import List Lia ZArith.
Import ListNotations.
Module Halt.
Import Ours. Import HoldRound.HoldRound.
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).

(* the lone last digit, 4 blanks before a mark: 90 steps to state B on a 1 *)
Lemma end4 l r : halts tm (RecT (l <* [1;1]) TLone [] D3 ([0]^^4 *> [1;1;1;1;1;1] *> r)).
Proof.
  set (A := [1;0] ++ [1;1;1;0;1;1;1;1;0] ++ [1;1;1;0] ++ [0] ++ [1;1]).
  assert (E0 : RecT (l <* [1;1]) TLone [] D3 ([0]^^4 *> [1;1;1;1;1;1] *> r) = l <* A {{C}}> [0;0;0;0;1;1;1;1;1;1] *> r) by reflexivity.
  rewrite E0. pose proof (run_spec tm 90 (BoundedConfig.Build_T A [0;0;0;0;1;1;1;1;1;1] C R) l r) as E.
  eapply halts_evstep; [|exact E]. apply halted_halts. vm_compute. reflexivity.
Qed.

Theorem mark_halts k T v n z t r c : Conf (NearEnd.Cfg k T v n z t) r c -> (1 <= n)%Z -> (v <= NearEnd.M n)%Z ->
  (z = 2 * (NearEnd.M n - v) + NearEnd.Z2 n + 4)%Z -> halts tm c.
Proof.
  intros (x & ws & d0 & HInv & Hd0 & Hl & Hw & HT & Hz0 & _ & Hks & ->) Hn Hv Hz.
  cbn [NearEnd.n NearEnd.v NearEnd.T NearEnd.z NearEnd.tl NearEnd.ks] in *.
  destruct (Z_of_nat_complete (NearEnd.M n - v) ltac:(lia)) as [c' Hc]. rewrite Hc in Hz.
  destruct (length ws) as [|i] eqn:En; [lia|]. pose proof (M_nat (S i)) as HM. rewrite Hl in HM.
  assert (Hv': (3 * (wv (ws ++ [d0]) + Z.of_nat c') = 2 * 4 ^ Z.of_nat (S (length ws)) - 5)%Z) by (rewrite En, <- HM, Hw, <- Hc; lia).
  destruct (Overflow.cmQ TLone [] (or_intror eq_refl) eq_refl c' ws d0 (L (rev (map Z.to_nat k)) x) HInv Hd0 Hv') as [N [S2 _]].
  pose proof (Z2_nat (S i) ltac:(lia)) as HZ. rewrite Hl in HZ.
  replace z with (2 * Z.of_nat c' + (Z.of_nat (Z2 (S i)) + 4))%Z by lia. rewrite zs by lia.
  eapply halts_evstep; [|exact (S2 ([0]^^(Z.to_nat (Z.of_nat (Z2 (S i)) + 4)) *> [1;1;1;1;1;1] *> enc t r))].
  replace (Z.to_nat (Z.of_nat (Z2 (S i)) + 4)) with (Z2 (S i) + 4) by lia. rewrite lpow_add, !Str_app_assoc, En.
  cbn [app]. unfold L. rewrite Overflow.oj.
  eapply halts_evstep; [|apply (s2_run tm A decode1 erase1 low1 turn1 turn2 lowexit1 fast low3 exit3_0 exit3_2 trig_m trig_1 exitT fire2
    fire3_m fire3_1 turnL detach (S i) ltac:(lia) (S2T (rev (map Z.to_nat k)) PB) (x + N) ([0]^^4 *> [1;1;1;1;1;1] *> enc t r))].
  apply end4.
Qed.
(* the same for a restart tape: one such mark on the way of the walker, and the machine halts within this cycle *)
Theorem cycle_halts g t k T v n z t' r : (32 <= g)%Z -> Forall gap_ok t ->
  NearEnd.steps (NearEnd.Cfg [] 74 2116 5 (g - 32) t) (NearEnd.Cfg k T v n z t') -> (1 <= n)%Z -> (v <= NearEnd.M n)%Z ->
  (z = 2 * (NearEnd.M n - v) + NearEnd.Z2 n + 4)%Z -> halts tm (RS (enc (NearEnd.G g :: t) r)).
Proof.
  intros Hg Ht Hs Hn Hv Hz. edestruct (steps_sound _ _ Hs r) as (c & S1 & Hc).
  { exists 33, [D2;D0;D1;D0;D1], D0. nf. repeat split; try discriminate; auto; try lia. }
  cbn [enc]. replace ([0]^^(Z.to_nat g)) with ([0]^^32 ++ [0]^^(Z.to_nat (g - 32))) by (rewrite <- lpow_add; f_equal; lia).
  rewrite Str_app_assoc. eapply halts_evstep; [|apply round_start]. eapply halts_evstep; [|exact S1].
  eapply mark_halts; eassumption.
Qed.
Print Assumptions cycle_halts.
End Halt.
