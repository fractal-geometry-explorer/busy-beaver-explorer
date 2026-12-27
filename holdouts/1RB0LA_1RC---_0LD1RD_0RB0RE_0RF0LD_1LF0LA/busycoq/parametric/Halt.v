(* The one distance that halts.  A walker with n digits that lacks c to its maximum ends its round safely when 2 c + Z2 n + 8 blanks
   or more are left in its gap (Round.round).  If the marker 1^6 stands 5 cells nearer than that, the machine halts, whatever
   stands behind it.  Z2 n is even, so this needs an odd number of blanks.  (Sibling: 1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA,
   busycoq/round/Halt.v.) *)
From BusyCoq Require Import Individual62 ES_v3 TCGenD ExhaustD RPXr RPX RPXE IncXr IncX IncX2 TC_Borrow BorXr
  OddX OddX2 Climb MarkX Bridge GapStep Middle LeadDesc Overflow OverSmall TailC RoundEnd Round.
From Coq Require Import List Lia ZArith.
Import ListNotations.
Open Scope list_scope.
Module Halt.
Import Ours RoundEnd Round.
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).

(* the lone last digit, 3 blanks before a marker: 99 steps to state B on a 1 *)
Lemma end3 l r : halts tm (RecT (l <* [1;1]) TLone [] D3 ([0]^^3 *> [1;1;1;1;1;1] *> r)).
Proof.
  set (A := [1;0] ++ [1;1;1;0;1;1;1;1;0] ++ [1;1;1;0] ++ [0] ++ [1;1]).
  assert (E0 : RecT (l <* [1;1]) TLone [] D3 ([0]^^3 *> [1;1;1;1;1;1] *> r) = l <* A {{C}}> [0;0;0;1;1;1;1;1;1] *> r) by reflexivity.
  rewrite E0. pose proof (run_spec tm 99 (BoundedConfig.Build_T A [0;0;0;1;1;1;1;1;1] C R) l r) as E.
  eapply halts_evstep; [|exact E]. apply halted_halts. vm_compute. reflexivity.
Qed.

Theorem mark_halts ks x ws d0 T v n c r : P x ws d0 T v n -> 1 <= n -> (3 * (v + Z.of_nat c) = 2 * 4 ^ Z.of_nat (S n) - 5)%Z ->
  halts tm (RecT (L ks x) TLone ws d0 ([0]^^(2 * c) *> [0]^^(Z2 n) *> [0]^^3 *> [1;1;1;1;1;1] *> r)).
Proof.
  intros (HI & Hd & Hl & Hw & _) Hn Hv.
  destruct (Overflow.cmQ TLone [] (or_intror eq_refl) eq_refl c ws d0 (L ks x) HI Hd) as [N [S2 _]]; [rewrite Hl, Hw; exact Hv|].
  eapply halts_evstep; [|exact (S2 ([0]^^(Z2 n) *> [0]^^3 *> [1;1;1;1;1;1] *> r))]. rewrite Hl. cbn [app]. unfold L. rewrite Overflow.oj.
  assert (S3 : forall l y s, RecT (l <* [1;1] <* [1]^^y) TLone (repeat D2 n) D1 ([0]^^(Z2 n) *> s) -->* RecT (S2T (KS n y) l <* [1;1]) TLone [] D3 s).
  { first (* Coq 8.20 | 8.18, where s2_run takes all hypotheses of its section *)
    [ exact (s2_run tm A decode1 erase1 low1 turn1 turn2 lowexit1 fast low3 exit3_0 exit3_2 trig_m trig_1 exitT fire2
        fire3_m fire3_1 turnL detach n Hn)
    | exact (s2_run tm A decode1 erase1 low1 turn1 turn2 lowexit1 fast low3 exit3_0 exit3_2 trig_m trig_1 exitT fire2
        fire3_m fire3_1 turnL detach top3 era1 mark absorb opening seed rs_open low9 trig_mg trig_1g e2_0 e2_2 e3_0 n Hn) ]. }
  eapply halts_evstep; [|apply S3]. apply end3.
Qed.

(* one such marker on the way of a round, and the machine halts within this round *)
Theorem round_halts seg ks T v n c r : Run [] 70 5712 6 seg ks T v n -> 1 <= n -> (3 * (v + Z.of_nat c) = 2 * 4 ^ Z.of_nat (S n) - 5)%Z ->
  halts tm (RS ([0;0;0;0;0;0] *> seg *> [0]^^(2 * c) *> [0]^^(Z2 n) *> [0]^^3 *> [1;1;1;1;1;1] *> r)).
Proof.
  intros Hr Hn Hv. set (s := [0]^^(2 * c) *> [0]^^(Z2 n) *> [0]^^3 *> [1;1;1;1;1;1] *> r).
  destruct (run_sound _ _ _ _ _ _ _ _ _ Hr 19 _ _ s start_P) as (x & ws & d0 & S1 & HP).
  eapply halts_evstep; [|apply round_start]. change (0inf <* [1]^^21) with (L [] 19).
  eapply halts_evstep; [|exact S1]. exact (mark_halts _ _ _ _ _ _ _ _ _ HP Hn Hv).
Qed.
End Halt.
Print Assumptions Halt.round_halts.
