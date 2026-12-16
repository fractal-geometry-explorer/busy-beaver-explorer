(* A whole lone-top round of 1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA, assembled from the gap steps.
   Abstract state (ks, T, v, n): trail blocks ks, total cells T = x + cls (ws ++ [d0]) to the right of the
   trail's 11 (x = the free ones under the wall), counter value v, n digits above the low digit.
   The concrete digits are existential (they are not determined by v), with the props P.
   Run s seg s' : the segment seg of the packet takes every concrete s to some concrete s' (run_sound).
   round: from the restart RS, a Run from the start state followed by count-to-max and the descent gives the
   next restart, with the new packet written from (ks, T, n) alone. *)
From BusyCoq Require Import Individual62 ES_v3 TCGenD ExhaustD RPXr RPX RPXE IncXr IncX IncX2 TC_Borrow BorXr
  OddX OddX2 Climb MarkX Bridge GapStep Middle LeadDesc Overflow OverSmall TailC RoundEnd.
From Coq Require Import List Lia ZArith.
Import ListNotations.
Open Scope list_scope.
Module Round.
Import Ours RoundEnd.
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).

Definition P (x : nat) ws d0 (T : nat) (v : Z) (n : nat) : Prop :=
  Inv ws d0 /\ d0 <> Dm /\ length ws = n /\ wv (ws ++ [d0]) = v /\ x + cls (ws ++ [d0]) = T.

Definition L (ks : list nat) (x : nat) : side := S2T ks 0inf <* [1;1] <* [1]^^x.

Definition cap (v : Z) (n : nat) : Prop := (3 * v < 2 * (4 ^ Z.of_nat (S n) - 1))%Z.

Inductive Run (ks : list nat) (T : nat) (v : Z) (n : nat) : list Sym -> list nat -> nat -> Z -> nat -> Prop :=
| R_nil : Run ks T v n [] ks T v n
| R_inc seg ks1 T1 v1 n1 k : Run ks T v n seg ks1 T1 v1 n1 -> cap (v1 + Z.of_nat k) n1 ->
    Run ks T v n (seg ++ [0]^^(2 * k)) ks1 (T1 + 2 * k) (v1 + Z.of_nat k)%Z n1
| R_even seg ks1 T1 v1 n1 : Run ks T v n seg ks1 T1 v1 n1 -> cap v1 n1 ->
    Run ks T v n (seg ++ [1;1;1;1;1;1]) ks1 (T1 + 6) (4 * v1)%Z (S n1)
| R_odd seg ks1 T1 v1 n1 K : Run ks T v n seg ks1 T1 v1 n1 -> 1 <= n1 -> cap v1 n1 -> GapStep.NDv v1 n1 ->
    2 * n1 + 5 <= K -> cap (4 * (v1 - 2) + Z.of_nat K)%Z (S n1) ->
    Run ks T v n (seg ++ [0;1;1;1;1;1;1;0;0;0;0] ++ [0]^^(2 * K)) ks1 (T1 + 11 + 2 * K)
      (4 * (v1 - 2) + Z.of_nat K)%Z (S n1)
| R_over seg ks1 T1 v1 a c I v2 : Run ks T v n seg ks1 T1 v1 (S (S a)) ->
    (3 * (v1 + Z.of_nat c) = 2 * 4 ^ Z.of_nat (S (S (S a))) - 5)%Z ->
    2 * a + 9 <= I -> I <= 4 ^ S (S a) ->
    (3 * v2 = 3 * Z.of_nat I - 5 - 4 ^ Z.of_nat (S (S a)))%Z ->
    Run ks T v n (seg ++ [0]^^(2 * c) ++ [0]^^(2 * I)) ((T1 + 2 * c - (4 * a + 7)) :: ks1) (4 * a + 1 + 2 * I) v2 (S a)
| R_overe seg ks1 T1 v1 a c I K v2 : Run ks T v n seg ks1 T1 v1 (S (S a)) ->
    (3 * (v1 + Z.of_nat c) = 2 * 4 ^ Z.of_nat (S (S (S a))) - 5)%Z ->
    5 <= I -> I <= 4 ^ S (S a) -> 2 * a + 2 <= K ->
    (3 * v2 = 12 * Z.of_nat I - 20 + 3 * Z.of_nat K - 4 ^ Z.of_nat (S (S (S a))))%Z -> cap v2 (S (S a)) ->
    Run ks T v n (seg ++ [0]^^(2 * c) ++ [0]^^(2 * I) ++ [1;1;1;1;1;1] ++ [0]^^(2 * K)) ((T1 + 2 * c - (4 * a + 7)) :: ks1)
      (4 * a + 7 + 2 * I + 2 * K) v2 (S (S a))
| R_tail seg ks1 T1 v1 n1 : Run ks T v n seg ks1 T1 v1 n1 -> (v1 mod 4 = 0)%Z -> cap (v1 + 3) n1 ->
    Run ks T v n (seg ++ [0;0;0;0;0;0] ++ [1;1;1;1;1;1] ++ TailC.TREST) ks1 (T1 + 29) (64 * (v1 + 3) + 16)%Z (n1 + 3).

Lemma low0 ws d0: d0 <> Dm -> (wv (ws ++ [d0]) mod 4 = 0)%Z -> d0 = D0.
Proof.
  intros Hd H. rewrite wv_snoc, Z.add_comm, Z.mul_comm, Z_mod_plus_full in H.
  destruct d0; cbn in H; try discriminate; try reflexivity; exfalso; apply Hd; reflexivity.
Qed.

Lemma capx3 n: (3 * IncX2.capx n = 2 * (4 ^ Z.of_nat n - 1))%Z.
Proof. rewrite GapStep.capx_wv. apply GapStep.wv_rep2. Qed.

Theorem run_sound ks T v n seg ks' T' v' n': Run ks T v n seg ks' T' v' n' ->
  forall x ws d0 r, P x ws d0 T v n ->
  exists x' ws' d0', RecT (L ks x) TLone ws d0 (seg *> r) -->* RecT (L ks' x') TLone ws' d0' r /\ P x' ws' d0' T' v' n'.
Proof.
  assert (Hdt: dtop TLone) by (right; reflexivity).
  induction 1 as [| seg ks1 T1 v1 n1 k Hr IH Hc | seg ks1 T1 v1 n1 Hr IH Hc
    | seg ks1 T1 v1 n1 K Hr IH Hn Hc Hnd HK Hc2 | seg ks1 T1 v1 a c I v2 Hr IH Hv HI1 HI2 Hv2
    | seg ks1 T1 v1 a c I K v2 Hr IH Hv HI1 HI2 HK Hv2 Hc2 | seg ks1 T1 v1 n1 Hr IH Hm Hc];
    intros x ws d0 r HP.
  - exists x, ws, d0. split; [finish | exact HP].
  - rewrite Str_app_assoc.
    destruct (IH x ws d0 ([0]^^(2 * k) *> r) HP) as [x1 [ws1 [d1 [S1 [HI [Hd [Hl [Hw Hx]]]]]]]].
    destruct (GapStep.incKQo TLone [] Hdt eq_refl k ws1 d1 (L ks1 x1) r HI Hd)
      as (ws2 & d2 & N & S2 & HI2 & Hd2 & L2 & V2 & C2 & _).
    { unfold cap in Hc. rewrite Hl, Hw. exact Hc. }
    exists (x1 + N), ws2, d2. split.
    + follow S1. follow S2. unfold L. rewrite Overflow.oj. finish.
    + unfold P. repeat split; auto; lia.
  - rewrite Str_app_assoc.
    destruct (IH x ws d0 ([1;1;1;1;1;1] *> r) HP) as [x1 [ws1 [d1 [S1 [HI [Hd [Hl [Hw Hx]]]]]]]].
    destruct (GapStep.even_gap TLone ws1 d1 0 (L ks1 x1) r Hdt HI Hd) as (ws2 & N & S2 & HI2 & L2 & V2 & C2).
    { unfold cap in Hc. rewrite Hl, Hw. lia. }
    exists (x1 + N), ws2, D0. split.
    + follow S1. follow S2. unfold L. rewrite Overflow.oj. finish.
    + unfold P. repeat split; auto; try discriminate; lia.
  - rewrite Str_app_assoc.
    destruct (IH x ws d0 (([0;1;1;1;1;1;1;0;0;0;0] ++ [0]^^(2 * K)) *> r) HP) as [x1 [ws1 [d1 [S1 [HI [Hd [Hl [Hw Hx]]]]]]]].
    destruct (GapStep.odd_gap_full TLone ws1 d1 0 K (L ks1 x1) r Hdt) as (ws2 & d2 & N & S2 & HI2 & Hd2 & L2 & V2 & C2);
      auto.
    { intros E; subst ws1; cbn in Hl; lia. }
    { unfold cap in Hc. rewrite Hl, Hw. lia. }
    { rewrite Hl, Hw, Z.add_0_r. exact Hnd. }
    { lia. }
    { unfold cap in Hc2. pose proof (capx3 (S (S (length ws1)))) as E. rewrite Hl, Hw in *. lia. }
    exists (x1 + N), ws2, d2. split.
    + follow S1. rewrite Str_app_assoc. follow S2. unfold L. rewrite Overflow.oj. finish.
    + unfold P. repeat split; auto; lia.
  - rewrite Str_app_assoc.
    destruct (IH x ws d0 (([0]^^(2 * c) ++ [0]^^(2 * I)) *> r) HP) as [x1 [ws1 [d1 [S1 [HI [Hd [Hl [Hw Hx]]]]]]]].
    destruct (Overflow.overflow_gap ks1 x1 ws1 d1 c I a r Hl HI Hd ltac:(rewrite Hw; exact Hv) HI1 HI2)
      as (L1 & d2 & N & R & S2 & HI2' & Hd2 & L2 & V2 & C1 & C2).
    exists R, L1, d2. split.
    + follow S1. rewrite Str_app_assoc. follow S2. unfold L.
      replace (x1 + N + 3 * a + 15) with (T1 + 2 * c - (4 * a + 7)) by lia. finish.
    + unfold P. repeat split; auto; lia.
  - rewrite Str_app_assoc.
    destruct (IH x ws d0 (([0]^^(2 * c) ++ [0]^^(2 * I) ++ [1;1;1;1;1;1] ++ [0]^^(2 * K)) *> r) HP)
      as [x1 [ws1 [d1 [S1 [HI [Hd [Hl [Hw Hx]]]]]]]].
    destruct (OverSmall.overflow_even_gap ks1 x1 ws1 d1 c I K a r Hl HI Hd ltac:(rewrite Hw; exact Hv) HI1 HI2 HK)
      as (L1 & d2 & N & R & S2 & HI2' & Hd2 & L2 & V2 & C1 & C2).
    { unfold cap in Hc2. rewrite <- Hv2. exact Hc2. }
    exists R, L1, d2. split.
    + follow S1. rewrite !Str_app_assoc. follow S2. unfold L.
      replace (x1 + N + 3 * a + 15) with (T1 + 2 * c - (4 * a + 7)) by lia. finish.
    + unfold P. repeat split; auto; lia.
  - rewrite Str_app_assoc.
    destruct (IH x ws d0 (([0;0;0;0;0;0] ++ [1;1;1;1;1;1] ++ TailC.TREST) *> r) HP)
      as [x1 [ws1 [d1 [S1 [HI [Hd [Hl [Hw Hx]]]]]]]].
    assert (E0: d1 = D0) by (apply (low0 ws1); [exact Hd | rewrite Hw; exact Hm]). subst d1.
    destruct (TailC.tail_step TLone [] ws1 (L ks1 x1) r Hdt eq_refl eq_refl HI)
      as (ws' & N & tx & e & rout & S2 & _ & Lw & Vw & HI2 & Lr & V2 & [k Ek] & C2).
    { unfold cap in Hc. rewrite Hl, Hw. exact Hc. }
    subst tx.
    exists (x1 + N + 3 + k), (rev rout ++ [e; D1; D0]), D0. split.
    + follow S1. rewrite !Str_app_assoc. follow S2. unfold L.
      change [1;1;1] with ([1]^^3). rewrite !Overflow.oj. finish.
    + rewrite lpow1_length in C2. cbn [app] in C2, Lr, V2.
      unfold P. repeat split; auto; try discriminate. all: try (rewrite length_app, length_rev, Lr; cbn [length]; lia); try (rewrite V2, Vw, Hw; lia); lia.
Qed.

(* the start of every round: round_start leaves the counter 1 1 2 1 1 0 | 0 on 1^21 *)
Lemma start_P: P 19 [D1;D1;D2;D1;D1;D0] D0 70 5712 6.
Proof. unfold P, Inv, ok. repeat split; try discriminate; reflexivity. Qed.

Theorem round seg ks0 kl T v n c r: Run [] 70 5712 6 seg (ks0 ++ [kl]) T v n ->
  1 <= n -> 52 <= kl -> (3 * (v + Z.of_nat c) = 2 * 4 ^ Z.of_nat (S n) - 5)%Z ->
  RS ([0;0;0;0;0;0] *> seg *> [0]^^(2 * c) *> [0]^^(Z2 n) *> [0;0;0;0;0;0;0;0] *> r) -->*
  RS ([0]^^(kl - 52) *> [1;1;1;1;1;1] *> S3B (KS n (T + 2 * c - (7 * n + 8)) ++ ks0) *> [0;0;0;0;0;0] *> TX *> r).
Proof.
  intros Hr Hn Hk Hv.
  follow (round_start (seg *> [0]^^(2 * c) *> [0]^^(Z2 n) *> [0;0;0;0;0;0;0;0] *> r)).
  change (0inf <* [1]^^21) with (L [] 19).
  destruct (run_sound _ _ _ _ _ _ _ _ _ Hr 19 _ _ ([0]^^(2 * c) *> [0]^^(Z2 n) *> [0;0;0;0;0;0;0;0] *> r) start_P)
    as [x1 [ws1 [d1 [S1 [HI [Hd [Hl [Hw Hx]]]]]]]].
  follow S1.
  destruct (Overflow.cmQ TLone [] (or_intror eq_refl) eq_refl c ws1 d1 (L (ks0 ++ [kl]) x1) HI Hd) as [N [S2 C2]].
  { rewrite Hl, Hw. exact Hv. }
  follow (S2 ([0]^^(Z2 n) *> [0;0;0;0;0;0;0;0] *> r)).
  rewrite cls_app, cls_rep2 in C2. cbn [cls cl] in C2. rewrite Hl in C2 |- *.
  cbn [app]. unfold L. rewrite Overflow.oj.
  replace (x1 + N) with (T + 2 * c - (7 * n + 8)) by lia.
  apply (descent_to_restart n _ ks0 kl r Hn Hk).
Qed.
(* a round whose Run pushed no trail block (the first round, from the empty packet): the peak descent *)
Theorem round_peak seg T v n c r: Run [] 70 5712 6 seg [] T v n ->
  1 <= n -> (3 * (v + Z.of_nat c) = 2 * 4 ^ Z.of_nat (S n) - 5)%Z -> 43 <= T + 2 * c - (7 * n + 8) + 3 * n ->
  RS ([0;0;0;0;0;0] *> seg *> [0]^^(2 * c) *> [0]^^(Z2 n) *> [0;0;0;0;0;0;0;0] *> r) -->*
  RS ([0]^^(T + 2 * c - (7 * n + 8) + 3 * n - 43) *> [1;1;1;1;1;1] *>
      S3B (removelast (KS n (T + 2 * c - (7 * n + 8)))) *> [0;0;0;0;0;0] *> TX *> r).
Proof.
  intros Hr Hn Hv Hx0.
  follow (round_start (seg *> [0]^^(2 * c) *> [0]^^(Z2 n) *> [0;0;0;0;0;0;0;0] *> r)).
  change (0inf <* [1]^^21) with (L [] 19).
  destruct (run_sound _ _ _ _ _ _ _ _ _ Hr 19 _ _ ([0]^^(2 * c) *> [0]^^(Z2 n) *> [0;0;0;0;0;0;0;0] *> r) start_P)
    as [x1 [ws1 [d1 [S1 [HI [Hd [Hl [Hw Hx]]]]]]]].
  follow S1.
  destruct (Overflow.cmQ TLone [] (or_intror eq_refl) eq_refl c ws1 d1 (L [] x1) HI Hd) as [N [S2 C2]].
  { rewrite Hl, Hw. exact Hv. }
  follow (S2 ([0]^^(Z2 n) *> [0;0;0;0;0;0;0;0] *> r)).
  rewrite cls_app, cls_rep2 in C2. cbn [cls cl] in C2. rewrite Hl in C2 |- *.
  cbn [app]. unfold L. cbn [S2T]. rewrite Overflow.oj.
  replace (x1 + N) with (T + 2 * c - (7 * n + 8)) by lia.
  apply (peak_to_restart n _ r Hn). lia.
Qed.
End Round.
Print Assumptions Round.run_sound.
Print Assumptions Round.round.
Print Assumptions Round.round_peak.
