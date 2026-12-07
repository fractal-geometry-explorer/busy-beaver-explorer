(* Merge, first half, for the holdout 1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA (bbchallenge 7846), on top of
   TCGenH.v = busycoq's PR_TranslatedCounter.v Section Gen with (1) `exhaust` stated with nine zeros on the right,
   which is the holdout's version (it leaves 1^12 0 0 1^4, i.e. EXT1 = [0;0;1;1;1;1]), and (2) TM1's merge-word
   hypotheses (MF, mg0, mrec, mgc) and the lemmas using them removed; cut before LevD. *)
From BusyCoq Require Import Individual62 ES_v3 TCGenH HoldRules.
From Coq Require Import String List Arith ZifyNat Lia ZArith Bool NArith.
Import ListNotations.
Set Warnings "-abstract-large-number".

Ltac hrule := unfold bt, dec, Rl, Er, Er', EXT, OVT, MLONE; let l := fresh "l" in let r := fresh "r" in
  lazymatch goal with
  | |- forall d : dg, _ => intros [] l r; intros; try congruence; es' & l r
  | |- forall _, _ -[_]->* _ => intros r; first [solve [finish] | es' & r]
  | |- _ => intros l r; es' & l r end.

Module H7846.
Notation tm := HR.tm.
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).
Notation EXT1 := HR.EXT1.
Ltac hr := first [exact HR.h_decode1 | exact HR.h_erase1 | exact HR.h_low1 | exact HR.h_turn1 | exact HR.h_turn2 | exact HR.h_lowexit1 | exact HR.h_fast | exact HR.h_low3 | exact HR.h_exit3_0 | exact HR.h_exit3_2 | exact HR.h_trig_m | exact HR.h_trig_1 | exact HR.h_exitT | exact HR.h_fire2 | exact HR.h_fire3_m | exact HR.h_fire3_1 | exact HR.h_turnL | exact HR.h_detach | exact HR.h_top3 | exact HR.h_era1 | exact HR.h_exhaust | exact HR.h_mark | exact HR.h_absorb | exact HR.h_opening | exact HR.h_seed | exact HR.h_rs_open | exact HR.h_low9 | exact HR.h_trig_mg | exact HR.h_trig_1g | exact HR.h_e2_0 | exact HR.h_e2_2 | exact HR.h_e3_0].

Lemma KS_nn' N x: 1 <= N -> KS N x <> [].
Proof.
  intros HN. destruct N as [|N]; [lia|]. destruct N as [|N]; [discriminate|].
  cbn [KS]. intros H. apply app_eq_nil in H as [_ H]. discriminate.
Qed.
Lemma KS_last N x: 1 <= N -> exists ks k, KS N x = ks ++ [k] /\ 12 <= k.
Proof.
  intros HN. destruct N as [|N]; [lia|]. destruct N as [|N].
  - exists (@nil nat), (x + 12). split; [reflexivity | lia].
  - eexists. eexists. split; [reflexivity | lia].
Qed.
Lemma zsplit a b (r : side): [0]^^(a + b) *> r = [0]^^a *> [0]^^b *> r.
Proof. rewrite lpow_add, Str_app_assoc. reflexivity. Qed.

(* Merge, first half. A walker in any state (l0 tp ws d0) meets the erased remains of an old counter whose digits D
   have no D3 and end in Zl D1 (busycoq's s1_low1 case). k2 is what the old digits need to reach their maximum. *)
Theorem merge_half l0 tp ws d0 D k2: D <> [] -> count3 D = O -> Inv D D2 ->
  (3 * (wv (D ++ [D2]) + Z.of_nat k2) = 2 * 4 ^ Z.of_nat (S (length D)) - 5)%Z ->
  exists ks k, 12 <= k /\ forall r,
  RecT l0 tp ws d0 ([0] *> [1;1;1;1;1;1;1;0;1;1;1] *> Ercat (rev D) *> Zl D1 *>
    [0]^^(2 * k2 + Z2 (length D) + 9) *> r) -->*
  lstack (d0 :: rev ws) (base tp l0) <* [0;0] <* [0;1;1;1] <{{A}} [0;0;0] *> S3B (ks ++ [k]) *> [0;0;0;0;0;0] *>
    ([1;1;1;1;1;1;1;1;1;1;1;1] ++ EXT1) *> r.
Proof.
  intros HD H3 HI Hk.
  assert (HC: exists N, (forall r, RecT (S2L l0 tp ws d0) TLone ([] ++ D) D2 ([0]^^(2 * k2) *> r) -->*
    RecT (S2L l0 tp ws d0 <* [1]^^N) TLone ([] ++ repeat D2 (length D)) D1 r) /\
    N + cls (repeat D2 (length D) ++ [D1]) = cls (D ++ [D2]) + 2 * k2).
  { eapply (count_maxQ tm A EXT1 D0); try hr; [right; reflexivity | reflexivity | exact HI | discriminate | exact Hk]. }
  destruct HC as [N [HC _]]. cbn [app] in HC.
  remember (length D) as nD eqn:En.
  assert (HnD: 1 <= nD) by (destruct D; [congruence | cbn in En; lia]).
  set (L := lstack (d0 :: rev ws) (base tp l0) <* [0;0] <* [0;1;1;1]).
  assert (HKS: KS nD N <> []) by (apply KS_nn'; exact HnD).
  destruct (KS_last nD N HnD) as [ks' [k' [EL Hk']]].
  exists ks', k'. split; [exact Hk'|]. rewrite <- EL.
  destruct (KS nD N) as [|k ks] eqn:EK; [congruence|]. intros r.
  rewrite !zsplit.
  follow (s1_low1 tm A); try solve [hr | exact HD | exact H3].
  follow (HC ([0]^^(Z2 nD) *> [0]^^9 *> r)).
  replace (S2L l0 tp ws d0 <* [1]^^N) with (L <* [1;1] <* [1]^^N) by (unfold L, S2L; rewrite (side_app _ [0;1;1;1] [1;1]); reflexivity).
  follow (s2_run tm A EXT1 D0); try solve [hr | exact HnD].
  rewrite EK.
  change ([0]^^9 *> r) with ([0;0;0;0;0;0;0;0;0] *> r).
  follow (s2end tm A EXT1); try solve [hr].
  finish.
Qed.
(* Same, for remains ending in 1^7 (busycoq's s1_m1 case; the 238-digit epoch). A walker in any state (l0 tp ws d0) meets the erased remains of an old counter whose digits D
   have no D3 and end in Zl D1 (busycoq's s1_m1 case). k2 is what the old digits need to reach their maximum. *)
Theorem merge_half_m1 l0 tp ws d0 D k2: D <> [] -> count3 D = O -> Inv D D0 ->
  (3 * (wv (D ++ [D0]) + Z.of_nat k2) = 2 * 4 ^ Z.of_nat (S (length D)) - 5)%Z ->
  exists ks k, 12 <= k /\ forall r,
  RecT l0 tp ws d0 ([0] *> [1;1;1;1;1;1;1;0;1;1;1] *> Ercat (rev D) *> [1;1;1;1;1;1;1] *>
    [0]^^(2 * k2 + Z2 (length D) + 9) *> r) -->*
  lstack (d0 :: rev ws) (base tp l0) <* [0;0] <* [0;1;1;1] <{{A}} [0;0;0] *> S3B (ks ++ [k]) *> [0;0;0;0;0;0] *>
    ([1;1;1;1;1;1;1;1;1;1;1;1] ++ EXT1) *> r.
Proof.
  intros HD H3 HI Hk.
  assert (HC: exists N, (forall r, RecT (S2L l0 tp ws d0) TLone ([] ++ D) D0 ([0]^^(2 * k2) *> r) -->*
    RecT (S2L l0 tp ws d0 <* [1]^^N) TLone ([] ++ repeat D2 (length D)) D1 r) /\
    N + cls (repeat D2 (length D) ++ [D1]) = cls (D ++ [D0]) + 2 * k2).
  { eapply (count_maxQ tm A EXT1 D0); try hr; [right; reflexivity | reflexivity | exact HI | discriminate | exact Hk]. }
  destruct HC as [N [HC _]]. cbn [app] in HC.
  remember (length D) as nD eqn:En.
  assert (HnD: 1 <= nD) by (destruct D; [congruence | cbn in En; lia]).
  set (L := lstack (d0 :: rev ws) (base tp l0) <* [0;0] <* [0;1;1;1]).
  assert (HKS: KS nD N <> []) by (apply KS_nn'; exact HnD).
  destruct (KS_last nD N HnD) as [ks' [k' [EL Hk']]].
  exists ks', k'. split; [exact Hk'|]. rewrite <- EL.
  destruct (KS nD N) as [|k ks] eqn:EK; [congruence|]. intros r.
  rewrite !zsplit.
  follow (s1_m1 tm A); try solve [hr | exact HD | exact H3].
  follow (HC ([0]^^(Z2 nD) *> [0]^^9 *> r)).
  replace (S2L l0 tp ws d0 <* [1]^^N) with (L <* [1;1] <* [1]^^N) by (unfold L, S2L; rewrite (side_app _ [0;1;1;1] [1;1]); reflexivity).
  follow (s2_run tm A EXT1 D0); try solve [hr | exact HnD].
  rewrite EK.
  change ([0]^^9 *> r) with ([0;0;0;0;0;0;0;0;0] *> r).
  follow (s2end tm A EXT1); try solve [hr].
  finish.
Qed.
End H7846.
Print Assumptions H7846.merge_half.
Print Assumptions H7846.merge_half_m1.
(* The remains after the 52- and 115-digit epochs have this form (decoded from the restart dumps). *)
Example inv_rem52: Inv (repeat Dm 49 ++ [D0; Dm; D2]) D2 /\ count3 (repeat Dm 49 ++ [D0; Dm; D2]) = O.
Proof. split; [unfold Inv, ok; vm_compute; discriminate | reflexivity]. Qed.
Example inv_rem115: Inv (repeat Dm 111 ++ [D1; D1; D2]) D2 /\ count3 (repeat Dm 111 ++ [D1; D1; D2]) = O.
Proof. split; [unfold Inv, ok; vm_compute; discriminate | reflexivity]. Qed.
Example inv_rem238: Inv (repeat Dm 233 ++ [D0; D0; D1; D0]) D0 /\ count3 (repeat Dm 233 ++ [D0; D0; D1; D0]) = O.
Proof. split; [unfold Inv, ok; vm_compute; discriminate | reflexivity]. Qed.
