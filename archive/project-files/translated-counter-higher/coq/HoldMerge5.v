(* Merge, first half, when the old counter's remains contain a D3 (the 22 -> 52 epoch).
   Holdout 1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA. busycoq's s1_low1 copies the remains with rp_copy (no D3);
   here the copy is any right pass RP, so a D3 in the remains fires as in a normal pass. *)
From BusyCoq Require Import Individual62 ES_v3 TCGenH HoldRules HoldMerge HoldMerge2 HoldMerge3 HoldMerge4.
From Coq Require Import Ascii String List Arith ZifyNat Lia ZArith Bool NArith.
Import ListNotations.
Set Warnings "-abstract-large-number".

Module H7846e.
Import H7846c H7846d.
Notation tm := HR.tm.
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).
Notation EXT1 := HR.EXT1.
Ltac hr := first [exact HR.h_decode1 | exact HR.h_erase1 | exact HR.h_low1 | exact HR.h_turn1 | exact HR.h_turn2 | exact HR.h_lowexit1 | exact HR.h_fast | exact HR.h_low3 | exact HR.h_exit3_0 | exact HR.h_exit3_2 | exact HR.h_trig_m | exact HR.h_trig_1 | exact HR.h_exitT | exact HR.h_fire2 | exact HR.h_fire3_m | exact HR.h_fire3_1 | exact HR.h_turnL | exact HR.h_detach | exact HR.h_top3 | exact HR.h_era1 | exact HR.h_exhaust | exact HR.h_mark | exact HR.h_absorb | exact HR.h_opening | exact HR.h_seed | exact HR.h_rs_open | exact HR.h_low9 | exact HR.h_trig_mg | exact HR.h_trig_1g | exact HR.h_e2_0 | exact HR.h_e2_2 | exact HR.h_e3_0].

Lemma s1_rp l0 tp ws d0 D tx rout r: D <> [] -> RP TLone [] D tx TLone rout ->
  RecT l0 tp ws d0 ([0] *> [1;1;1;1;1;1;1;0;1;1;1] *> Ercat (rev D) *> Zl D1 *> r) -->*
  RecT (S2L l0 tp ws d0 <* tx) TLone (rev rout) D2 r.
Proof.
  intros HD HRP. follow (s1_open tm); try solve [hr | exact HD].
  pose proof (rpass tm A) as S. repeat (specialize (S ltac:(hr))).
  follow (S TLone [] D tx TLone rout (S2L l0 tp ws d0) ([1;1] *> Zl D1 *> r) HRP).
  change ([1;1] *> Zl D1 *> r) with ([1;1;0;1;1;1;1;1;1;1] *> r). follow HR.h_lowexit1.
  change (decstack (rev rout) (S2L l0 tp ws d0 <* tx <* TB TLone) <* [1;0;1;1;0;1;1;1;0;1])
    with (decstack (rev rout) (S2L l0 tp ws d0 <* tx <* TB TLone) <* [1] <* Rl D2 <* [1;0]).
  unfold RecT. rewrite dec_l, (TB_base TLone _ tblone), rev_involutive. finish.
Qed.

(* merge_half with the remains D copied by RP to D' (here tx = [], as for a fire). *)
Theorem merge_half_rp l0 tp ws d0 D D' k2: D <> [] -> RP TLone [] D [] TLone (rev D') ->
  D' <> [] -> count3 D' = O -> Inv D' D2 ->
  (3 * (wv (D' ++ [D2]) + Z.of_nat k2) = 2 * 4 ^ Z.of_nat (S (length D')) - 5)%Z ->
  exists ks k, 12 <= k /\ forall r,
  RecT l0 tp ws d0 ([0] *> [1;1;1;1;1;1;1;0;1;1;1] *> Ercat (rev D) *> Zl D1 *>
    [0]^^(2 * k2 + Z2 (length D') + 9) *> r) -->*
  lstack (d0 :: rev ws) (base tp l0) <* [0;0] <* [0;1;1;1] <{{A}} [0;0;0] *> S3B (ks ++ [k]) *> [0;0;0;0;0;0] *>
    ([1;1;1;1;1;1;1;1;1;1;1;1] ++ EXT1) *> r.
Proof.
  intros HD HRP HD' H3 HI Hk.
  assert (HC: exists N, (forall r, RecT (S2L l0 tp ws d0) TLone ([] ++ D') D2 ([0]^^(2 * k2) *> r) -->*
    RecT (S2L l0 tp ws d0 <* [1]^^N) TLone ([] ++ repeat D2 (length D')) D1 r) /\
    N + cls (repeat D2 (length D') ++ [D1]) = cls (D' ++ [D2]) + 2 * k2).
  { eapply (count_maxQ tm A EXT1 D0); try hr; [right; reflexivity | reflexivity | exact HI | discriminate | exact Hk]. }
  destruct HC as [N [HC _]]. cbn [app] in HC.
  remember (length D') as nD eqn:En.
  assert (HnD: 1 <= nD) by (destruct D'; [congruence | cbn in En; lia]).
  set (L := lstack (d0 :: rev ws) (base tp l0) <* [0;0] <* [0;1;1;1]).
  destruct (H7846.KS_last nD N HnD) as [ks' [k' [EL Hk']]].
  exists ks', k'. split; [exact Hk'|]. rewrite <- EL.
  assert (HKS: KS nD N <> []) by (apply H7846.KS_nn'; exact HnD).
  destruct (KS nD N) as [|k ks] eqn:EK; [congruence|]. intros r.
  rewrite !H7846.zsplit.
  follow (s1_rp l0 tp ws d0 D [] (rev D') ([0]^^(2 * k2) *> [0]^^(Z2 nD) *> [0]^^9 *> r) HD HRP).
  rewrite rev_involutive. change (S2L l0 tp ws d0 <* []) with (S2L l0 tp ws d0).
  follow (HC ([0]^^(Z2 nD) *> [0]^^9 *> r)).
  replace (S2L l0 tp ws d0 <* [1]^^N) with (L <* [1;1] <* [1]^^N) by (unfold L, S2L; rewrite (side_app _ [0;1;1;1] [1;1]); reflexivity).
  follow (s2_run tm A EXT1 D0); try solve [hr | exact HnD].
  rewrite EK.
  change ([0]^^9 *> r) with ([0;0;0;0;0;0;0;0;0] *> r).
  follow (s2end tm A EXT1); try solve [hr].
  finish.
Qed.

(* The remains of the 22 -> 52 epoch (restarts_6e9.txt, restart at macro step 132,866): D = Dm^19 0 3 with a
   Zl D1 tail. Its D3 fires on the D0 below it, so the copy is Dm^19 1 m, which has no D3 and satisfies Inv. *)
Lemma rp_rem22: RP TLone [] (repeat Dm 19 ++ [D0; D3]) [] TLone (rev (repeat Dm 19 ++ [D1; Dm])).
Proof.
  apply rp_pre; [reflexivity|]. rewrite app_nil_r.
  apply RP_can; [discriminate|].
  apply RP_fire; [left; reflexivity|]. cbn [sc].
  replace (rev (repeat Dm 19 ++ [D1; Dm])) with (Dm :: D1 :: rev (repeat Dm 19)) by (rewrite rev_app_distr; reflexivity).
  apply RP_nil.
Qed.
Example rem22_ok: Inv (repeat Dm 19 ++ [D1; Dm]) D2 /\ count3 (repeat Dm 19 ++ [D1; Dm]) = O.
Proof. split; [unfold Inv, ok; vm_compute; discriminate | reflexivity]. Qed.

(* The whole 22 -> 52 merge for a lone walker whose re-paired digits end in Dm (F116 fits, Example f116). *)
Theorem merge_lone22 l0 ws d0 k2 t W':
  (3 * (wv ((repeat Dm 19 ++ [D1; Dm]) ++ [D2]) + Z.of_nat k2) = 2 * 4 ^ Z.of_nat 22 - 5)%Z ->
  t = D1 \/ t = D2 -> count3 W' = O -> toks (t :: W' ++ [Dm]) ++ [2] = 3 :: toks (ws ++ [d0]) ->
  exists ks k, 6 <= k /\ forall r,
  RecT l0 TLone ws d0 ([0] *> [1;1;1;1;1;1;1;0;1;1;1] *> Ercat (rev (repeat Dm 19 ++ [D0; D3])) *> Zl D1 *>
    [0]^^(2 * k2 + Z2 21 + 9) *> r) -->*
  RecT (l0 <* [1]^^9) (TDig t) (W' ++ [D2]) D2
    ([0]^^k *> [1;1;1;1;1;1] *> S3B ks *> [0;0;0;0;0;0] *> ([1;1;1;1;1;1;1;1;1;1;1;1] ++ EXT1) *> r).
Proof.
  intros Hk Ht H3W Htk.
  destruct (merge_half_rp l0 TLone ws d0 (repeat Dm 19 ++ [D0; D3]) (repeat Dm 19 ++ [D1; Dm]) k2
    ltac:(discriminate) rp_rem22 ltac:(discriminate) (proj2 rem22_ok) (proj1 rem22_ok) Hk) as [ks [k [H12 S]]].
  exists ks, (k - 6). split; [lia|]. intros r.
  follow (S r). rewrite H7846b.S3B_snoc.
  assert (E: [0]^^k = [0]^^6 ++ [0]^^(k - 6)) by (rewrite <- lpow_add; f_equal; lia).
  rewrite E, !Str_app_assoc. change ([0;0;0] *> [0]^^6 *> ?X) with ([0]^^9 *> X).
  apply H7846b.frozen_restart; assumption.
Qed.
(* merge_half for remains with a Zl D3 tail whose last digit d1 triggers (busycoq's s1_z3t; the 7 -> 22 epoch). *)
Theorem merge_half_z3t l0 tp ws d0 d1 e rest k2: (d1 = Dm /\ e = D0) \/ (d1 = D1 /\ e = D2) -> count3 rest = O ->
  Inv (rev rest ++ [e]) D0 ->
  (3 * (wv ((rev rest ++ [e]) ++ [D0]) + Z.of_nat k2) = 2 * 4 ^ Z.of_nat (S (length (rev rest ++ [e]))) - 5)%Z ->
  exists ks k, 12 <= k /\ forall r,
  RecT l0 tp ws d0 ([0] *> [1;1;1;1;1;1;1;0;1;1;1] *> Ercat (d1 :: rest) *> Zl D3 *>
    [0]^^(2 * k2 + Z2 (length (rev rest ++ [e])) + 9) *> r) -->*
  lstack (d0 :: rev ws) (base tp l0) <* [0;0] <* [0;1;1;1] <{{A}} [0;0;0] *> S3B (ks ++ [k]) *> [0;0;0;0;0;0] *>
    ([1;1;1;1;1;1;1;1;1;1;1;1] ++ EXT1) *> r.
Proof.
  intros Hde H3 HI Hk.
  set (D' := rev rest ++ [e]) in *.
  assert (H3': count3 D' = O) by (unfold D'; rewrite count3_app, count3_rev, H3; destruct Hde as [[_ ->] | [_ ->]]; reflexivity).
  assert (HD': D' <> []) by (unfold D'; destruct (rev rest); discriminate).
  assert (HC: exists N, (forall r, RecT (S2L l0 tp ws d0 <* [1;1;1]) TLone ([] ++ D') D0 ([0]^^(2 * k2) *> r) -->*
    RecT (S2L l0 tp ws d0 <* [1;1;1] <* [1]^^N) TLone ([] ++ repeat D2 (length D')) D1 r) /\
    N + cls (repeat D2 (length D') ++ [D1]) = cls (D' ++ [D0]) + 2 * k2).
  { eapply (count_maxQ tm A EXT1 D0); try hr; [right; reflexivity | reflexivity | exact HI | discriminate | exact Hk]. }
  destruct HC as [N [HC _]]. cbn [app] in HC.
  remember (length D') as nD eqn:En.
  assert (HnD: 1 <= nD) by (destruct D'; [congruence | cbn in En; lia]).
  set (L := lstack (d0 :: rev ws) (base tp l0) <* [0;0] <* [0;1;1;1]).
  destruct (H7846.KS_last nD (N + 3) HnD) as [ks' [k' [EL Hk']]].
  exists ks', k'. split; [exact Hk'|]. rewrite <- EL.
  assert (HKS: KS nD (N + 3) <> []) by (apply H7846.KS_nn'; exact HnD).
  destruct (KS nD (N + 3)) as [|k ks] eqn:EK; [congruence|]. intros r.
  rewrite !H7846.zsplit.
  follow (s1_z3t tm A); try solve [hr | exact Hde | exact H3].
  follow (HC ([0]^^(Z2 nD) *> [0]^^9 *> r)).
  replace (S2L l0 tp ws d0 <* [1;1;1] <* [1]^^N) with (L <* [1;1] <* [1]^^(N + 3))
    by (change [1;1;1] with ([1]^^3); rewrite ones_sides; unfold L, S2L; rewrite (side_app _ [0;1;1;1] [1;1]); reflexivity).
  follow (s2_run tm A EXT1 D0); try solve [hr | exact HnD].
  rewrite EK.
  change ([0]^^9 *> r) with ([0;0;0;0;0;0;0;0;0] *> r).
  follow (s2end tm A EXT1); try solve [hr].
  finish.
Qed.

(* The remains of the 7 -> 22 epoch (restart at macro step 13,213): Dm^5 1 with a Zl D3 tail. *)
Example rem7_ok: Inv (rev (repeat Dm 5) ++ [D2]) D0 /\ count3 (repeat Dm 5) = O.
Proof. split; [unfold Inv, ok; vm_compute; discriminate | reflexivity]. Qed.

(* Gluing a frozen walker to its restart: the first half leaves [0;0;0] *> S3B (ks ++ [k]) with k >= 12, which is
   [0]^^9 *> R for the second half. *)
Lemma frozen_R ks k Y: 12 <= k ->
  [0;0;0] *> S3B (ks ++ [k]) *> Y = [0]^^9 *> ([0]^^(k - 6) *> [1;1;1;1;1;1] *> S3B ks *> Y).
Proof.
  intros Hk. rewrite H7846b.S3B_snoc.
  assert (E: [0]^^k = [0]^^6 ++ [0]^^(k - 6)) by (rewrite <- lpow_add; f_equal; lia).
  rewrite E, !Str_app_assoc. reflexivity.
Qed.

(* Whole merges with a pending carry: first half, then the second half of HoldMerge4. *)
Theorem merge7 l0 ws f e k2: tb e = 3 -> e <> D3 -> ws <> [] -> t23 (toks ws ++ [ta f]) ->
  (3 * (wv ((rev (repeat Dm 5) ++ [D2]) ++ [D0]) + Z.of_nat k2) = 2 * 4 ^ Z.of_nat 7 - 5)%Z ->
  exists ks k, forall r, exists n tp ws' d0, topok tp /\
  (exists tl, ttop tp ++ toks (ws' ++ [d0]) = (3 :: toks ws ++ [ta f]) ++ tl) /\
  RecT l0 TLone (ws ++ [f; e]) D3 ([0] *> [1;1;1;1;1;1;1;0;1;1;1] *> Ercat (D1 :: repeat Dm 5) *> Zl D3 *>
    [0]^^(2 * k2 + Z2 6 + 9) *> r) -->*
  RecT (Nat.iter n (fun l => l <* [1;1;1]) l0) tp ws' d0
    ([0]^^(k - 6) *> [1;1;1;1;1;1] *> S3B ks *> [0;0;0;0;0;0] *> ([1;1;1;1;1;1;1;1;1;1;1;1] ++ EXT1) *> r).
Proof.
  intros He Hne Hn H23 Hk.
  destruct (merge_half_z3t l0 TLone (ws ++ [f; e]) D3 D1 D2 (repeat Dm 5) k2 (or_intror (conj eq_refl eq_refl))
    (proj2 rem7_ok) (proj1 rem7_ok) Hk) as [ks [k [H12 S]]].
  exists ks, k. intros r.
  destruct (pc_RecT ws f e l0 ([0]^^(k - 6) *> [1;1;1;1;1;1] *> S3B ks *> [0;0;0;0;0;0] *> ([1;1;1;1;1;1;1;1;1;1;1;1] ++ EXT1) *> r)
    He Hne Hn H23) as [n [tp [ws' [d0 [Htp [Htl HP]]]]]].
  exists n, tp, ws', d0. split; [exact Htp|]. split; [exact Htl|].
  eapply evstep_trans; [apply S|]. rewrite frozen_R by exact H12. exact HP.
Qed.

Theorem merge_f248 l0 W D k2: D <> [] -> count3 D = O -> Inv D D2 ->
  (3 * (wv (D ++ [D2]) + Z.of_nat k2) = 2 * 4 ^ Z.of_nat (S (length D)) - 5)%Z ->
  W <> [] -> t23 (toks W) ->
  exists ks k, forall r, exists tp ws' d0,
  ttop tp ++ toks (ws' ++ [d0]) = (3 :: toks W) ++ [2;3;3;3;3;2;2] /\
  RecT l0 TLone (W ++ [Dm; D3]) D1 ([0] *> [1;1;1;1;1;1;1;0;1;1;1] *> Ercat (rev D) *> Zl D1 *>
    [0]^^(2 * k2 + Z2 (length D) + 9) *> r) -->*
  RecT (l0 <* [1;1;1] <* [1;1;1] <* [1;1;1] <* [1;1;1]) tp ws' d0
    ([0]^^(k - 6) *> [1;1;1;1;1;1] *> S3B ks *> [0;0;0;0;0;0] *> ([1;1;1;1;1;1;1;1;1;1;1;1] ++ EXT1) *> r).
Proof.
  intros HD H3 HI Hk Hn H23.
  destruct (H7846.merge_half l0 TLone (W ++ [Dm; D3]) D1 D k2 HD H3 HI Hk) as [ks [k [H12 S]]].
  exists ks, k. intros r.
  destruct (f248_RecT W l0 ([0]^^(k - 6) *> [1;1;1;1;1;1] *> S3B ks *> [0;0;0;0;0;0] *> ([1;1;1;1;1;1;1;1;1;1;1;1] ++ EXT1) *> r)
    Hn H23) as [tp [ws' [d0 [Ht [_ HP]]]]].
  exists tp, ws', d0. split; [exact Ht|].
  eapply evstep_trans; [apply S|]. rewrite frozen_R by exact H12. exact HP.
Qed.

(* 115 -> 238 (F488; remains with a Zl D1 tail, inv_rem115). *)
Theorem merge_pc l0 ws f e D k2: D <> [] -> count3 D = O -> Inv D D2 ->
  (3 * (wv (D ++ [D2]) + Z.of_nat k2) = 2 * 4 ^ Z.of_nat (S (length D)) - 5)%Z ->
  tb e = 3 -> e <> D3 -> ws <> [] -> t23 (toks ws ++ [ta f]) ->
  exists ks k, forall r, exists n tp ws' d0, topok tp /\
  (exists tl, ttop tp ++ toks (ws' ++ [d0]) = (3 :: toks ws ++ [ta f]) ++ tl) /\
  RecT l0 TLone (ws ++ [f; e]) D3 ([0] *> [1;1;1;1;1;1;1;0;1;1;1] *> Ercat (rev D) *> Zl D1 *>
    [0]^^(2 * k2 + Z2 (length D) + 9) *> r) -->*
  RecT (Nat.iter n (fun l => l <* [1;1;1]) l0) tp ws' d0
    ([0]^^(k - 6) *> [1;1;1;1;1;1] *> S3B ks *> [0;0;0;0;0;0] *> ([1;1;1;1;1;1;1;1;1;1;1;1] ++ EXT1) *> r).
Proof.
  intros HD H3 HI Hk He Hne Hn H23.
  destruct (H7846.merge_half l0 TLone (ws ++ [f; e]) D3 D k2 HD H3 HI Hk) as [ks [k [H12 S]]].
  exists ks, k. intros r.
  destruct (pc_RecT ws f e l0 ([0]^^(k - 6) *> [1;1;1;1;1;1] *> S3B ks *> [0;0;0;0;0;0] *> ([1;1;1;1;1;1;1;1;1;1;1;1] ++ EXT1) *> r)
    He Hne Hn H23) as [n [tp [ws' [d0 [Htp [Htl HP]]]]]].
  exists n, tp, ws', d0. split; [exact Htp|]. split; [exact Htl|].
  eapply evstep_trans; [apply S|]. rewrite frozen_R by exact H12. exact HP.
Qed.
(* Same with a 1^7 tail (the 238-digit epoch's remains, inv_rem238). *)
Theorem merge_pc_m1 l0 ws f e D k2: D <> [] -> count3 D = O -> Inv D D0 ->
  (3 * (wv (D ++ [D0]) + Z.of_nat k2) = 2 * 4 ^ Z.of_nat (S (length D)) - 5)%Z ->
  tb e = 3 -> e <> D3 -> ws <> [] -> t23 (toks ws ++ [ta f]) ->
  exists ks k, forall r, exists n tp ws' d0, topok tp /\
  (exists tl, ttop tp ++ toks (ws' ++ [d0]) = (3 :: toks ws ++ [ta f]) ++ tl) /\
  RecT l0 TLone (ws ++ [f; e]) D3 ([0] *> [1;1;1;1;1;1;1;0;1;1;1] *> Ercat (rev D) *> [1;1;1;1;1;1;1] *>
    [0]^^(2 * k2 + Z2 (length D) + 9) *> r) -->*
  RecT (Nat.iter n (fun l => l <* [1;1;1]) l0) tp ws' d0
    ([0]^^(k - 6) *> [1;1;1;1;1;1] *> S3B ks *> [0;0;0;0;0;0] *> ([1;1;1;1;1;1;1;1;1;1;1;1] ++ EXT1) *> r).
Proof.
  intros HD H3 HI Hk He Hne Hn H23.
  destruct (H7846.merge_half_m1 l0 TLone (ws ++ [f; e]) D3 D k2 HD H3 HI Hk) as [ks [k [H12 S]]].
  exists ks, k. intros r.
  destruct (pc_RecT ws f e l0 ([0]^^(k - 6) *> [1;1;1;1;1;1] *> S3B ks *> [0;0;0;0;0;0] *> ([1;1;1;1;1;1;1;1;1;1;1;1] ++ EXT1) *> r)
    He Hne Hn H23) as [n [tp [ws' [d0 [Htp [Htl HP]]]]]].
  exists n, tp, ws', d0. split; [exact Htp|]. split; [exact Htl|].
  eapply evstep_trans; [apply S|]. rewrite frozen_R by exact H12. exact HP.
Qed.
End H7846e.
Print Assumptions H7846e.merge_half_rp.
Print Assumptions H7846e.merge_lone22. Print Assumptions H7846e.merge7.
Print Assumptions H7846e.merge_f248. Print Assumptions H7846e.merge_pc. Print Assumptions H7846e.merge_pc_m1.
