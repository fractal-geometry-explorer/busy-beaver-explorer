(* Merge, second half, for the holdout 1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA: after the first half (HoldMerge.v)
   the old walker is frozen with the A head at its right end. Its tokens re-pair: a lone counter whose last digit
   ends in a 2-token is, on the tape, a TDig counter followed by 1^2 (lone_repair). When the re-paired digits end in
   Dm, busycoq's restart chain (rs_open, low9, sweeps, trig_mg, e2_0, lowexit1) runs for this TDig top as it does for
   a lone one, and the walker resumes as a TDig counter (frozen_restart). *)
From BusyCoq Require Import Individual62 ES_v3 TCGenH HoldRules HoldMerge.
From Coq Require Import Ascii String List Arith ZifyNat Lia ZArith Bool NArith.
Import ListNotations.
Set Warnings "-abstract-large-number".

Module H7846b.
Notation tm := HR.tm.
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).
Notation EXT1 := HR.EXT1.
Ltac hr := first [exact HR.h_decode1 | exact HR.h_erase1 | exact HR.h_low1 | exact HR.h_turn1 | exact HR.h_turn2 | exact HR.h_lowexit1 | exact HR.h_fast | exact HR.h_low3 | exact HR.h_exit3_0 | exact HR.h_exit3_2 | exact HR.h_trig_m | exact HR.h_trig_1 | exact HR.h_exitT | exact HR.h_fire2 | exact HR.h_fire3_m | exact HR.h_fire3_1 | exact HR.h_turnL | exact HR.h_detach | exact HR.h_top3 | exact HR.h_era1 | exact HR.h_exhaust | exact HR.h_mark | exact HR.h_absorb | exact HR.h_opening | exact HR.h_seed | exact HR.h_rs_open | exact HR.h_low9 | exact HR.h_trig_mg | exact HR.h_trig_1g | exact HR.h_e2_0 | exact HR.h_e2_2 | exact HR.h_e3_0].

Lemma erasesH ds l r: lstack ds l {{A}}> [0;0;0;0] *> r -->* l {{A}}> [0] *> Ers ds *> r.
Proof. eapply (erases tm A); hr. Qed.
Lemma turnBH tp l r: topok tp -> base tp l {{A}}> [0;0;0;0] *> r -->* l <* [1;1;1] <* TB tp {{C}}> [1;1] *> r.
Proof. intros H. eapply (turnB tm A); try hr. exact H. Qed.
Lemma backH tp ds W e R: topok tp ->
  decstack ds (W <* TB tp) <* [1] {{A}}> [0] *> Er e *> R -->*
  W <* [1;1;1] <* TB tp {{C}}> [1;1] *> Ercat (rev ds) *> Er' e *> R.
Proof. intros H. eapply (back tm A); try hr. exact H. Qed.
Lemma rcopy_tp tp ds W R: ds <> [] -> count3 ds = O ->
  W <* TB tp {{C}}> [1;1] *> Ercat (rev ds) *> R -->* decstack ds (W <* TB tp) {{C}}> [1;1] *> R.
Proof.
  intros Hn H3. rewrite (dec_inputB ds R Hn).
  pose proof (rp_copy tp ds H3 []) as Hc. rewrite app_nil_r in Hc.
  pose proof (rpass tm A) as S. repeat (specialize (S ltac:(hr))).
  specialize (S tp [] ds [] tp (rev ds) W ([1;1] *> R) Hc).
  rewrite rev_involutive in S. cbn [rev decstack] in S. exact S.
Qed.

(* busycoq's restart, for any top the counter's sweeps can turn at (TDig D1, TDig D2 or lone). *)
Lemma restart_tp tp W' l0 r: topok tp -> count3 W' = O ->
  lstack (rev (W' ++ [Dm])) (base tp l0) <* [1;1;0] <* [0;0] <* [1;1;1] {{A}}> [0]^^10 *> r -->*
  RecT (l0 <* [1]^^9) tp (W' ++ [D2]) D2 r.
Proof.
  intros Htp H3. change ([0]^^10 *> r) with ([0;0;0;0;0;0;0;0] *> [0;0] *> r).
  follow HR.h_rs_open. follow HR.h_low9.
  change ([0;0;0;0;0;0;0;0;0;0;0;1;1;1;1;1;1;1] *> r) with ([0;0;0;0] *> ([0;0;0;0;0;0;0] *> [1;1;1;1;1;1;1] *> r)).
  follow erasesH. rewrite Ers_cat. repeat rewrite Str_app_assoc.
  change ([0] *> [0;0;0] *> Ercat (rev (W' ++ [Dm])) *> ?R) with ([0;0;0;0] *> Ercat (rev (W' ++ [Dm])) *> R).
  follow (fun R => turnBH tp l0 R Htp).
  assert (H3m: count3 (W' ++ [Dm]) = O) by (rewrite count3_app, H3; reflexivity).
  follow (fun R => rcopy_tp tp (W' ++ [Dm]) (l0 <* [1;1;1]) R (app_cons_nn W' Dm []) H3m).
  rewrite decstack_app. change ([1;1] *> [0;0;0;0;0;0;0] *> ?R) with ([1;1;0;0] *> [0;0;0;0;0] *> R).
  follow HR.h_trig_mg. follow (fun R => backH tp W' (l0 <* [1;1;1]) D0 R Htp).
  rewrite <- (Str_app_assoc (Ercat (rev W')) (Er' D0)), <- Ercat_snoc.
  assert (H30: count3 (W' ++ [D0]) = O) by (rewrite count3_app, H3; reflexivity).
  follow (fun R => rcopy_tp tp (W' ++ [D0]) (l0 <* [1;1;1] <* [1;1;1]) R (app_cons_nn W' D0 []) H30).
  rewrite decstack_app. change ([1;1] *> [0;0;0;0;0] *> ?R) with ([1;1;0;0;0;0] *> [0] *> R).
  follow HR.h_e2_0. follow (fun R => backH tp W' (l0 <* [1;1;1] <* [1;1;1]) D2 R Htp).
  rewrite <- (Str_app_assoc (Ercat (rev W')) (Er' D2)), <- Ercat_snoc.
  assert (H32: count3 (W' ++ [D2]) = O) by (rewrite count3_app, H3; reflexivity).
  follow (fun R => rcopy_tp tp (W' ++ [D2]) (l0 <* [1;1;1] <* [1;1;1] <* [1;1;1]) R (app_cons_nn W' D2 []) H32).
  change ([1;1] *> [0] *> [1;1;1;1;1;1;1] *> r) with ([1;1;0;1;1;1;1;1;1;1] *> r). follow HR.h_lowexit1.
  change (decstack (W' ++ [D2]) (l0 <* [1;1;1] <* [1;1;1] <* [1;1;1] <* TB tp) <* [1;0;1;1;0;1;1;1;0;1])
    with (decstack (W' ++ [D2]) (l0 <* [1;1;1] <* [1;1;1] <* [1;1;1] <* TB tp) <* [1] <* Rl D2 <* [1;0]).
  rewrite dec_l, (TB_base tp _ (topok_tb _ Htp)). unfold RecT. cbn [lstack].
  replace (l0 <* [1;1;1] <* [1;1;1] <* [1;1;1]) with (l0 <* [1]^^9) by (rewrite !side_app; reflexivity).
  finish.
Qed.

(* Re-pairing: a lone counter's tokens 3 :: toks (ws ++ [d0]) read as a TDig top t, digits REP, and one last 2-token. *)
Lemma lone_repair t REP ws d0 l0: toks (t :: REP) ++ [2] = 3 :: toks (ws ++ [d0]) ->
  lstack (d0 :: rev ws) (base TLone l0) = lstack (rev REP) (base (TDig t) l0) <* [1;1;0].
Proof.
  intros H. rewrite !lstack_tok. rewrite rev_involutive.
  replace (rev (d0 :: rev ws)) with (ws ++ [d0]) by (cbn [rev]; rewrite rev_involutive; reflexivity).
  change (base TLone l0) with (tokside [3] (l0 <* [0])).
  replace (base (TDig t) l0) with (tokside [ta t; tb t] (l0 <* [0])) by (destruct t; reflexivity).
  change (tokside (toks REP) (tokside [ta t; tb t] (l0 <* [0])) <* [1;1;0])
    with (tokside [2] (tokside (toks REP) (tokside [ta t; tb t] (l0 <* [0])))).
  unfold tokside. rewrite <- !fold_left_app. f_equal.
  cbn [app]. rewrite <- H. reflexivity.
Qed.

Lemma frozen_restart t W' ws d0 l0 R: t = D1 \/ t = D2 -> count3 W' = O ->
  toks (t :: W' ++ [Dm]) ++ [2] = 3 :: toks (ws ++ [d0]) ->
  lstack (d0 :: rev ws) (base TLone l0) <* [0;0] <* [0;1;1;1] <{{A}} [0]^^9 *> R -->*
  RecT (l0 <* [1]^^9) (TDig t) (W' ++ [D2]) D2 R.
Proof.
  intros Ht H3 Hk. rewrite (lone_repair t (W' ++ [Dm]) ws d0 l0 Hk).
  change (lstack (rev (W' ++ [Dm])) (base (TDig t) l0) <* [1;1;0] <* [0;0] <* [0;1;1;1] <{{A}} [0]^^9 *> R)
    with (lstack (rev (W' ++ [Dm])) (base (TDig t) l0) <* [1;1;0] <* [0;0] <* [1;1;1] {{A}}> [0]^^10 *> R).
  apply restart_tp; [unfold topok; destruct Ht as [-> | ->]; auto | exact H3].
Qed.

(* The same when the walker's last token is a 3 (d0 = Dm, D1 or D3 in the lone reading): one zero more. *)
Lemma rs3: forall l r, l <* [1;1;1;0] <* [0;0] <* [1;1;1] {{A}}> [0;0;0;0;0;0;0;0;0;0] *> r -->*
  l {{A}}> [0;0;0;0;0;0;0;0;0;0;0;0;1;1;1;1;1;1;1] *> r.
Proof. Timeout 300 hrule. Qed.

Lemma restart3_tp tp W' l0 r: topok tp -> count3 W' = O ->
  lstack (rev (W' ++ [Dm])) (base tp l0) <* [1;1;1;0] <* [0;0] <* [1;1;1] {{A}}> [0]^^10 *> r -->*
  RecT (l0 <* [1]^^9) tp (W' ++ [D3]) D0 r.
Proof.
  intros Htp H3. change ([0]^^10 *> r) with ([0;0;0;0;0;0;0;0;0;0] *> r).
  follow rs3.
  change ([0;0;0;0;0;0;0;0;0;0;0;0;1;1;1;1;1;1;1] *> r) with ([0;0;0;0] *> ([0;0;0;0;0;0;0;0] *> [1;1;1;1;1;1;1] *> r)).
  follow erasesH. rewrite Ers_cat. repeat rewrite Str_app_assoc.
  change ([0] *> [0;0;0] *> Ercat (rev (W' ++ [Dm])) *> ?R) with ([0;0;0;0] *> Ercat (rev (W' ++ [Dm])) *> R).
  follow (fun R => turnBH tp l0 R Htp).
  assert (H3m: count3 (W' ++ [Dm]) = O) by (rewrite count3_app, H3; reflexivity).
  follow (fun R => rcopy_tp tp (W' ++ [Dm]) (l0 <* [1;1;1]) R (app_cons_nn W' Dm []) H3m).
  rewrite decstack_app. change ([1;1] *> [0;0;0;0;0;0;0;0] *> ?R) with ([1;1;0;0] *> [0;0;0;0;0;0] *> R).
  follow HR.h_trig_mg. follow (fun R => backH tp W' (l0 <* [1;1;1]) D0 R Htp).
  rewrite <- (Str_app_assoc (Ercat (rev W')) (Er' D0)), <- Ercat_snoc.
  assert (H30: count3 (W' ++ [D0]) = O) by (rewrite count3_app, H3; reflexivity).
  follow (fun R => rcopy_tp tp (W' ++ [D0]) (l0 <* [1;1;1] <* [1;1;1]) R (app_cons_nn W' D0 []) H30).
  rewrite decstack_app. change ([1;1] *> [0;0;0;0;0;0] *> ?R) with ([1;1;0;0;0;0] *> [0;0] *> R).
  follow HR.h_e2_0. follow (fun R => backH tp W' (l0 <* [1;1;1] <* [1;1;1]) D2 R Htp).
  rewrite <- (Str_app_assoc (Ercat (rev W')) (Er' D2)), <- Ercat_snoc.
  assert (H32: count3 (W' ++ [D2]) = O) by (rewrite count3_app, H3; reflexivity).
  follow (fun R => rcopy_tp tp (W' ++ [D2]) (l0 <* [1;1;1] <* [1;1;1] <* [1;1;1]) R (app_cons_nn W' D2 []) H32).
  rewrite decstack_app.
  change ([1;1] *> [0;0] *> [1;1;1;1;1;1;1] *> r) with ([1;1;0;0;1;1;1;1;1;1;1] *> r). follow HR.h_exit3_2.
  change (decstack W' (l0 <* [1;1;1] <* [1;1;1] <* [1;1;1] <* TB tp) <* [1;0;1;1;0;1;1;0;1;1;1;0;1;1;1;1;0;1])
    with (decstack W' (l0 <* [1;1;1] <* [1;1;1] <* [1;1;1] <* TB tp) <* [1] <* Rl D3 <* Rl D0 <* [1;0]).
  rewrite dec_l, (TB_base tp _ (topok_tb _ Htp)). unfold RecT. rewrite rev_app_distr. cbn [rev app lstack].
  replace (l0 <* [1;1;1] <* [1;1;1] <* [1;1;1]) with (l0 <* [1]^^9) by (rewrite !side_app; reflexivity).
  finish.
Qed.

Lemma lone_repair3 t REP ws d0 l0: toks (t :: REP) ++ [3] = 3 :: toks (ws ++ [d0]) ->
  lstack (d0 :: rev ws) (base TLone l0) = lstack (rev REP) (base (TDig t) l0) <* [1;1;1;0].
Proof.
  intros H. rewrite !lstack_tok. rewrite rev_involutive.
  replace (rev (d0 :: rev ws)) with (ws ++ [d0]) by (cbn [rev]; rewrite rev_involutive; reflexivity).
  change (base TLone l0) with (tokside [3] (l0 <* [0])).
  replace (base (TDig t) l0) with (tokside [ta t; tb t] (l0 <* [0])) by (destruct t; reflexivity).
  change (tokside (toks REP) (tokside [ta t; tb t] (l0 <* [0])) <* [1;1;1;0])
    with (tokside [3] (tokside (toks REP) (tokside [ta t; tb t] (l0 <* [0])))).
  unfold tokside. rewrite <- !fold_left_app. f_equal.
  cbn [app]. rewrite <- H. reflexivity.
Qed.

Lemma frozen_restart3 t W' ws d0 l0 R: t = D1 \/ t = D2 -> count3 W' = O ->
  toks (t :: W' ++ [Dm]) ++ [3] = 3 :: toks (ws ++ [d0]) ->
  lstack (d0 :: rev ws) (base TLone l0) <* [0;0] <* [0;1;1;1] <{{A}} [0]^^9 *> R -->*
  RecT (l0 <* [1]^^9) (TDig t) (W' ++ [D3]) D0 R.
Proof.
  intros Ht H3 Hk. rewrite (lone_repair3 t (W' ++ [Dm]) ws d0 l0 Hk).
  change (lstack (rev (W' ++ [Dm])) (base (TDig t) l0) <* [1;1;1;0] <* [0;0] <* [0;1;1;1] <{{A}} [0]^^9 *> R)
    with (lstack (rev (W' ++ [Dm])) (base (TDig t) l0) <* [1;1;1;0] <* [0;0] <* [1;1;1] {{A}}> [0]^^10 *> R).
  apply restart3_tp; [unfold topok; destruct Ht as [-> | ->]; auto | exact H3].
Qed.

Lemma S3B_snoc ks k: S3B (ks ++ [k]) = [0]^^k ++ [1;1;1;1;1;1] ++ S3B ks.
Proof.
  induction ks as [|a ks IH]; cbn [app S3B].
  - reflexivity.
  - rewrite IH, <- !app_assoc. reflexivity.
Qed.

(* The whole merge, for a lone walker whose re-paired digits end in Dm (the 22 -> 52 epoch merge is of this kind,
   see f116 below): the walker meets the remains (busycoq's s1_low1 case), the remains count to their maximum and
   drop into trail blocks (s2_run), the sweep turns them into marks, and the frozen walker restarts as a TDig counter
   whose nearest mark is k zeros away. *)
Theorem merge_lone l0 ws d0 D k2 t W': D <> [] -> count3 D = O -> Inv D D2 ->
  (3 * (wv (D ++ [D2]) + Z.of_nat k2) = 2 * 4 ^ Z.of_nat (S (length D)) - 5)%Z ->
  t = D1 \/ t = D2 -> count3 W' = O -> toks (t :: W' ++ [Dm]) ++ [2] = 3 :: toks (ws ++ [d0]) ->
  exists ks k, 6 <= k /\ forall r,
  RecT l0 TLone ws d0 ([0] *> [1;1;1;1;1;1;1;0;1;1;1] *> Ercat (rev D) *> Zl D1 *>
    [0]^^(2 * k2 + Z2 (length D) + 9) *> r) -->*
  RecT (l0 <* [1]^^9) (TDig t) (W' ++ [D2]) D2
    ([0]^^k *> [1;1;1;1;1;1] *> S3B ks *> [0;0;0;0;0;0] *> ([1;1;1;1;1;1;1;1;1;1;1;1] ++ EXT1) *> r).
Proof.
  intros HD H3 HI Hk Ht H3W Htk.
  destruct (H7846.merge_half l0 TLone ws d0 D k2 HD H3 HI Hk) as [ks [k [H12 S]]].
  exists ks, (k - 6). split; [lia|]. intros r.
  follow (S r). rewrite S3B_snoc.
  assert (E: [0]^^k = [0]^^6 ++ [0]^^(k - 6)) by (rewrite <- lpow_add; f_equal; lia).
  rewrite E, !Str_app_assoc. change ([0;0;0] *> [0]^^6 *> ?X) with ([0]^^9 *> X).
  apply frozen_restart; assumption.
Qed.

(* The frozen walker of the real run's 22 -> 52 epoch merge (F116 in shapes3e8.txt, at macro step 940215):
   lone, 28 digits; re-paired it is TDig D2 with 27 digits ending in Dm, so merge_lone applies to it. *)
Definition dgs (s : string) : list dg :=
  let fix go s := match s with
    | EmptyString => [] | String c s => (match c with "m"%char => Dm | "0"%char => D0 | "1"%char => D1
                                          | "2"%char => D2 | _ => D3 end) :: go s end in go s.
Example f116: toks (D2 :: dgs "221020m2021m20mmm1m002mm1m" ++ [Dm]) ++ [2] = 3 :: toks (dgs "mmm2m0010mm2100221220m02122" ++ [D2])
  /\ count3 (dgs "221020m2021m20mmm1m002mm1m") = O.
Proof. split; vm_compute; reflexivity. Qed.
End H7846b.
Print Assumptions H7846b.frozen_restart.
Print Assumptions H7846b.merge_lone.
Print Assumptions H7846b.frozen_restart3.
