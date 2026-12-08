(* Merge, second half: the F248 case (lone, d0 = D1, last two ws digits Dm, D3).
   Holdout 1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA. The first round is busycoq's right pass RP, whose D3 trigger
   rewrites the bottom Dm, D3 as D0, Dm; two token rounds (HoldMerge3.round_tok1) and three es' local rules finish. *)
From BusyCoq Require Import Individual62 ES_v3 TCGenH HoldRules HoldMerge HoldMerge2 HoldMerge3.
From Coq Require Import Ascii String List Arith ZifyNat Lia ZArith Bool NArith.
Import ListNotations.
Set Warnings "-abstract-large-number".

Module H7846d.
Import H7846c.
Notation tm := HR.tm.
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).
Ltac hr := first [exact HR.h_decode1 | exact HR.h_erase1 | exact HR.h_low1 | exact HR.h_turn1 | exact HR.h_turn2 | exact HR.h_lowexit1 | exact HR.h_fast | exact HR.h_low3 | exact HR.h_exit3_0 | exact HR.h_exit3_2 | exact HR.h_trig_m | exact HR.h_trig_1 | exact HR.h_exitT | exact HR.h_fire2 | exact HR.h_fire3_m | exact HR.h_fire3_1 | exact HR.h_turnL | exact HR.h_detach | exact HR.h_top3 | exact HR.h_era1 | exact HR.h_exhaust | exact HR.h_mark | exact HR.h_absorb | exact HR.h_opening | exact HR.h_seed | exact HR.h_rs_open | exact HR.h_low9 | exact HR.h_trig_mg | exact HR.h_trig_1g | exact HR.h_e2_0 | exact HR.h_e2_2 | exact HR.h_e3_0].

Lemma fa: forall l r, l <* Rl D1 <* [0;0] <* [0;1;1;1] <{{A}} [0;0;0;0;0;0;0;0;0] *> r -->*
  l {{A}}> [0;0;0;0;0;1;1;1;0;0;0;0;0;0;0;0;1;1;1;1;1;1;1] *> r.
Proof. intros l r. cbn [Rl]. es' & l r. Qed.

Lemma t23_count3 W: t23 (toks W) -> count3 W = O.
Proof.
  induction W as [|d W IH]; intros H; [reflexivity|].
  cbn [toks] in H. inversion H as [|? ? Ha H']; subst. inversion H' as [|? ? Hb H'']; subst.
  destruct d; cbn in Ha |- *; try lia; apply IH; exact H''.
Qed.

Lemma rp_f248 W: count3 W = O -> RP TLone [] (W ++ [Dm; D3]) [1;1;1] TLone (Dm :: D0 :: rev W).
Proof.
  intros H3. apply rp_pre; [exact H3|]. rewrite app_nil_r.
  apply RP_can; [discriminate|].
  change [1;1;1] with (@nil Sym ++ @nil Sym ++ [1;1;1]).
  eapply (RP_trig TLone (rev W) Dm D0 [] [] TLone (D0 :: rev W)).
  - right; right; reflexivity.
  - left; split; reflexivity.
  - pose proof (rp_copy0 TLone (rev (D0 :: rev W))) as Hc. rewrite rev_involutive in Hc. apply Hc.
    cbn [rev]. rewrite rev_involutive, count3_app, H3. reflexivity.
  - apply RP_can; [discriminate|]. apply RP_nil.
Qed.

Lemma pass_f248 W l0 r: W <> [] -> count3 W = O ->
  lstack (rev (W ++ [Dm; D3])) (base TLone l0) {{A}}> [0;0;0;0] *> r -->*
  decstack (W ++ [D0; Dm]) (l0 <* [1;1;1] <* [1;1;1] <* TB TLone) {{C}}> [1;1] *> r.
Proof.
  intros Hn H3. destruct W as [|t ts]; [congruence|].
  follow H7846b.erasesH. rewrite Ers_cat. repeat rewrite Str_app_assoc.
  change ([0] *> [0;0;0] *> ?X) with ([0;0;0;0] *> X).
  follow (fun R => H7846b.turnBH TLone l0 R (or_intror (or_intror eq_refl))).
  cbn [app]. rewrite dec_input, Bt_Bs.
  pose proof (rpass tm A) as S. repeat (specialize (S ltac:(hr))).
  specialize (S TLone [] (t :: ts ++ [Dm; D3]) [1;1;1] TLone (Dm :: D0 :: rev (t :: ts)) (l0 <* [1;1;1]) ([1;1] *> r)
    (rp_f248 (t :: ts) H3)).
  cbn [rev decstack] in S |- *. follow S.
  rewrite rev_app_distr, rev_involutive. cbn [rev app decstack]. rewrite <- app_assoc. finish.
Qed.
Lemma f248_0: forall X r, CE [2;2;2] 2 X {{C}}> [1;1] *> [0;1;1;1;0;0;0;0;0;0;0;0;1;1;1;1;1;1;1] *> r -->*
  tokside [2;2;2;3] X {{A}}> [0;0;0;0] *> [1;1;1;0;0;0;0;0;0;1;1;1;1;1;1;1] *> r.
Proof. intros X r. unfold CE, tokside, tok; cbn [fold_left lpow app]. es' & X r. Qed.
Lemma f248_1: forall X r, CE [2;2;2] 2 X {{C}}> [1;1] *> [1;1;1;0;0;0;0;0;0;1;1;1;1;1;1;1] *> r -->*
  tokside [2;2;2] X {{A}}> [0;0;0;0] *> [0;0;1;1;1;1;1;1;0;0;1;1;1;1;1;1;1] *> r.
Proof. intros X r. unfold CE, tokside, tok; cbn [fold_left lpow app]. es' & X r. Qed.
Lemma f248_2: forall X r, CE [2;2] 1 X {{C}}> [1;1] *> [0;0;1;1;1;1;1;1;0;0;1;1;1;1;1;1;1] *> r -->*
  tokside [2;3;3;3;3;2;2] X <* [1;0] {{C}}> r.
Proof. intros X r. unfold CE, tokside, tok; cbn [fold_left lpow app]. es' & X r. Qed.
Theorem f248_chain tau1 L r: t23 tau1 -> 1 <= length tau1 ->
  CE ((3 :: tau1) ++ [2;2;2]) 2 (L <* [0]) {{C}}> [1;1] *> [0;1;1;1;0;0;0;0;0;0;0;0;1;1;1;1;1;1;1] *> r -->*
  tokside ((3 :: tau1) ++ [2;3;3;3;3;2;2]) (L <* [1;1;1] <* [1;1;1] <* [0]) <* [1;0] {{C}}> r.
Proof.
  intros H23 Hl.
  rewrite ce_app.
  follow f248_0. rewrite <- tokside_app.
  replace ((3 :: tau1) ++ [2;2;2;3]) with (((3 :: tau1) ++ [2;2;2]) ++ [3]) by (rewrite <- app_assoc; reflexivity).
  follow (round_tok1 ((3 :: tau1) ++ [2;2;2]) 3 (L) ([1;1;1;0;0;0;0;0;0;1;1;1;1;1;1;1] *> r) ltac:(rewrite <- app_assoc; exact (tokok_of tau1 [2;2;2;3] H23 Hl ltac:(t23t) ltac:(discriminate))) ltac:(cbn; discriminate)).
  rewrite ce_app. cbn [Nat.sub].
  follow f248_1. rewrite <- tokside_app.
  replace ((3 :: tau1) ++ [2;2;2]) with (((3 :: tau1) ++ [2;2]) ++ [2]) by (rewrite <- app_assoc; reflexivity).
  follow (round_tok1 ((3 :: tau1) ++ [2;2]) 2 (L <* [1;1;1]) ([0;0;1;1;1;1;1;1;0;0;1;1;1;1;1;1;1] *> r) ltac:(rewrite <- app_assoc; exact (tokok_of tau1 [2;2;2] H23 Hl ltac:(t23t) ltac:(discriminate))) ltac:(cbn; discriminate)).
  rewrite ce_app. cbn [Nat.sub].
  follow f248_2. rewrite <- tokside_app.
  finish.
Qed.

Theorem f248_walker W l0 R: W <> [] -> t23 (toks W) ->
  lstack (D1 :: rev (W ++ [Dm; D3])) (base TLone l0) <* [0;0] <* [0;1;1;1] <{{A}} [0]^^9 *> R -->*
  tokside ((3 :: toks W) ++ [2;3;3;3;3;2;2]) (l0 <* [1;1;1] <* [1;1;1] <* [1;1;1] <* [1;1;1] <* [0]) <* [1;0] {{C}}> R.
Proof.
  intros Hn H23. pose proof (t23_count3 W H23) as H3.
  assert (Hl: 1 <= length (toks W)) by (destruct W; [congruence | cbn; lia]).
  cbn [lstack lpow]. follow fa.
  change ([0;0;0;0;0;1;1;1;0;0;0;0;0;0;0;0;1;1;1;1;1;1;1] *> R) with ([0;0;0;0] *> [0;1;1;1;0;0;0;0;0;0;0;0;1;1;1;1;1;1;1] *> R).
  follow (pass_f248 W l0 ([0;1;1;1;0;0;0;0;0;0;0;0;1;1;1;1;1;1;1] *> R) Hn H3).
  replace (W ++ [D0; Dm]) with ((W ++ [D0]) ++ [Dm]) by (rewrite <- app_assoc; reflexivity).
  rewrite (ce_eq TLone (W ++ [D0]) Dm (l0 <* [1;1;1] <* [1;1;1]) (or_intror (or_intror (or_intror eq_refl)))).
  replace (ttop TLone ++ toks (W ++ [D0]) ++ [ta Dm]) with ((3 :: toks W) ++ [2;2;2]) by (rewrite toks_app; cbn; rewrite <- app_assoc; reflexivity).
  cbn [tb Nat.sub].
  follow (f248_chain (toks W) (l0 <* [1;1;1] <* [1;1;1]) R H23 Hl). finish.
Qed.

(* F248's frozen token list (frozen_walkers.json) is 3 :: toks (W ++ [Dm; D3]) ++ toks [D1] for this W. *)
Example f248_fits: let W := H7846b.dgs "2mm101mm120m1m1111m211221m0m1mm10m21m01020mm1110011221120m" in
  3 :: toks (W ++ [Dm; D3]) ++ toks [D1] =
  [3;3;2;2;3;2;3;3;3;2;2;3;3;2;3;2;3;3;3;3;2;2;2;2;3;3;3;2;3;3;3;3;3;3;3;3;3;2;3;3;2;3;3;3;3;3;2;3;2;3;3;2;3;2;2;2;3;3;3;2;3;2;3;3;3;2;2;2;3;3;2;3;3;2;3;2;2;3;3;2;2;3;2;2;2;2;3;2;3;3;3;3;3;3;3;2;2;2;2;3;3;3;3;3;2;3;2;3;3;3;3;3;2;2;2;2;3;2;3;4;3;3;3]
  /\ W <> [] /\ t23 (toks W).
Proof. cbn zeta. split; [vm_compute; reflexivity|]. split; [discriminate|]. vm_compute. t23t. Qed.
(* Token form back to busycoq's RecT: any valid token list is a counter. *)
Lemma tok_RecT tau L r: tokok tau -> exists tp ws d0, topok tp /\ count3 (ws ++ [d0]) = O /\
  ttop tp ++ toks (ws ++ [d0]) = tau /\ tokside tau (L <* [0]) <* [1;0] {{C}}> r = RecT L tp ws d0 r.
Proof.
  intros Ht. destruct (read_tok tau Ht) as [tp [V [Htp [Hn [H3 HV]]]]].
  destruct (exists_last Hn) as [ws [d0 Hv]]. subst V.
  exists tp, ws, d0. split; [exact Htp|]. split; [exact H3|]. split; [exact HV|].
  unfold RecT. replace (d0 :: rev ws) with (rev (ws ++ [d0])) by (rewrite rev_app_distr; reflexivity).
  rewrite lstack_tok', HV. reflexivity.
Qed.

Lemma tok_RecT3 tau L r: tokok tau -> exists tp ws d0, topok tp /\
  ttop tp ++ toks (ws ++ [d0]) = tau ++ [4;3;2;2;2;2] /\
  tokside (tau ++ [4;3;2;2;2;2]) (L <* [0]) <* [1;0] {{C}}> r = RecT L tp ws d0 r.
Proof.
  intros Ht. destruct (read_tok tau Ht) as [tp [V [Htp [_ [_ HV]]]]].
  exists tp, (V ++ [D3; D0]), D0. split; [exact Htp|].
  assert (E: ttop tp ++ toks ((V ++ [D3; D0]) ++ [D0]) = tau ++ [4;3;2;2;2;2])
    by (rewrite <- HV, !toks_app, <- !app_assoc; reflexivity).
  split; [exact E|].
  unfold RecT. replace (D0 :: rev (V ++ [D3; D0])) with (rev ((V ++ [D3; D0]) ++ [D0])) by (rewrite rev_app_distr; reflexivity).
  rewrite lstack_tok', E. reflexivity.
Qed.

Theorem f248_RecT W l0 R: W <> [] -> t23 (toks W) -> exists tp ws d0,
  ttop tp ++ toks (ws ++ [d0]) = (3 :: toks W) ++ [2;3;3;3;3;2;2] /\ count3 (ws ++ [d0]) = O /\
  lstack (D1 :: rev (W ++ [Dm; D3])) (base TLone l0) <* [0;0] <* [0;1;1;1] <{{A}} [0]^^9 *> R -->*
  RecT (l0 <* [1;1;1] <* [1;1;1] <* [1;1;1] <* [1;1;1]) tp ws d0 R.
Proof.
  intros Hn H23.
  assert (Hl: 1 <= length (toks W)) by (destruct W; [congruence | cbn; lia]).
  destruct (tok_RecT ((3 :: toks W) ++ [2;3;3;3;3;2;2]) (l0 <* [1;1;1] <* [1;1;1] <* [1;1;1] <* [1;1;1]) R
    (tokok_of (toks W) [2;3;3;3;3;2;2] H23 Hl ltac:(t23t) ltac:(discriminate))) as [tp [ws [d0 [_ [H3 [Ht E]]]]]].
  exists tp, ws, d0. split; [exact Ht|]. split; [exact H3|]. rewrite <- E. apply f248_walker; assumption.
Qed.

Ltac chk HE HC := match type of HE with _ -->* ?X => match type of HC with ?Y -->* _ => constr_eq X Y end end.
Theorem pc_RecT ws f e l0 R: tb e = 3 -> e <> D3 -> ws <> [] -> t23 (toks ws ++ [ta f]) -> exists k tp ws' d0,
  topok tp /\ (exists tl, ttop tp ++ toks (ws' ++ [d0]) = (3 :: toks ws ++ [ta f]) ++ tl) /\
  lstack (D3 :: rev (ws ++ [f; e])) (base TLone l0) <* [0;0] <* [0;1;1;1] <{{A}} [0]^^9 *> R -->*
  RecT (Nat.iter k (fun l => l <* [1;1;1]) l0) tp ws' d0 R.
Proof.
  intros He Hne Hn H23.
  assert (Hl: 1 <= length (toks ws ++ [ta f])) by (rewrite app_length; cbn; lia).
  assert (Hok: tokok (3 :: toks ws ++ [ta f])) by (exists (toks ws ++ [ta f]); split; [reflexivity|]; split; [exact H23|];
    destruct ws; [congruence|]; cbn; lia).
  pose proof (pc_entry ws f e l0 R He) as HE.
  destruct e; try discriminate He; try (exfalso; apply Hne; reflexivity).
  all: destruct f.
  all: cbn [ta tb] in *.
  all: first
   [ exists 5; pose proof (pc3_chain_m _ l0 R H23 Hl) as HC; chk HE HC
   | exists 4; pose proof (pc3_chain_0 _ l0 R H23 Hl) as HC; chk HE HC
   | exists 5; pose proof (pc3_chain_1 _ l0 R H23 Hl) as HC; chk HE HC
   | exists 4; pose proof (pc3_chain_2 _ l0 R H23 Hl) as HC; chk HE HC ].
  all: match type of HC with _ -->* tokside ((3 :: ?T1) ++ ?TL) (?LL <* [0]) <* [1;0] {{C}}> _ =>
    first [ destruct (tok_RecT ((3 :: T1) ++ TL) LL R (tokok_of T1 TL H23 Hl ltac:(t23t) ltac:(discriminate)))
              as [tp [ws' [d0 [Htp [_ [Ht E]]]]]]
          | destruct (tok_RecT3 (3 :: T1) LL R Hok) as [tp [ws' [d0 [Htp [Ht E]]]]] ] end.
  all: exists tp, ws', d0; split; [exact Htp|]; split; [eexists; exact Ht|].
  all: exact (eq_rect _ (fun c => _ -->* c) (evstep_trans _ _ _ _ HE HC) _ E).
Qed.

(* F56 and F488 fit pc_walker and pc_RecT. *)
Example f56_fits: let ws := H7846b.dgs "0mm1220021" in
  3 :: toks (ws ++ [D0; Dm]) ++ toks [D3] = [3;2;2;2;3;2;3;3;3;3;2;3;2;2;2;2;2;3;2;3;3;2;2;2;3;4;3]
  /\ tb Dm = 3 /\ Dm <> D3 /\ ws <> [] /\ t23 (toks ws ++ [ta D0]).
Proof. cbn zeta. split; [vm_compute; reflexivity|]. split; [reflexivity|]. split; [discriminate|]. split; [discriminate|]. vm_compute. t23t. Qed.

Example f488_fits: let ws := H7846b.dgs "212m1211212221112002012110221m2m021011002mm20211m1020m112mm12002000m2m202m11m1m020m0m1m120112m2mm20m11m0010m212020mmm0" in
  3 :: toks (ws ++ [D0; D1]) ++ toks [D3] = [3;3;2;3;3;3;2;2;3;3;3;3;2;3;3;3;3;3;2;3;3;3;2;3;2;3;2;3;3;3;3;3;3;3;2;2;2;2;2;3;2;2;2;3;3;3;2;3;3;3;3;2;2;3;2;3;2;3;3;2;3;3;2;2;3;2;2;3;2;3;3;2;2;3;3;3;3;2;2;2;2;3;2;2;3;2;3;3;2;2;2;3;2;3;3;3;3;2;3;3;3;2;2;3;2;2;2;2;3;3;3;3;3;3;2;2;3;2;3;3;3;3;2;2;2;2;2;3;2;2;2;2;2;2;2;2;3;3;2;2;3;3;2;2;2;3;2;2;3;3;3;3;3;2;3;3;3;2;3;2;2;3;2;2;2;2;3;2;2;2;3;3;3;2;3;3;3;3;2;2;2;3;3;3;3;3;2;2;3;3;2;2;3;2;3;3;2;2;2;2;3;3;3;3;3;2;3;2;2;2;2;3;3;2;2;2;3;3;2;3;3;3;2;2;2;3;2;2;2;2;3;2;3;2;3;2;2;2;2;3;3;4;3]
  /\ tb D1 = 3 /\ D1 <> D3 /\ ws <> [] /\ t23 (toks ws ++ [ta D0]).
Proof. cbn zeta. split; [vm_compute; reflexivity|]. split; [reflexivity|]. split; [discriminate|]. split; [discriminate|]. vm_compute. t23t. Qed.

End H7846d.
Print Assumptions H7846d.f248_walker. Print Assumptions H7846c.pc_walker. Print Assumptions H7846d.f248_RecT. Print Assumptions H7846d.pc_RecT.
