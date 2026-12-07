(* Existence of the odd-gap borrow for a standard counter word, with value, invariant and cell count. *)
From BusyCoq Require Import Individual62 ES_v3 TCGenD ExhaustD RPXr RPX RPXE IncXr IncX IncX2 TC_Borrow BorXr OddX.
From Coq Require Import List Lia ZArith.
Import ListNotations.
Open Scope list_scope.
Module OddX2.
Import Ours RPX RPXE IncX IncX2 OddX.

(* the low digit a pass leaves behind *)
Definition lowout (x : dx) : dg := match x with Sd D3 => Dm | Sd d => d | P0 => D0 | P2 => D2 | PM => D2 | F4 => D0 end.
Lemma thru_low p c p' c': thru p c = Some (p', c') -> c' = Sd (lowout c).
Proof. intros H. destruct p as [[]| | | |]; destruct c as [[]| | | |]; cbn in H; try discriminate; injection H as <- <-; reflexivity. Qed.
Lemma rst_low p c e n: rst p c = Some (e, n) -> lowout n = lowout c.
Proof. intros H. destruct p as [[]| | | |]; destruct c as [[]| | | |]; cbn in H; try discriminate; injection H as <- <-; reflexivity. Qed.
Lemma lowout_n3 x: lowout x <> D3.
Proof. destruct x as [[]| | | |]; discriminate. Qed.

Lemma rpn_head tp rout ds tx tp' rout': RPN tp rout ds tx tp' rout' ->
  forall ds0 x, ds = ds0 ++ [x] -> exists rest, rout' = Sd (lowout x) :: rest.
Proof.
  induction 1 as [tp rout | tp rout d ds tx tp' rout' Hd HR IH | tp rout p c p' c' ds tx tp' rout' Ht HR IH
                 | tp rout p c e n ds tx1 tp1 rout2 tx2 tp' rout' Htp Hr H1 IH1 H2 IH2]; intros ds0 x E.
  - destruct ds0; discriminate.
  - destruct ds0 as [|y ds0]; cbn in E; injection E as <- E.
    + subst ds. inversion HR; subst. exists rout. destruct d; try congruence; reflexivity.
    + exact (IH ds0 x E).
  - destruct ds0 as [|y ds0]; cbn in E; injection E as <- E.
    + subst ds. inversion HR; subst. exists (p' :: rout). rewrite (thru_low _ _ _ _ Ht). reflexivity.
    + exact (IH ds0 x E).
  - destruct ds0 as [|y ds0]; cbn in E; injection E as <- E.
    + subst ds. destruct (IH2 [] n eq_refl) as [rest Er]. exists rest. rewrite Er, (rst_low _ _ _ _ Hr). reflexivity.
    + destruct (IH2 (n :: ds0) x ltac:(rewrite E; reflexivity)) as [rest Er]. exists rest. exact Er.
Qed.

(* standard words *)
Definition isstd (x : dx) : Prop := exists d, x = Sd d.
Definition allstd (w : list dx) := Forall isstd w.
Lemma rpn_std tp rout ds tx tp' rout': RPN tp rout ds tx tp' rout' -> allstd rout -> allstd ds -> allstd rout'.
Proof.
  induction 1 as [tp rout | tp rout d ds tx tp' rout' Hd HR IH | tp rout p c p' c' ds tx tp' rout' Ht HR IH
                 | tp rout p c e n ds tx1 tp1 rout2 tx2 tp' rout' Htp Hr H1 IH1 H2 IH2]; intros Hr0 Hd0.
  - exact Hr0.
  - inversion Hd0; subst. apply IH; [constructor; auto | auto].
  - inversion Hr0; subst. inversion Hd0; subst. destruct H1 as [a ->]. destruct H3 as [b ->].
    destruct a; destruct b; cbn in Ht; try discriminate; injection Ht as <- <-;
    apply IH; auto; repeat constructor; auto; eexists; reflexivity.
  - inversion Hr0; subst. inversion Hd0; subst. destruct H3 as [a ->]. destruct H5 as [b ->].
    assert (He: isstd e /\ isstd n) by
      (destruct a; destruct b; cbn in Hr; try discriminate; injection Hr as <- <-; split; eexists; reflexivity).
    apply IH2.
    + apply IH1; [constructor|]. unfold allstd. apply Forall_rev. constructor; [apply He | exact H4].
    + constructor; [apply He | exact H6].
Qed.

Definition stdq (q : st) : bool := match q with Q4 | Q5 => false | _ => true end.
Lemma runq_std w: allstd w -> forall q q', stdq q = true -> runq q w = Some q' -> stdq q' = true.
Proof.
  induction 1 as [|x w [d ->] _ IH]; intros q q' Hq E; cbn in E; [injection E as <-; exact Hq|].
  destruct (del q (Sd d)) as [q2|] eqn:Ed; [|discriminate]. apply (IH q2); [|exact E].
  destruct q; destruct d; cbn in Ed; try discriminate; injection Ed as <-; reflexivity.
Qed.

(* the value of a word that drives the automaton into Q0, Z0, Z3 *)
Lemma runq_val w: forall q, runq S0 w = Some q ->
  (q = S0 -> w = []) /\
  (q = Q0 -> (3 * wvx w + 4 ^ Z.of_nat (length w) = 1 \/ 6 * wvx w = 4 ^ Z.of_nat (length w) + 2)%Z) /\
  (q = Z0 -> (6 * wvx w = 4 ^ Z.of_nat (length w) - 4)%Z) /\
  (q = Z3 -> (6 * wvx w = 4 ^ Z.of_nat (length w) + 2)%Z).
Proof.
  induction w as [|x w IH] using rev_ind; intros q E.
  - cbn in E. injection E as <-. repeat split; intros; try discriminate; reflexivity.
  - rewrite runq_app in E. destruct (runq S0 w) as [s|] eqn:Es; [|discriminate].
    destruct (IH s eq_refl) as (I0 & I1 & I2 & I3).
    rewrite wvx_snoc, length_app. cbn [length]. rewrite Nat2Z.inj_add, Z.pow_add_r by lia. change (4 ^ Z.of_nat 1)%Z with 4%Z.
    destruct s; destruct x as [[]| | | |]; cbn in E; try discriminate; injection E as <-;
    repeat split; intros Hq; try discriminate; cbn [dvx dv];
    try (specialize (I0 eq_refl); subst w; cbn; lia);
    try (specialize (I1 eq_refl); lia); try (specialize (I2 eq_refl); lia); try (specialize (I3 eq_refl); lia).
Qed.

(* finite facts *)
Lemma fb0 s p: stdq s = true -> p <> D3 -> runq s [Sd p; Sd D0] <> None ->
  runq s [bor0 p; Sd D2; Sd D0] <> None \/ runq s [Sd p] = Some Q0.
Proof. intros Hs Hp. destruct s; try discriminate; destruct p; try congruence; cbn; intros H; first [left; discriminate | right; reflexivity | exfalso; apply H; reflexivity]. Qed.
Lemma fb1 s p: runq s [Sd p; Sd D1] <> None -> runq s [Sd p; Sd Dm; Sd D0] <> None.
Proof. destruct s; destruct p; cbn; intros H; first [discriminate | exfalso; apply H; reflexivity]. Qed.
Lemma fb2 s p: runq s [Sd p; Sd D3] <> None -> runq s [Sd p; Sd D0; Sd D0] <> None.
Proof. destruct s; destruct p; cbn; intros H; first [discriminate | exfalso; apply H; reflexivity]. Qed.
Lemma fb3d s p: stdq s = true -> p = D0 \/ p = D2 -> runq s [Sd p; Sd D3] <> None ->
  runq s [pr3 p; Sd D1; Sd D0] <> None \/ runq s [Sd p] = Some Z0.
Proof. intros Hs [-> | ->]; destruct s; try discriminate; cbn; intros H; first [left; discriminate | right; reflexivity | exfalso; apply H; reflexivity]. Qed.
Lemma fb3p_in s p x: up3 p = Some x -> runq s [Sd p; Sd D3] <> None -> runq s [x] <> None.
Proof. destruct p; cbn; intros Hx; try discriminate; injection Hx as <-; destruct s; cbn; intros H; first [discriminate | exfalso; apply H; reflexivity]. Qed.
Lemma fb3p_out s q: q = D0 \/ q = D2 -> runq s [Sd q] <> None -> runq s [bor0 q; Sd D1; Sd D0] <> None.
Proof. intros [-> | ->]; destruct s; cbn; intros H; first [discriminate | exfalso; apply H; reflexivity]. Qed.

Definition nondeg (ws : list dx) (d0 : dg) : Prop :=
  (d0 = D0 -> (3 * wvx ws + 4 ^ Z.of_nat (length ws) <> 1 /\ 6 * wvx ws <> 4 ^ Z.of_nat (length ws) + 2)%Z) /\
  (d0 = D3 -> (6 * wvx ws <> 4 ^ Z.of_nat (length ws) - 4)%Z).

Lemma okd_split2 X a b Y: okd (X ++ a :: b :: Y) -> exists s, runq S0 X = Some s /\ runq s (a :: b :: Y) <> None.
Proof. unfold okd; rewrite runq_app. destruct (runq S0 X) as [s|]; [|congruence]. intros H; exists s; auto. Qed.

Lemma borx_exists tp ws d0: topok tp -> ws <> [] -> allstd ws -> InvX ws d0 -> d0 <> Dm -> nondeg ws d0 ->
  exists ws' d0' N, BorX tp ws d0 ws' d0' ([1]^^N) /\ InvX (ws' ++ [Sd d0']) D0 /\ length ws' = length ws /\
    wvx (ws' ++ [Sd d0']) = (wvx (ws ++ [Sd d0]) - 2)%Z /\ N + clsx (ws' ++ [Sd d0']) = clsx (ws ++ [Sd d0]) + 5.
Proof.
  intros Htp Hne Hst HI Hdm Hnd. unfold InvX in HI |- *. cbn [lowc].
  assert (Hws: okd ws) by (apply (okd_prefix _ _ HI)).
  destruct (rpn_exists tp Htp (length ws) (wts ws) (length ws) [] ws) as [tx [rout HR]]; [cbn; lia | lia | lia | exact Hws|].
  destruct (exists_last Hne) as [ws0 [x Ex]].
  destruct (rpn_head _ _ _ _ _ _ HR ws0 x Ex) as [rest Er]. subst rout. set (p := lowout x) in *. assert (Hp3: p <> D3) by apply lowout_n3. clearbody p.

  assert (Hrs: allstd rest) by (assert (A: allstd (Sd p :: rest)) by (apply (rpn_std _ _ _ _ _ _ HR); [constructor | exact Hst]);
                                inversion A; auto).
  assert (Hrs': allstd (rev rest)) by (unfold allstd; apply Forall_rev; exact Hrs).
  destruct (rpn_meas _ _ _ _ _ _ HR) as (_ & L & V & k & K). pose proof (rpn_cls _ _ _ _ _ _ HR) as C.
  rewrite K, lpow1_length in C. cbn [rev app clsx length] in L, V, C.
  pose proof (rpn_mono _ _ _ _ _ _ HR) as M. cbn [rev app] in M.
  assert (Elen: length (rev rest ++ [Sd p]) = length ws) by (rewrite length_app, length_rev; cbn [length] in *; lia).
  destruct d0.
  - congruence.
  - (* D0 *)
    assert (H0: okd ((rev rest ++ [Sd p]) ++ [Sd D0])) by (apply M; exact HI).
    rewrite <- app_assoc in H0. cbn [app] in H0. destruct (okd_split2 _ _ _ _ H0) as [s [Es Hs]].
    assert (Hsq: stdq s = true) by (apply (runq_std _ Hrs' S0 s eq_refl Es)).
    exists (rev rest ++ [bor0 p]), D2, (k + 3). split.
    { replace ([1]^^(k + 3)) with (tx ++ [1;1;1]) by (rewrite K, lpow_add; reflexivity). apply B0; exact HR. }
    split.
    { destruct (fb0 s p Hsq Hp3 Hs) as [Hok | HQ].
      - rewrite <- !app_assoc. cbn [app]. apply (okd_of _ _ s Es Hok).
      - exfalso. assert (EQ: runq S0 (rev rest ++ [Sd p]) = Some Q0) by (rewrite runq_app, Es; exact HQ).
        destruct (runq_val _ _ EQ) as (_ & Hv & _). destruct (Hv eq_refl) as [Ha | Ha];
          rewrite V, Elen in Ha;
          destruct (proj1 Hnd eq_refl); [contradiction | contradiction]. }
    split; [rewrite length_app, length_rev; cbn [length]; lia|].
    split; [rewrite !wvx_snoc, <- V, wvx_snoc; destruct p; cbn [bor0 dvx dv]; lia|].
    rewrite !clsx_app, clsx_rev in *. destruct p; cbn [bor0 clsx clx Rlx Rl length] in *; lia.
  - (* D1 *)
    assert (H2i: okd (rev [] ++ rev (Sd p :: rest))) by (cbn [rev app]; apply (okd_prefix _ [Sd D1]); apply M; exact HI).
    destruct (rpn_exists tp Htp (length (rev (Sd p :: rest))) (wts (rev (Sd p :: rest))) (length (rev (Sd p :: rest))) []
                (rev (Sd p :: rest))) as [tx2 [rout2 HR2]]; [cbn; lia | lia | lia | exact H2i|].
    destruct (rpn_head _ _ _ _ _ _ HR2 (rev rest) (Sd p) eq_refl) as [rest2 Er2]. subst rout2.
    replace (lowout (Sd p)) with p in HR2 by (destruct p; try congruence; reflexivity).
    destruct (rpn_meas _ _ _ _ _ _ HR2) as (_ & L2 & V2 & k2 & K2). pose proof (rpn_cls _ _ _ _ _ _ HR2) as C2.
    rewrite K2, lpow1_length in C2. cbn [rev app clsx length] in L2, V2, C2.
    exists (rev rest2 ++ [Sd p]), Dm, (k2 + 3 + k + 3). split.
    { replace ([1]^^(k2 + 3 + k + 3)) with (tx2 ++ [1;1;1] ++ tx ++ [1;1;1])
        by (rewrite K, K2, !lpow_add, <- !app_assoc; reflexivity).
      exact (B1 tp ws tx p rest tx2 p rest2 HR HR2). }
    split.
    { rewrite <- !app_assoc. cbn [app].
      replace (rev rest2 ++ [Sd p; Sd Dm; Sd D0]) with (rev (Sd p :: rest2) ++ [Sd Dm; Sd D0])
        by (cbn [rev]; rewrite <- app_assoc; reflexivity).
      apply (rpn_mono _ _ _ _ _ _ HR2 [Sd Dm; Sd D0]). cbn [rev app]. rewrite <- app_assoc. cbn [app].
      assert (H1: okd ((rev rest ++ [Sd p]) ++ [Sd D1])) by (apply M; exact HI).
      rewrite <- app_assoc in H1. cbn [app] in H1. destruct (okd_split2 _ _ _ _ H1) as [s [Es Hs]].
      apply (okd_of _ _ s Es). apply fb1; exact Hs. }
    split; [rewrite length_app, length_rev; cbn [length] in *; lia|].
    split; [repeat rewrite wvx_snoc in *; cbn [dvx dv] in *; lia|].
    rewrite !clsx_app, !clsx_rev in *. cbn [clsx clx Rlx Rl length] in *. lia.
  - (* D2 *)
    assert (H2i: okd (rev [] ++ rev (Sd p :: rest))) by (cbn [rev app]; apply (okd_prefix _ [Sd D3]); apply M; exact HI).
    destruct (rpn_exists tp Htp (length (rev (Sd p :: rest))) (wts (rev (Sd p :: rest))) (length (rev (Sd p :: rest))) []
                (rev (Sd p :: rest))) as [tx2 [rout2 HR2]]; [cbn; lia | lia | lia | exact H2i|].
    destruct (rpn_head _ _ _ _ _ _ HR2 (rev rest) (Sd p) eq_refl) as [rest2 Er2]. subst rout2.
    replace (lowout (Sd p)) with p in HR2 by (destruct p; try congruence; reflexivity).
    destruct (rpn_meas _ _ _ _ _ _ HR2) as (_ & L2 & V2 & k2 & K2). pose proof (rpn_cls _ _ _ _ _ _ HR2) as C2.
    rewrite K2, lpow1_length in C2. cbn [rev app clsx length] in L2, V2, C2.
    exists (rev rest2 ++ [Sd p]), D0, (k2 + 3 + k + 3). split.
    { replace ([1]^^(k2 + 3 + k + 3)) with (tx2 ++ [1;1;1] ++ tx ++ [1;1;1])
        by (rewrite K, K2, !lpow_add, <- !app_assoc; reflexivity).
      exact (B2 tp ws tx p rest tx2 p rest2 HR HR2). }
    split.
    { rewrite <- !app_assoc. cbn [app].
      replace (rev rest2 ++ [Sd p; Sd D0; Sd D0]) with (rev (Sd p :: rest2) ++ [Sd D0; Sd D0])
        by (cbn [rev]; rewrite <- app_assoc; reflexivity).
      apply (rpn_mono _ _ _ _ _ _ HR2 [Sd D0; Sd D0]). cbn [rev app]. rewrite <- app_assoc. cbn [app].
      assert (H1: okd ((rev rest ++ [Sd p]) ++ [Sd D3])) by (apply M; exact HI).
      rewrite <- app_assoc in H1. cbn [app] in H1. destruct (okd_split2 _ _ _ _ H1) as [s [Es Hs]].
      apply (okd_of _ _ s Es). apply fb2; exact Hs. }
    split; [rewrite length_app, length_rev; cbn [length] in *; lia|].
    split; [repeat rewrite wvx_snoc in *; cbn [dvx dv] in *; lia|].
    rewrite !clsx_app, !clsx_rev in *. cbn [clsx clx Rlx Rl length] in *. lia.
  - (* D3 *)
    assert (H3: okd ((rev rest ++ [Sd p]) ++ [Sd D3])) by (apply M; exact HI).
    rewrite <- app_assoc in H3. cbn [app] in H3. destruct (okd_split2 _ _ _ _ H3) as [s [Es Hs]].
    assert (Hsq: stdq s = true) by (apply (runq_std _ Hrs' S0 s eq_refl Es)).
    destruct (Sumbool.sumbool_of_bool (match p with D0 | D2 => true | _ => false end)) as [Hpd | Hpd].
    + assert (Hp: p = D0 \/ p = D2) by (destruct p; try discriminate; auto).
      exists (rev rest ++ [pr3 p]), D1, (k + 3). split.
      { replace ([1]^^(k + 3)) with (tx ++ [1;1;1]) by (rewrite K, lpow_add; reflexivity). apply B3d; [exact Hp | exact HR]. }
      split.
      { destruct (fb3d s p Hsq Hp Hs) as [Hok | HZ].
        - rewrite <- !app_assoc. cbn [app]. apply (okd_of _ _ s Es Hok).
        - exfalso. assert (EQ: runq S0 (rev rest ++ [Sd p]) = Some Z0) by (rewrite runq_app, Es; exact HZ).
          destruct (runq_val _ _ EQ) as (_ & _ & Hv & _). specialize (Hv eq_refl).
          rewrite V, Elen in Hv. exact (proj2 Hnd eq_refl Hv). }
      split; [rewrite length_app, length_rev; cbn [length]; lia|].
      split; [rewrite !wvx_snoc, <- V, wvx_snoc; destruct Hp as [-> | ->]; cbn [pr3 dvx dv]; lia|].
      rewrite !clsx_app, clsx_rev in *. destruct Hp as [-> | ->]; cbn [pr3 clsx clx Rlx Rl length] in *; lia.
    + assert (Hx: exists x', up3 p = Some x' /\ (x' = Sd D0 \/ x' = Sd D2)).
      { destruct p; try discriminate; try congruence; eexists; split; try reflexivity; auto. }
      destruct Hx as [x' [Hup Hx']].
      assert (H2i: okd (rev [] ++ rev (x' :: rest))).
      { cbn [rev app]. apply (okd_of _ _ s Es). apply (fb3p_in s p x' Hup Hs). }
      destruct (rpn_exists tp Htp (length (rev (x' :: rest))) (wts (rev (x' :: rest))) (length (rev (x' :: rest))) []
                  (rev (x' :: rest))) as [tx2 [rout2 HR2]]; [cbn; lia | lia | lia | exact H2i|].
      destruct (rpn_head _ _ _ _ _ _ HR2 (rev rest) x' eq_refl) as [rest2 Er2]. subst rout2.
      set (q := lowout x') in *. assert (Hq: q = D0 \/ q = D2) by (destruct Hx' as [-> | ->]; auto).
      assert (Eq: x' = Sd q) by (destruct Hx' as [-> | ->]; reflexivity).
      destruct (rpn_meas _ _ _ _ _ _ HR2) as (_ & L2 & V2 & k2 & K2). pose proof (rpn_cls _ _ _ _ _ _ HR2) as C2.
      rewrite K2, lpow1_length in C2. cbn [rev app clsx length] in L2, V2, C2.
      exists (rev rest2 ++ [bor0 q]), D1, (k2 + 3 + k + 3). split.
      { replace ([1]^^(k2 + 3 + k + 3)) with (tx2 ++ [1;1;1] ++ tx ++ [1;1;1])
          by (rewrite K, K2, !lpow_add, <- !app_assoc; reflexivity).
        eapply B3p; [exact Hup | exact HR | exact HR2]. }
      split.
      { rewrite <- !app_assoc. cbn [app].
        assert (Ho: okd (rev (Sd q :: rest2) ++ [])) by (apply (rpn_mono _ _ _ _ _ _ HR2 []); rewrite !app_nil_r; exact H2i).
        rewrite app_nil_r in Ho. cbn [rev] in Ho. destruct (okd_snoc _ _ Ho) as [s2 [Es2 Hs2]].
        apply (okd_of _ _ s2 Es2). apply fb3p_out; assumption. }
      split; [rewrite ?length_app, ?length_rev in *; cbn [length] in *; lia|].
      clearbody q. subst x'.
      destruct p; try discriminate; try congruence; cbn in Hup; injection Hup as Hq'; subst q.
      all: split; [repeat rewrite wvx_snoc in *; cbn [bor0 dvx dv lowout] in *; lia|].
      all: rewrite !clsx_app, !clsx_rev in *; cbn [bor0 lowout clsx clx Rlx Rl length] in *; lia.
Qed.
End OddX2.
Print Assumptions OddX2.borx_exists.
