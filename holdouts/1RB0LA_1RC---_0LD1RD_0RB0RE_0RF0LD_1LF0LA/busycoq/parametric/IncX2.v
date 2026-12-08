(* One increment of a counter whose word may hold extended digits: soundness, existence, measures. *)
From BusyCoq Require Import Individual62 ES_v3 TCGenD ExhaustD RPXr RPX RPXE IncXr IncX.
From Coq Require Import List Lia ZArith.
Import ListNotations.
Open Scope list_scope.
Module IncX2.
Import Ours RPX RPXE IncX.
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).

Definition clx x := length (Rlx x).
Fixpoint clsx l := match l with [] => O | x :: l => clx x + clsx l end.
Lemma clsx_app X Y: clsx (X ++ Y) = clsx X + clsx Y.
Proof. induction X as [|x X IH]; cbn [app clsx]; lia. Qed.
Lemma clsx_rev l: clsx (rev l) = clsx l.
Proof. induction l as [|x l IH]; cbn [rev clsx]; [reflexivity|]. rewrite clsx_app; cbn [clsx]; lia. Qed.
Lemma thru_cl p c p' c': thru p c = Some (p', c') -> clx p + clx c = clx p' + clx c'.
Proof. intros H. destruct p as [[]| | | |]; destruct c as [[]| | | |]; cbn in H; try discriminate; injection H as <- <-; reflexivity. Qed.
Lemma rst_cl p c e n: rst p c = Some (e, n) -> clx p + clx c = clx e + clx n + 3.
Proof. intros H. destruct p as [[]| | | |]; destruct c as [[]| | | |]; cbn in H; try discriminate; injection H as <- <-; reflexivity. Qed.

Lemma rpn_cls tp rout ds tx tp' rout': RPN tp rout ds tx tp' rout' -> clsx rout' + length tx = clsx rout + clsx ds.
Proof.
  induction 1 as [tp rout | tp rout d ds tx tp' rout' Hd _ IH | tp rout p c p' c' ds tx tp' rout' Ht _ IH
                 | tp rout p c e n ds tx1 tp1 rout2 tx2 tp' rout' Htp Hr _ IH1 _ IH2].
  - cbn. lia.
  - cbn [clsx] in *. lia.
  - pose proof (thru_cl _ _ _ _ Ht). cbn [clsx] in *. lia.
  - pose proof (rst_cl _ _ _ _ Hr). rewrite clsx_rev in IH1. rewrite !length_app. cbn [clsx length] in *. lia.
Qed.

Inductive IIncX (tp : top) : list dx -> dg -> list dx -> dg -> list Sym -> Prop :=
  | IX_fast ws d0 : d0 = D0 \/ d0 = D2 -> IIncX tp ws d0 ws (sc d0) []
  | IX_low1 ws tx rout : RPN tp [] ws tx tp rout -> IIncX tp ws D1 (rev rout) D2 (tx ++ [1;1;1])
  | IX_low3 ws tx p rest : p = D0 \/ p = D2 -> RPN tp [] ws tx tp (Sd p :: rest) ->
      IIncX tp ws D3 (rev rest ++ [Sd (sc p)]) D0 (tx ++ [1;1;1])
  | IX_trans ws tx p e rest tx2 rout2 : lowrs p = Some e -> RPN tp [] ws tx tp (p :: rest) ->
      RPN tp [] (rev (e :: rest)) tx2 tp rout2 -> IIncX tp ws D3 (rev rout2) D0 (tx2 ++ [1;1;1] ++ tx ++ [1;1;1]).

Lemma iincx_sound tp ws d0 ws' d0' g l0 r: IIncX tp ws d0 ws' d0' g -> topok tp ->
  RecTX l0 tp ws d0 ([0;0] *> r) -->* RecTX (l0 <* g) tp ws' d0' r.
Proof.
  intros HI Htp. destruct HI as [ws d0 Hd0 | ws tx rout Hr | ws tx p rest Hp Hr | ws tx p e rest tx2 rout2 Hl Hr Hr2].
  - apply recT_fastx; exact Hd0.
  - rewrite <- side_app. apply recT_low1x; assumption.
  - rewrite <- side_app. apply recT_low3x; assumption.
  - rewrite <- !side_app.
    eapply recT_transx; eassumption.
Qed.

(* finite facts about the automaton *)
Lemma dfa_01 q: runq q [Sd D0] <> None -> runq q [Sd D1] <> None.
Proof. destruct q; cbn; intros H; first [discriminate | exfalso; apply H; reflexivity]. Qed.
Lemma dfa_low3 q p: p = D0 \/ p = D2 -> runq q [Sd p; Sd D3] <> None -> runq q [Sd (sc p); Sd D0] <> None.
Proof. intros [-> | ->]; destruct q; cbn; intros H; first [discriminate | exfalso; apply H; reflexivity]. Qed.
Lemma dfa_trans q p e: lowrs p = Some e -> runq q [p; Sd D3] <> None -> runq q [e; Sd D0] <> None.
Proof.
  intros He. destruct p as [[]| | | |]; cbn in He; try discriminate; injection He as <-;
  destruct q; cbn; intros H; first [discriminate | exfalso; apply H; reflexivity].
Qed.
Lemma dfa_class q p: runq q [p; Sd D3] <> None -> (exists d, p = Sd d /\ (d = D0 \/ d = D2)) \/ (exists e, lowrs p = Some e).
Proof.
  destruct p as [[]| | | |]; destruct q; cbn; intros H;
  first [exfalso; apply H; reflexivity | left; eexists; split; [reflexivity | solve [auto]] | right; eexists; reflexivity].
Qed.
Lemma good3 q: goodq q = true -> runq q [Sd D3] <> None.
Proof. destruct q; cbn; discriminate. Qed.

Lemma lowrs_val p e: lowrs p = Some e -> dvx e = (dvx p + 1)%Z.
Proof. destruct p as [[]| | | |]; cbn; intros H; try discriminate; injection H as <-; reflexivity. Qed.
Lemma lowrs_cl p e: lowrs p = Some e -> clx e + 1 = clx p.
Proof. destruct p as [[]| | | |]; cbn; intros H; try discriminate; injection H as <-; reflexivity. Qed.

Lemma wvx_snoc X a: wvx (X ++ [a]) = (4 * wvx X + dvx a)%Z.
Proof. rewrite wvx_app. cbn [wvx length]. rewrite Z.pow_1_r. lia. Qed.
Lemma rep_snoc {A} (x : A) n: repeat x (S n) = repeat x n ++ [x].
Proof. induction n as [|n IH]; [reflexivity|]. change (x :: repeat x (S n) = (x :: repeat x n) ++ [x]). rewrite IH. reflexivity. Qed.
Lemma all2_rep w: all2 w -> w = repeat (Sd D2) (length w).
Proof.
  induction w as [|x w IH]; intros H; [reflexivity|]. cbn [length repeat].
  rewrite (H x (or_introl eq_refl)), <- IH; [reflexivity|]. intros y Hy; apply H; right; exact Hy.
Qed.
Lemma okd_snoc X a: okd (X ++ [a]) -> exists q, runq S0 X = Some q /\ runq q [a] <> None.
Proof. unfold okd; rewrite runq_app. destruct (runq S0 X) as [q|]; [|congruence]. intros H; exists q; auto. Qed.
Lemma okd_snoc2 X a b: okd (X ++ [a; b]) -> exists q, runq S0 X = Some q /\ runq q [a; b] <> None.
Proof. unfold okd; rewrite runq_app. destruct (runq S0 X) as [q|]; [|congruence]. intros H; exists q; auto. Qed.
Lemma okd_of X Y q: runq S0 X = Some q -> runq q Y <> None -> okd (X ++ Y).
Proof. unfold okd; rewrite runq_app. intros -> H; exact H. Qed.

Definition capx n := wvx (repeat (Sd D2) n).

Lemma iincx_exists tp ws d0: topok tp -> InvX ws d0 -> d0 <> Dm ->
  (wvx (ws ++ [Sd d0]) + 1 < capx (S (length ws)))%Z ->
  exists ws' d0' N, IIncX tp ws d0 ws' d0' ([1]^^N) /\ InvX ws' d0' /\ d0' <> Dm /\ length ws' = length ws /\
    wvx (ws' ++ [Sd d0']) = (wvx (ws ++ [Sd d0]) + 1)%Z /\ N + clsx (ws' ++ [Sd d0']) = clsx (ws ++ [Sd d0]) + 2.
Proof.
  intros Htp HI Hd0 Hcap. unfold InvX in HI.
  assert (Hws: okd ws) by (apply (okd_prefix _ _ HI)).
  destruct (rpn_exists tp Htp (length ws) (wts ws) (length ws) [] ws) as [tx [rout HR]]; [cbn; lia | lia | lia | exact Hws|].
  destruct (rpn_meas _ _ _ _ _ _ HR) as (_ & L & V & k & K). pose proof (rpn_cls _ _ _ _ _ _ HR) as C.
  rewrite K, lpow1_length in C. cbn [rev app clsx length] in L, V, C.
  destruct d0; [congruence | | | |].
  - (* D0 *)
    exists ws, D1, O. split; [apply (IX_fast tp ws D0); auto|].
    split; [unfold InvX; cbn [lowc] in *; destruct (okd_snoc _ _ HI) as [q [E H]]; apply (okd_of _ _ q E (dfa_01 q H))|].
    split; [discriminate|]. split; [reflexivity|]. rewrite !wvx_snoc, !clsx_app. cbn. lia.
  - (* D1 *)
    exists (rev rout), D2, (k + 3). split.
    { replace ([1]^^(k + 3)) with (tx ++ [1;1;1]) by (rewrite K, lpow_add; reflexivity). apply IX_low1; exact HR. }
    assert (HG: G (rev rout)) by (apply (rpn_G _ _ _ _ _ _ HR [Sd D1]); [exact HI | left; intros x []]).
    split.
    { unfold InvX; cbn [lowc]. destruct HG as [Ha | [q [Hq Hg]]].
      - exfalso. rewrite (all2_rep _ Ha) in V. rewrite length_rev, L in V. unfold capx in Hcap.
        rewrite rep_snoc, wvx_snoc, wvx_snoc, <- V in Hcap. cbn in Hcap. lia.
      - apply (okd_of _ _ q Hq (good3 q Hg)). }
    split; [discriminate|]. split; [rewrite length_rev; lia|].
    split; [rewrite !wvx_snoc, V; cbn; lia|]. rewrite !clsx_app, clsx_rev. cbn. lia.
  - (* D2 *)
    exists ws, D3, O. split; [apply (IX_fast tp ws D2); auto|].
    split; [exact HI|]. split; [discriminate|]. split; [reflexivity|]. rewrite !wvx_snoc, !clsx_app. cbn. lia.
  - (* D3 *)
    assert (H3: okd (rev rout ++ [Sd D3])) by (apply (rpn_mono _ _ _ _ _ _ HR [Sd D3]); exact HI).
    destruct rout as [|p rest].
    { exfalso. cbn [length] in L. destruct ws; [|cbn in L; lia]. apply HI; reflexivity. }
    cbn [rev] in H3, V, C. rewrite <- app_assoc in H3. cbn [app] in H3.
    destruct (okd_snoc2 _ _ _ H3) as [q [E Hq]]. cbn [length] in L.
    destruct (dfa_class q p Hq) as [[d [-> Hd]] | [e He]].
    + exists (rev rest ++ [Sd (sc d)]), D0, (k + 3). split.
      { replace ([1]^^(k + 3)) with (tx ++ [1;1;1]) by (rewrite K, lpow_add; reflexivity). apply IX_low3; auto. }
      split; [unfold InvX; cbn [lowc]; rewrite <- app_assoc; apply (okd_of _ _ q E); apply dfa_low3; auto|].
      split; [discriminate|]. split; [rewrite length_app, length_rev; cbn; lia|].
      split; [rewrite !wvx_snoc, <- V, wvx_snoc; destruct Hd as [-> | ->]; cbn [dvx dv sc]; lia|].
      rewrite !clsx_app, clsx_rev in *. destruct Hd as [-> | ->]; cbn [clsx clx Rlx Rl length sc] in *; lia.
    + assert (H2: okd (rev [] ++ rev (e :: rest))).
      { cbn [rev app]. apply (okd_prefix _ [Sd D0]). rewrite <- app_assoc. apply (okd_of _ _ q E).
        apply (dfa_trans q p e He Hq). }
      destruct (rpn_exists tp Htp (length (rev (e :: rest))) (wts (rev (e :: rest))) (length (rev (e :: rest))) []
                  (rev (e :: rest))) as [tx2 [rout2 HR2]]; [cbn; lia | lia | lia | exact H2|].
      destruct (rpn_meas _ _ _ _ _ _ HR2) as (_ & L2 & V2 & k2 & K2). pose proof (rpn_cls _ _ _ _ _ _ HR2) as C2.
      rewrite K2, lpow1_length in C2. cbn [rev app clsx length] in L2, V2, C2.
      exists (rev rout2), D0, (k2 + 3 + k + 3). split.
      { replace ([1]^^(k2 + 3 + k + 3)) with (tx2 ++ [1;1;1] ++ tx ++ [1;1;1])
          by (rewrite K, K2, !lpow_add, <- !app_assoc; reflexivity).
        eapply IX_trans; eassumption. }
      split.
      { unfold InvX; cbn [lowc]. apply (rpn_mono _ _ _ _ _ _ HR2 [Sd D0]). cbn [rev app].
        rewrite <- !app_assoc. apply (okd_of _ _ q E). apply (dfa_trans q p e He Hq). }
      split; [discriminate|]. split; [rewrite length_rev, L2, length_app, length_rev; cbn; lia|].
      pose proof (lowrs_val _ _ He) as Ve. pose proof (lowrs_cl _ _ He) as Ce.
      split; [rewrite !wvx_snoc, V2, wvx_snoc, <- V, wvx_snoc; cbn [dvx dv]; lia|].
      rewrite !clsx_app, !clsx_rev in *. cbn [clsx clx Rlx Rl length] in *. lia.
Qed.

Lemma incKX tp: topok tp -> forall k ws d0 l0 r, InvX ws d0 -> d0 <> Dm ->
  (wvx (ws ++ [Sd d0]) + Z.of_nat k < capx (S (length ws)))%Z ->
  exists ws' d0' N, RecTX l0 tp ws d0 ([0]^^(2 * k) *> r) -->* RecTX (l0 <* [1]^^N) tp ws' d0' r /\
    InvX ws' d0' /\ d0' <> Dm /\ length ws' = length ws /\ wvx (ws' ++ [Sd d0']) = (wvx (ws ++ [Sd d0]) + Z.of_nat k)%Z /\
    N + clsx (ws' ++ [Sd d0']) = clsx (ws ++ [Sd d0]) + 2 * k.
Proof.
  intros Htp. induction k as [|k IH]; intros ws d0 l0 r HI Hd0 Hcap.
  - exists ws, d0, O. split; [cbn [lpow Str_app Nat.mul]; finish|]. repeat split; auto; lia.
  - destruct (iincx_exists tp ws d0 Htp HI Hd0) as [ws1 [d1 [N1 [HII [HI1 [Hd1 [L1 [V1 C1]]]]]]]]; [lia|].
    destruct (IH ws1 d1 (l0 <* [1]^^N1) r HI1 Hd1) as [ws2 [d2 [N2 [Hs [HI2 [Hd2 [L2 [V2 C2]]]]]]]]; [rewrite V1, L1; lia|].
    exists ws2, d2, (N2 + N1). split.
    + replace (2 * S k) with (2 + 2 * k) by lia. rewrite lpow_add, Str_app_assoc.
      change ([0]^^2) with [0;0]. follow (iincx_sound tp ws d0 ws1 d1 ([1]^^N1) l0 ([0]^^(2 * k) *> r) HII Htp).
      follow Hs. rewrite side_app, <- lpow_add. finish.
    + repeat split; auto; lia.
Qed.
End IncX2.
Print Assumptions IncX2.iincx_exists.
Print Assumptions IncX2.iincx_sound.
Print Assumptions IncX2.incKX.
