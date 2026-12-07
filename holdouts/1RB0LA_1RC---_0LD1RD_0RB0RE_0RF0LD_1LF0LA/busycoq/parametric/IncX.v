(* Increments of a lone/digit-top counter whose word may hold the extended digits (RPX.v). *)
From BusyCoq Require Import Individual62 ES_v3 TCGenD ExhaustD RPXr RPX RPXE IncXr.
From Coq Require Import List Lia ZArith.
Import ListNotations.
Open Scope list_scope.
Module IncX.
Import Ours RPX RPXE.
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).

Definition RecTX (l0 : side) tp (ws : list dx) (d0 : dg) (r : side) := lstackx (Sd d0 :: rev ws) (base tp l0) <* [1;0] {{C}}> r.

Lemma pass1x l0 tp ws d tx tp' rout r: topok tp -> d = D1 \/ d = D3 -> RPN tp [] ws tx tp' rout ->
  RecTX l0 tp ws d ([0;0] *> r) -->* decstackx (rev rout) (l0 <* [1;1;1] <* tx <* TB tp') {{C}}> [1;1] *> Zl d *> r.
Proof.
  intros Htp Hd HRP. unfold RecTX.
  assert (E: lstackx (Sd d :: rev ws) (base tp l0) <* [1;0] {{C}}> [0;0] *> r -->*
    lstackx (rev ws) (base tp l0) {{SA}}> [0;0;0;0] *> Zl d *> r) by (destruct Hd as [-> | ->];
    [change (lstackx (Sd D1 :: rev ws) (base tp l0) <* [1;0]) with (lstackx (rev ws) (base tp l0) <* [1;0;1;1;1;0;1;1;1;0]);
       apply low1
    |change (lstackx (Sd D3 :: rev ws) (base tp l0) <* [1;0]) with (lstackx (rev ws) (base tp l0) <* [1;0;1;1;1;0;1;1;1;1;0]);
       apply low3]).
  follow E. follow erasesx.
  follow (turnB tm A erase1 turn1 turn2 turnL tp l0 (Ercatx (rev ws) *> Zl d *> r) Htp). rewrite dec_inputx.
  follow (rpassx tp [] ws tx tp' rout (l0 <* [1;1;1]) ([1;1] *> Zl d *> r) (rpn_rpx _ _ _ _ _ _ HRP)). finish.
Qed.

Lemma close_rec W tp rout (x : list Sym): tbok tp ->
  decstackx rout (W <* TB tp) <* [1] <* x = lstackx (rev rout) (base tp W) <* x.
Proof. intros H. rewrite dec_lx, (TB_base tp W H). reflexivity. Qed.

Lemma recT_low1x l0 tp ws tx rout r: topok tp -> RPN tp [] ws tx tp rout ->
  RecTX l0 tp ws D1 ([0;0] *> r) -->* RecTX (l0 <* [1;1;1] <* tx) tp (rev rout) D2 r.
Proof.
  intros Htp HRP. follow (pass1x l0 tp ws D1 tx tp rout r Htp (or_introl eq_refl) HRP).
  change ([1;1] *> Zl D1 *> r) with ([1;1;0;1;1;1;1;1;1;1] *> r). follow lowexit1.
  change (decstackx (rev rout) (l0 <* [1;1;1] <* tx <* TB tp) <* [1;0;1;1;0;1;1;1;0;1])
    with (decstackx (rev rout) (l0 <* [1;1;1] <* tx <* TB tp) <* [1] <* ([1;0] ++ Rl D2)).
  rewrite (close_rec _ tp _ _ (topok_tb tp Htp)). unfold RecTX. cbn [lstackx Rlx]. rewrite rev_involutive. finish.
Qed.

Lemma recT_low3x l0 tp ws tx p rest r: topok tp -> p = D0 \/ p = D2 -> RPN tp [] ws tx tp (Sd p :: rest) ->
  RecTX l0 tp ws D3 ([0;0] *> r) -->* RecTX (l0 <* [1;1;1] <* tx) tp (rev rest ++ [Sd (sc p)]) D0 r.
Proof.
  intros Htp Hp HRP. follow (pass1x l0 tp ws D3 tx tp (Sd p :: rest) r Htp (or_intror eq_refl) HRP).
  cbn [rev]. rewrite decstackx_app. change ([1;1] *> Zl D3 *> r) with ([1;1;0;0;1;1;1;1;1;1;1] *> r).
  cbn [decx]. follow (exit3 tm exit3_0 exit3_2 p (decstackx (rev rest) (l0 <* [1;1;1] <* tx <* TB tp)) r Hp).
  unfold RecTX. rewrite rev_app_distr. cbn [rev app lstackx].
  destruct Hp as [-> | ->]; cbn [sc].
  - change (decstackx (rev rest) (l0 <* [1;1;1] <* tx <* TB tp) <* EX3 D0)
      with (decstackx (rev rest) (l0 <* [1;1;1] <* tx <* TB tp) <* [1] <* ([1;0] ++ Rl D0 ++ Rl D1)).
    rewrite (close_rec _ tp _ _ (topok_tb tp Htp)). cbn [Rlx]. finish.
  - change (decstackx (rev rest) (l0 <* [1;1;1] <* tx <* TB tp) <* EX3 D2)
      with (decstackx (rev rest) (l0 <* [1;1;1] <* tx <* TB tp) <* [1] <* ([1;0] ++ Rl D0 ++ Rl D3)).
    rewrite (close_rec _ tp _ _ (topok_tb tp Htp)). cbn [Rlx]. finish.
Qed.

Definition lowrs (p : dx) : option dx :=
  match p with Sd Dm => Some (Sd D0) | Sd D1 => Some (Sd D2) | P0 => Some (Sd D1) | P2 => Some (Sd D3) | PM => Some (Sd Dm)
  | _ => None end.
Lemma lowrs_ok p e l r: lowrs p = Some e ->
  l <* decx p {{C}}> [1;1;0;0;1;1;1;1;1;1;1] *> r -->* l <* [1] {{SA}}> [0] *> Erx e *> [1;1;1;1;1;1;1] *> r.
Proof.
  intros H. destruct p as [[]| | | |]; cbn in H; try discriminate; injection H as <-;
  first [apply trig_m | apply trig_1 | apply IncXr.trig_P0 | apply IncXr.trig_P2 | apply IncXr.trig_PM].
Qed.

Lemma recT_transx l0 tp ws tx p e rest tx2 rout2 r: topok tp -> lowrs p = Some e ->
  RPN tp [] ws tx tp (p :: rest) -> RPN tp [] (rev (e :: rest)) tx2 tp rout2 ->
  RecTX l0 tp ws D3 ([0;0] *> r) -->* RecTX (l0 <* [1;1;1] <* tx <* [1;1;1] <* tx2) tp (rev rout2) D0 r.
Proof.
  intros Htp Hl HRP HRP2. follow (pass1x l0 tp ws D3 tx tp (p :: rest) r Htp (or_intror eq_refl) HRP).
  cbn [rev]. rewrite decstackx_app. change ([1;1] *> Zl D3 *> r) with ([1;1;0;0;1;1;1;1;1;1;1] *> r).
  follow (lowrs_ok p e (decstackx (rev rest) (l0 <* [1;1;1] <* tx <* TB tp)) r Hl).
  follow (backx tp (rev rest) (l0 <* [1;1;1] <* tx) e ([1;1;1;1;1;1;1] *> r) Htp).
  rewrite rev_involutive.
  replace (Ercatx rest *> Er'x e *> [1;1;1;1;1;1;1] *> r)
    with (Ercatx (rev (rev (e :: rest))) *> [1;1;1;1;1;1;1] *> r)
    by (rewrite rev_involutive; cbn [Ercatx]; rewrite Str_app_assoc; reflexivity).
  rewrite dec_inputx.
  follow (rpassx tp [] (rev (e :: rest)) tx2 tp rout2 (l0 <* [1;1;1] <* tx <* [1;1;1])
            ([1;1] *> [1;1;1;1;1;1;1] *> r) (rpn_rpx _ _ _ _ _ _ HRP2)).
  replace ([1;1] *> [1;1;1;1;1;1;1] *> r) with ([1;1;1;1;1;1;1;1;1] *> r) by reflexivity.
  follow exitT.
  change (decstackx (rev rout2) (l0 <* [1;1;1] <* tx <* [1;1;1] <* tx2 <* TB tp) <* [1;0;1;1;0;1;1;0;1])
    with (decstackx (rev rout2) (l0 <* [1;1;1] <* tx <* [1;1;1] <* tx2 <* TB tp) <* [1] <* ([1;0] ++ Rl D0)).
  rewrite (close_rec _ tp _ _ (topok_tb tp Htp)). unfold RecTX. cbn [lstackx Rlx]. rewrite rev_involutive. finish.
Qed.

Lemma recT_fastx l0 tp ws d0 r: d0 = D0 \/ d0 = D2 -> RecTX l0 tp ws d0 ([0;0] *> r) -->* RecTX l0 tp ws (sc d0) r.
Proof.
  unfold RecTX; intros [-> | ->]; cbn [lstackx sc Rlx].
  - change (lstackx (rev ws) (base tp l0) <* Rl D0 <* [1;0])
      with (lstackx (rev ws) (base tp l0) <* [1;1;0] <* [1;0;1;1;0]).
    follow fast. finish.
  - change (lstackx (rev ws) (base tp l0) <* Rl D2 <* [1;0])
      with (lstackx (rev ws) (base tp l0) <* [1;1;1;0] <* [1;0;1;1;0]).
    follow fast. finish.
Qed.

(* ---------- invariant along a pass ---------- *)
Definition InvX (ws : list dx) d0 := okd (ws ++ [Sd (lowc d0)]).
Definition goodq (q : st) : bool := match q with Q0 | Q2 | Q4 | Z0 => true | _ => false end.
Definition all2 (w : list dx) := forall x, In x w -> x = Sd D2.
Definition G (w : list dx) := all2 w \/ exists q, runq S0 w = Some q /\ goodq q = true.

Lemma all2_q1 w: all2 w -> runq Q1 w = Some Q1.
Proof.
  induction w as [|x w IH]; intros Ha; [reflexivity|].
  rewrite (Ha x (or_introl eq_refl)). cbn. apply IH. intros y Hy; apply Ha; right; exact Hy.
Qed.
Lemma all2_run w: all2 w -> runq S0 w = Some S0 \/ runq S0 w = Some Q1.
Proof.
  intros Ha. destruct w as [|x w']; [left; reflexivity|right].
  rewrite (Ha x (or_introl eq_refl)). cbn. apply all2_q1. intros y Hy; apply Ha; right; exact Hy.
Qed.
Lemma all2_app X Y: all2 (X ++ Y) -> all2 X /\ all2 Y.
Proof. intros H; split; intros x Hx; apply H; apply in_or_app; auto. Qed.
Lemma all2_app2 X Y: all2 X -> all2 Y -> all2 (X ++ Y).
Proof. intros H1 H2 x Hx. apply in_app_or in Hx. destruct Hx; auto. Qed.

(* the state before the last symbol *)
Lemma G_last X p: G (X ++ [p]) -> okd (X ++ [p]) -> exists q, runq S0 X = Some q /\
  (((q = S0 \/ q = Q1) /\ all2 X /\ p = Sd D2) \/ exists q', del q p = Some q' /\ goodq q' = true).
Proof.
  intros HG Hok. unfold okd in Hok. rewrite runq_app in Hok. destruct (runq S0 X) as [q|] eqn:E; [|congruence].
  exists q. split; [reflexivity|]. destruct HG as [Ha | [q' [Hq Hg]]].
  - left. destruct (all2_app _ _ Ha) as [H1 H2]. destruct (all2_run X H1) as [E1 | E1]; rewrite E in E1; injection E1 as ->;
      (split; [auto | split; [exact H1 | apply H2; left; reflexivity]]).
  - right. rewrite runq_app, E in Hq. cbn in Hq. destruct (del q p) as [q2|]; [|discriminate]. exists q2.
    split; [reflexivity|]. injection Hq as ->. exact Hg.
Qed.

Lemma can_good q d: d <> D3 -> ((q = S0 \/ q = Q1) \/ goodq q = true) -> runq q [Sd d] <> None ->
  (exists q', runq q [Sd d] = Some q' /\ goodq q' = true) \/ ((q = S0 \/ q = Q1) /\ d = D2).
Proof.
  intros Hd Hq Hr. destruct Hq as [[-> | ->] | Hq]; [| | destruct q; try discriminate];
  destruct d; try congruence; cbn in Hr |- *;
  first [exfalso; apply Hr; reflexivity | left; eexists; split; reflexivity | right; auto].
Qed.
Lemma thru_good q p c p' c': thru p c = Some (p', c') -> runq q [p; c] <> None ->
  ((q = S0 \/ q = Q1) /\ p = Sd D2 \/ exists q2, del q p = Some q2 /\ goodq q2 = true) ->
  exists q', runq q [p'; c'] = Some q' /\ goodq q' = true.
Proof.
  intros Ht Hr Hc.
  destruct p as [[]| | | |]; destruct c as [[]| | | |]; cbn in Ht; try discriminate; injection Ht as <- <-;
    destruct q; cbn in Hr |- *; try (exfalso; apply Hr; reflexivity); try (eexists; split; reflexivity);
    exfalso; destruct Hc as [[[H|H] H'] | [q2 [H H']]]; try discriminate; cbn in H; try discriminate;
    injection H as <-; discriminate.
Qed.

Lemma rpn_G tp rout ds tx tp' rout': RPN tp rout ds tx tp' rout' ->
  forall Y, okd (rev rout ++ ds ++ Y) -> G (rev rout) -> G (rev rout').
Proof.
  induction 1 as [tp rout | tp rout d ds tx tp' rout' Hd _ IH | tp rout p c p' c' ds tx tp' rout' Ht _ IH
                 | tp rout p c e n ds tx1 tp1 rout2 tx2 tp' rout' Htp Hr H1 IH1 _ IH2]; intros Y Hok HG.
  - exact HG.
  - apply (IH Y); [cbn [rev]; rewrite <- app_assoc; exact Hok|]. cbn [rev].
    assert (Hp: okd (rev rout ++ [Sd d])) by (apply (okd_prefix _ (ds ++ Y)); rewrite <- app_assoc; exact Hok).
    unfold okd in Hp. rewrite runq_app in Hp. destruct (runq S0 (rev rout)) as [q|] eqn:E; [|congruence].
    assert (Hq: (q = S0 \/ q = Q1) \/ goodq q = true).
    { destruct HG as [Ha | [q' [Hq Hg]]]; [left; destruct (all2_run _ Ha) as [E1|E1]; rewrite E in E1; injection E1 as ->; auto
        | right; rewrite E in Hq; injection Hq as ->; exact Hg]. }
    destruct (can_good q d Hd Hq Hp) as [[q' [Hq' Hg]] | [Hs ->]].
    + right. exists q'. rewrite runq_app, E. split; [exact Hq' | exact Hg].
    + left. apply all2_app2; [|intros x [<- | []]; reflexivity].
      destruct HG as [Ha | [q' [Hq2 Hg]]]; [exact Ha|]. rewrite E in Hq2. injection Hq2 as <-. destruct Hs as [-> | ->]; discriminate.
  - cbn [rev] in Hok, HG. rewrite <- app_assoc in Hok. cbn [app] in Hok.
    assert (Hok2: okd (rev rout ++ p' :: c' :: ds ++ Y)) by (apply (okd_step (rev rout) p c); auto).
    apply (IH Y); [replace (rev (c' :: p' :: rout) ++ ds ++ Y) with (rev rout ++ p' :: c' :: ds ++ Y)
        by (cbn [rev]; rewrite <- !app_assoc; reflexivity); exact Hok2|].
    replace (rev (c' :: p' :: rout)) with (rev rout ++ [p'; c']) by (cbn [rev]; rewrite <- app_assoc; reflexivity).
    destruct (G_last (rev rout) p HG) as [q [E Hc]]; [apply (okd_prefix _ (c :: ds ++ Y)); rewrite <- app_assoc; exact Hok|].
    assert (Hr: runq q [p; c] <> None).
    { unfold okd in Hok. rewrite runq_app, E in Hok. change (p :: c :: ds ++ Y) with ([p; c] ++ ds ++ Y) in Hok.
      rewrite runq_app in Hok. destruct (runq q [p; c]); [discriminate | exact Hok]. }
    destruct (thru_good q p c p' c' Ht Hr) as [q' [Hq' Hg]];
      [destruct Hc as [[Hs [_ Hp]] | Hx]; [left; auto | right; exact Hx]|].
    right. exists q'. rewrite runq_app, E. split; [exact Hq' | exact Hg].
  - apply (IH2 Y).
    + apply (rpn_mono _ _ _ _ _ _ H1 ((n :: ds) ++ Y)). cbn [rev app] in Hok |- *. rewrite <- !app_assoc in Hok |- *.
      cbn [app] in Hok |- *. apply (okd_step (rev rout) p c); auto.
    + apply (IH1 ((n :: ds) ++ Y)); [|left; intros x []].
      cbn [rev app] in Hok |- *. rewrite <- !app_assoc in Hok |- *. cbn [app] in Hok |- *. apply (okd_step (rev rout) p c); auto.
Qed.
End IncX.
