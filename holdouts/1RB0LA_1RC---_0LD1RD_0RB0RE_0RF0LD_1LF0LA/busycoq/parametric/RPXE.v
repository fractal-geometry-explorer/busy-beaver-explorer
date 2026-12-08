(* Existence of extended passes: a 6-state automaton invariant (found by brute force, lone-top/parametric/synth.py,
   dfa.py) that every pass step keeps and that never meets a pair without a rule. *)
From BusyCoq Require Import Individual62 ES_v3 TCGenD ExhaustD RPXr RPX.
From Coq Require Import List Lia ZArith.
Import ListNotations.
Open Scope list_scope.
Module RPXE.
Import RPX.
Inductive st := S0 | Q0 | Q1 | Q2 | Q3 | Q4 | Q5 | Z0 | Z3.
Definition del (q : st) (x : dx) : option st :=
  match q, x with
  | S0, Sd Dm => Some Q0
  | S0, Sd D0 => Some Z0
  | S0, Sd D1 => Some Q0
  | Z0, Sd Dm => Some Q2
  | Z0, Sd D0 => Some Q2
  | Z0, Sd D1 => Some Q2
  | Z0, Sd D2 => Some Z0
  | Z0, Sd D3 => Some Z3
  | Z0, P0 => Some Q4
  | Z0, PM => Some Q4
  | Z0, F4 => Some Q5
  | Z3, Sd Dm => Some Q0
  | Z3, Sd D0 => Some Q2
  | Z3, Sd D1 => Some Q2
  | Z3, Sd D2 => Some Q1
  | Z3, P0 => Some Q4
  | Z3, F4 => Some Q5
  | S0, Sd D2 => Some Q1
  | Q0, Sd Dm => Some Q0
  | Q0, Sd D0 => Some Q2
  | Q0, Sd D1 => Some Q2
  | Q0, Sd D2 => Some Q2
  | Q0, Sd D3 => Some Q3
  | Q0, P0 => Some Q4
  | Q0, P2 => Some Q4
  | Q0, F4 => Some Q5
  | Q1, Sd Dm => Some Q2
  | Q1, Sd D0 => Some Q2
  | Q1, Sd D1 => Some Q2
  | Q1, Sd D2 => Some Q1
  | Q1, P0 => Some Q4
  | Q1, PM => Some Q4
  | Q2, Sd Dm => Some Q2
  | Q2, Sd D0 => Some Q2
  | Q2, Sd D1 => Some Q2
  | Q2, Sd D2 => Some Q2
  | Q2, Sd D3 => Some Q3
  | Q2, P0 => Some Q4
  | Q2, P2 => Some Q4
  | Q2, PM => Some Q4
  | Q2, F4 => Some Q5
  | Q3, Sd Dm => Some Q2
  | Q3, Sd D0 => Some Q2
  | Q3, Sd D1 => Some Q2
  | Q3, Sd D2 => Some Q1
  | Q3, P0 => Some Q4
  | Q3, PM => Some Q4
  | Q3, F4 => Some Q5
  | Q4, Sd Dm => Some Q4
  | Q4, Sd D0 => Some Q4
  | Q4, Sd D1 => Some Q4
  | Q4, Sd D2 => Some Q4
  | Q4, Sd D3 => Some Q5
  | Q5, Sd Dm => Some Q4
  | Q5, Sd D0 => Some Q4
  | Q5, Sd D1 => Some Q4
  | Q5, Sd D2 => Some Q5
  | _, _ => None end.
Definition incl (a b : st) : bool :=
  match a, b with
  | Q0, Q0 => true
  | Q0, Q2 => true
  | Q1, Q1 => true
  | Q1, Q2 => true
  | Q1, Q3 => true
  | Q1, Z0 => true
  | Q2, Q2 => true
  | Q3, Q2 => true
  | Q3, Q3 => true
  | Q3, Z0 => true
  | Q4, Q0 => true
  | Q4, Q2 => true
  | Q4, Q4 => true
  | Q4, Z0 => true
  | Q5, Q0 => true
  | Q5, Q1 => true
  | Q5, Q2 => true
  | Q5, Q3 => true
  | Q5, Q4 => true
  | Q5, Q5 => true
  | Q5, S0 => true
  | Q5, Z0 => true
  | Q5, Z3 => true
  | S0, Q0 => true
  | S0, Q1 => true
  | S0, Q2 => true
  | S0, Q3 => true
  | S0, S0 => true
  | S0, Z0 => true
  | S0, Z3 => true
  | Z0, Q2 => true
  | Z0, Z0 => true
  | Z3, Q0 => true
  | Z3, Q2 => true
  | Z3, Q3 => true
  | Z3, Z0 => true
  | Z3, Z3 => true
  | _, _ => false end.
Fixpoint runq (q : st) (w : list dx) : option st :=
  match w with [] => Some q | x :: w => match del q x with Some q' => runq q' w | None => None end end.
Definition okd w := runq S0 w <> None.
Lemma runq_app q X Y: runq q (X ++ Y) = match runq q X with Some q' => runq q' Y | None => None end.
Proof. revert q; induction X as [|x X IH]; intros q; cbn; [reflexivity|]. destruct (del q x); [apply IH | reflexivity]. Qed.
Lemma incl_step a b x a': incl a b = true -> del a x = Some a' -> exists b', del b x = Some b' /\ incl a' b' = true.
Proof.
  intros H1 H2. destruct a, b; try discriminate; destruct x as [[]| | | |]; cbn in H2; try discriminate;
    injection H2 as <-; eexists; split; reflexivity.
Qed.
Lemma incl_run w: forall a b, incl a b = true -> runq a w <> None -> runq b w <> None.
Proof.
  induction w as [|x w IH]; intros a b H; cbn; [discriminate|].
  destruct (del a x) as [a'|] eqn:E; [|intros C; exfalso; apply C; reflexivity].
  destruct (incl_step a b x a' H E) as [b' [-> Hb]]. apply IH. exact Hb.
Qed.
Definition wt (x : dx) : nat := match x with Sd D3 => 1 | Sd _ => 0 | P0 => 1 | P2 => 2 | PM => 1 | F4 => 1 end.
Fixpoint wts (l : list dx) : nat := match l with [] => 0 | x :: l => wt x + wts l end.

Lemma thru_q q p c a b r: thru p c = Some (a, b) -> runq q [p; c] = Some r ->
  exists r2, runq q [a; b] = Some r2 /\ incl r r2 = true.
Proof.
  intros H1 H2. destruct p as [[]| | | |]; destruct c as [[]| | | |]; cbn in H1; try discriminate; injection H1 as <- <-;
    destruct q; cbn in H2; try discriminate; injection H2 as <-; eexists; split; reflexivity.
Qed.
Lemma rst_q q p c a b r: rst p c = Some (a, b) -> runq q [p; c] = Some r ->
  (exists r2, runq q [a; b] = Some r2 /\ incl r r2 = true) /\ runq q [a] <> None.
Proof.
  intros H1 H2. destruct p as [[]| | | |]; destruct c as [[]| | | |]; cbn in H1; try discriminate; injection H1 as <- <-;
    destruct q; cbn in H2; try discriminate; injection H2 as <-; (split; [eexists; split; reflexivity | discriminate]).
Qed.
Lemma pair_rule q p c r: runq q [p; c] = Some r ->
  (exists d, c = Sd d /\ d <> D3) \/ (exists a b, thru p c = Some (a, b)) \/ (exists a b, rst p c = Some (a, b)).
Proof.
  intros H. destruct c as [[]| | | |];
    try (left; eexists; split; [reflexivity | discriminate]);
    destruct q; cbn in H; try discriminate; destruct p as [[]| | | |]; cbn in H; try discriminate;
    right; first [left; do 2 eexists; reflexivity | right; do 2 eexists; reflexivity].
Qed.
Lemma top_std c w: okd (c :: w) -> exists d, c = Sd d /\ d <> D3.
Proof. unfold okd; cbn. destruct c as [[]| | | |]; cbn; intros H; try (exfalso; apply H; reflexivity); eexists; split; try reflexivity; discriminate. Qed.
Lemma thru_wt p c a b: thru p c = Some (a, b) -> wt c >= 1.
Proof. intros H. destruct p as [[]| | | |]; destruct c as [[]| | | |]; cbn in H; try discriminate; cbn; lia. Qed.
Lemma rst_wt p c a b: rst p c = Some (a, b) -> wt b < wt c.
Proof. intros H. destruct p as [[]| | | |]; destruct c as [[]| | | |]; cbn in H; try discriminate; injection H as <- <-; cbn; lia. Qed.

(* steps inside a word keep the invariant *)
Lemma okd_step X p c a b Z: okd (X ++ p :: c :: Z) -> thru p c = Some (a, b) \/ rst p c = Some (a, b) ->
  okd (X ++ a :: b :: Z).
Proof.
  unfold okd. rewrite !runq_app. destruct (runq S0 X) as [q|]; [|auto].
  change (p :: c :: Z) with ([p; c] ++ Z). change (a :: b :: Z) with ([a; b] ++ Z). rewrite !runq_app.
  destruct (runq q [p; c]) as [r|] eqn:E; [|intros C; exfalso; apply C; reflexivity]. intros H [Ht | Hr].
  - destruct (thru_q q p c a b r Ht E) as [r2 [-> Hi]]. exact (incl_run Z r r2 Hi H).
  - destruct (rst_q q p c a b r Hr E) as [[r2 [-> Hi]] _]. exact (incl_run Z r r2 Hi H).
Qed.
Lemma okd_rsprefix X p c a b Z: okd (X ++ p :: c :: Z) -> rst p c = Some (a, b) -> okd (X ++ [a]).
Proof.
  unfold okd. rewrite !runq_app. destruct (runq S0 X) as [q|]; [|auto].
  change (p :: c :: Z) with ([p; c] ++ Z). rewrite runq_app.
  destruct (runq q [p; c]) as [r|] eqn:E; [|intros C; exfalso; apply C; reflexivity]. intros _ Hr.
  exact (proj2 (rst_q q p c a b r Hr E)).
Qed.
Lemma okd_prefix X Y: okd (X ++ Y) -> okd X.
Proof. unfold okd. rewrite runq_app. destruct (runq S0 X); [discriminate | auto]. Qed.

Lemma rpn_mono tp rout ds tx tp' rout': RPN tp rout ds tx tp' rout' ->
  forall Y, okd (rev rout ++ ds ++ Y) -> okd (rev rout' ++ Y).
Proof.
  induction 1 as [tp rout | tp rout d ds tx tp' rout' Hd _ IH | tp rout p c p' c' ds tx tp' rout' Ht _ IH
                 | tp rout p c e n ds tx1 tp1 rout2 tx2 tp' rout' Htp Hr _ IH1 _ IH2]; intros Y H.
  - exact H.
  - apply IH. cbn [rev]. rewrite <- app_assoc. exact H.
  - apply IH. cbn [rev] in H. rewrite <- !app_assoc in H. cbn [app] in H.
    replace (rev (c' :: p' :: rout) ++ ds ++ Y) with (rev rout ++ p' :: c' :: ds ++ Y)
      by (cbn [rev]; rewrite <- !app_assoc; reflexivity).
    apply (okd_step (rev rout) p c); [exact H | left; exact Ht].
  - apply IH2. apply IH1. cbn [rev] in H. rewrite <- !app_assoc in H. cbn [app] in H.
    replace (rev [] ++ rev (e :: rout) ++ (n :: ds) ++ Y) with (rev rout ++ e :: n :: ds ++ Y)
      by (cbn [rev app]; rewrite <- !app_assoc; reflexivity).
    apply (okd_step (rev rout) p c); [exact H | right; exact Hr].
Qed.

Lemma rpn_exists tp: topok tp -> forall T nw d rout ds, length rout + length ds <= T -> wts ds <= nw -> length ds <= d ->
  okd (rev rout ++ ds) -> exists tx rout', RPN tp rout ds tx tp rout'.
Proof.
  intros Htp. induction T as [|T IHT].
  { intros nw d rout ds HT _ _ _. destruct ds as [|x ds]; [exists (@nil Sym), rout; constructor | cbn [length] in HT; lia]. }
  intros nw; induction nw as [nw IHn] using lt_wf_ind.
  intros d; induction d as [|d IHd]; intros rout ds HT Hn Hd H;
    (destruct ds as [|c ds]; [exists (@nil Sym), rout; constructor|]); [cbn [length] in Hd; lia|].
  destruct rout as [|p rout0].
  { destruct (top_std c (ds)) as [d0 [-> Hd0]]; [cbn [rev app] in H; exact H|].
    destruct (IHd [Sd d0] ds) as [tx [rout' Hr]]; [cbn [length] in *; lia | cbn [wts wt] in Hn; destruct d0; try congruence; lia
      | cbn [length] in Hd; lia | cbn [rev app]; exact H |].
    exists tx, rout'. apply N_can; [exact Hd0 | exact Hr]. }
  assert (Hpc: runq S0 (rev rout0 ++ [p; c]) <> None).
  { apply (okd_prefix _ ds). cbn [rev] in H. rewrite <- app_assoc in H. cbn [app] in H. rewrite <- app_assoc. exact H. }
  rewrite runq_app in Hpc. destruct (runq S0 (rev rout0)) as [q|] eqn:Eq; [|exfalso; apply Hpc; reflexivity].
  destruct (runq q [p; c]) as [r|] eqn:Er; [|exfalso; apply Hpc; reflexivity].
  cbn [rev] in H. rewrite <- app_assoc in H. cbn [app] in H.
  destruct (pair_rule q p c r Er) as [[d0 [-> Hd0]] | [[a [b Ht]] | [e [n Hr]]]].
  - destruct (IHd (Sd d0 :: p :: rout0) ds) as [tx [rout' Hr]]; [cbn [length] in *; lia | cbn [wts wt] in Hn; destruct d0; try congruence; lia
      | cbn [length] in Hd; lia | cbn [rev]; rewrite <- !app_assoc; exact H |].
    exists tx, rout'. apply N_can; [exact Hd0 | exact Hr].
  - pose proof (thru_wt _ _ _ _ Ht) as Hw.
    destruct (IHn (wts ds) ltac:(cbn [wts] in Hn; lia) (length ds) (b :: a :: rout0) ds) as [tx [rout' Hr]];
      [cbn [length] in *; lia | lia | lia | cbn [rev]; rewrite <- !app_assoc; cbn [app]; apply (okd_step (rev rout0) p c); auto |].
    exists tx, rout'. eapply N_thru; [exact Ht | exact Hr].
  - assert (H1: okd (rev [] ++ rev (e :: rout0))).
    { cbn [rev app]. exact (okd_rsprefix (rev rout0) p c e n ds H Hr). }
    destruct (IHT (wts (rev (e :: rout0))) (length (rev (e :: rout0))) [] (rev (e :: rout0))) as [tx1 [rout2 Hr1]];
      [rewrite length_rev; cbn [length] in *; lia | lia | lia | exact H1 |].
    destruct (rpn_meas _ _ _ _ _ _ Hr1) as (_ & L1 & _ & _).
    assert (H2: okd (rev rout2 ++ n :: ds)).
    { apply (rpn_mono _ _ _ _ _ _ Hr1 (n :: ds)). cbn [rev app]. rewrite <- app_assoc. cbn [app].
      apply (okd_step (rev rout0) p c); auto. }
    pose proof (rst_wt _ _ _ _ Hr) as Hw.
    destruct (IHn (wts (n :: ds)) ltac:(cbn [wts] in *; lia) (length (n :: ds)) rout2 (n :: ds)) as [tx2 [rout' Hr2]];
      [rewrite L1, length_rev; cbn [length] in *; lia | lia | lia | exact H2 |].
    exists (tx2 ++ tx1 ++ [1;1;1]), rout'. eapply N_rs; [exact Htp | exact Hr | exact Hr1 | exact Hr2].
Qed.
End RPXE.
Print Assumptions RPXE.rpn_exists.
Print Assumptions RPXE.rpn_mono.
