(* A full pass moves the (at most one) non-standard digit at least one slot towards the top, so 2n+1 increments
   turn any counter word back into a standard one. *)
From BusyCoq Require Import Individual62 ES_v3 TCGenD ExhaustD RPXr RPX RPXE IncXr IncX IncX2 OddX OddX2.
From Coq Require Import List Lia ZArith.
Import ListNotations.
Open Scope list_scope.
Module Climb.
Import Ours RPX RPXE IncX IncX2 OddX OddX2.
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).

Definition isstdb (x : dx) : bool := match x with Sd _ => true | _ => false end.
Definition pos (w : list dx) (i : nat) := exists x, nth_error w i = Some x /\ isstdb x = false.

Lemma pos_app_l X Y i: i < length X -> pos (X ++ Y) i <-> pos X i.
Proof. intros H. unfold pos. rewrite nth_error_app1 by exact H. tauto. Qed.
Lemma pos_app_r X Y i: length X <= i -> pos (X ++ Y) i <-> pos Y (i - length X).
Proof. intros H. unfold pos. rewrite nth_error_app2 by exact H. tauto. Qed.
Lemma pos_lt w i: pos w i -> i < length w.
Proof. intros [x [E _]]. apply nth_error_Some. congruence. Qed.

Lemma thru_ns p c p' c': thru p c = Some (p', c') -> isstdb p' = false -> isstdb c = false.
Proof. intros H. destruct p as [[]| | | |]; destruct c as [[]| | | |]; cbn in H; try discriminate; injection H as <- <-; cbn; auto. Qed.
Lemma thru_c' p c p' c': thru p c = Some (p', c') -> isstdb c' = true.
Proof. intros H. destruct p as [[]| | | |]; destruct c as [[]| | | |]; cbn in H; try discriminate; injection H as <- <-; reflexivity. Qed.
Lemma rst_ns p c e n: rst p c = Some (e, n) -> (isstdb e = false \/ isstdb n = false) -> isstdb c = false.
Proof. intros H. destruct p as [[]| | | |]; destruct c as [[]| | | |]; cbn in H; try discriminate; injection H as <- <-; cbn; intuition discriminate. Qed.

Lemma rpn_climb tp rout ds tx tp' rout': RPN tp rout ds tx tp' rout' ->
  forall i, pos (rev rout') i -> exists j, pos (rev rout ++ ds) j /\ i <= j /\ (length rout <= j -> i < j).
Proof.
  induction 1 as [tp rout | tp rout d ds tx tp' rout' Hd HR IH | tp rout p c p' c' ds tx tp' rout' Ht HR IH
                 | tp rout p c e n ds tx1 tp1 rout2 tx2 tp' rout' Htp Hr H1 IH1 H2 IH2]; intros i Hi.
  - exists i. rewrite app_nil_r. split; [exact Hi|]. split; [lia|]. intros Hl. pose proof (pos_lt _ _ Hi). rewrite length_rev in H. lia.
  - destruct (IH i Hi) as [j [Hj [Hij Hs]]]. exists j. cbn [rev] in Hj. rewrite <- app_assoc in Hj. cbn [app] in Hj.
    split; [exact Hj|]. split; [exact Hij|]. intros Hl. cbn [length] in Hs.
    destruct (Nat.eq_dec j (length rout)) as [E|E]; [|apply Hs; lia].
    exfalso. subst j. apply pos_app_r in Hj; [|rewrite length_rev; lia]. rewrite length_rev, Nat.sub_diag in Hj.
    destruct Hj as [x [Ex Hx]]. cbn in Ex. injection Ex as <-. discriminate.
  - destruct (IH i Hi) as [j' [Hj0 [Hij Hs]]].
    assert (Hj: pos (rev rout ++ p' :: c' :: ds) j') by
      (replace (rev rout ++ p' :: c' :: ds) with (rev (c' :: p' :: rout) ++ ds)
         by (cbn [rev]; rewrite <- !app_assoc; reflexivity); exact Hj0). clear Hj0.
    replace (rev (p :: rout) ++ c :: ds) with (rev rout ++ p :: c :: ds) by (cbn [rev]; rewrite <- !app_assoc; reflexivity).
    cbn [length] in Hs |- *.
    set (L := length rout) in *.
    assert (HL: length (rev rout) = L) by (rewrite length_rev; reflexivity).
    destruct (Nat.lt_ge_cases j' L) as [Hlt|Hge].
    + exists j'. split; [apply pos_app_l; [lia|]; apply pos_app_l in Hj; [exact Hj | lia]|]. split; [exact Hij | lia].
    + apply pos_app_r in Hj; [|lia]. rewrite HL in Hj.
      destruct (j' - L) as [|[|k]] eqn:Ek.
      * destruct Hj as [x [Ex Hx]]. cbn in Ex. injection Ex as <-.
        exists (S L). split; [apply pos_app_r; [lia|]; rewrite HL; replace (S L - L) with 1%nat by lia;
          exists c; split; [reflexivity | exact (thru_ns _ _ _ _ Ht Hx)]|]. split; lia.
      * destruct Hj as [x [Ex Hx]]. cbn in Ex. injection Ex as <-. rewrite (thru_c' _ _ _ _ Ht) in Hx. discriminate.
      * exists j'. split; [apply pos_app_r; [lia|]; rewrite HL, Ek; exact Hj|]. split; [exact Hij|]. intros _. apply Hs. lia.
  - destruct (IH2 i Hi) as [j2 [Hj2 [Hij Hs2]]].
    destruct (rpn_meas _ _ _ _ _ _ H1) as (_ & L1 & _ & _). cbn [length] in L1. rewrite length_rev in L1. cbn [length] in L1.
    cbn [length] in Hs2 |- *.
    replace (rev (p :: rout) ++ c :: ds) with (rev rout ++ p :: c :: ds) by (cbn [rev]; rewrite <- !app_assoc; reflexivity).
    set (L := length rout) in *.
    assert (HL: length (rev rout) = L) by (rewrite length_rev; reflexivity).
    assert (HL2: length (rev rout2) = S L) by (rewrite length_rev; lia).
    destruct (Nat.lt_ge_cases j2 (S L)) as [Hlt|Hge].
    + apply pos_app_l in Hj2; [|lia].
      destruct (IH1 j2 Hj2) as [j1 [Hj1 [_ Hs1]]]. specialize (Hs1 (Nat.le_0_l _)). cbn [rev app] in Hj1.
      destruct (Nat.lt_ge_cases j1 L) as [Hlt1|Hge1].
      * exists j1. split; [apply pos_app_l; [lia|]; apply pos_app_l in Hj1; [exact Hj1 | lia]|]. split; lia.
      * pose proof (pos_lt _ _ Hj1) as Hb. rewrite length_app, HL in Hb. cbn [length] in Hb.
        assert (j1 = L) by lia. subst j1. apply pos_app_r in Hj1; [|lia]. rewrite HL, Nat.sub_diag in Hj1.
        destruct Hj1 as [x [Ex Hx]]. cbn in Ex. injection Ex as <-.
        exists (S L). split; [apply pos_app_r; [lia|]; rewrite HL; replace (S L - L) with 1%nat by lia;
          exists c; split; [reflexivity | exact (rst_ns _ _ _ _ Hr (or_introl Hx))]|]. split; lia.
    + apply pos_app_r in Hj2; [|lia]. rewrite HL2 in Hj2.
      destruct (j2 - S L) as [|k] eqn:Ek.
      * destruct Hj2 as [x [Ex Hx]]. cbn in Ex. injection Ex as <-.
        exists (S L). split; [apply pos_app_r; [lia|]; rewrite HL; replace (S L - L) with 1%nat by lia;
          exists c; split; [reflexivity | exact (rst_ns _ _ _ _ Hr (or_intror Hx))]|].
        assert (i < j2) by (apply Hs2; lia). split; lia.
      * exists j2. split; [apply pos_app_r; [lia|]; rewrite HL; replace (j2 - L) with (S (S k)) by lia; exact Hj2|].
        split; [exact Hij|]. intros _. apply Hs2. lia.
Qed.

(* phi w = 1 + index of the last non-standard digit, 0 if none *)
Fixpoint phi (w : list dx) : nat :=
  match w with [] => 0 | x :: w => match phi w with O => if isstdb x then 0 else 1 | S k => S (S k) end end.
Lemma phi_pos w i: pos w i -> i < phi w.
Proof.
  revert i; induction w as [|x w IH]; intros i [y [E Hy]]; [destruct i; discriminate|].
  destruct i as [|i]; cbn in E |- *.
  - injection E as ->. destruct (phi w); [rewrite Hy|]; lia.
  - assert (H: i < phi w) by (apply IH; exists y; auto). destruct (phi w); lia.
Qed.
Lemma phi_spec w: phi w = O \/ pos w (pred (phi w)).
Proof.
  induction w as [|x w IH]; [left; reflexivity|]. cbn [phi].
  destruct (phi w) as [|k] eqn:E.
  - destruct (isstdb x) eqn:Ex; [left; reflexivity|]. right. exists x. split; [reflexivity | exact Ex].
  - right. destruct IH as [H|H]; [discriminate|]. cbn in H |- *. destruct H as [y [Ey Hy]]. exists y. split; [exact Ey | exact Hy].
Qed.
Lemma phi_le w: phi w <= length w.
Proof. induction w as [|x w IH]; cbn [phi length]; [lia|]. destruct (phi w); [destruct (isstdb x)|]; lia. Qed.

Lemma pass_phi tp ws tx tp' rout': RPN tp [] ws tx tp' rout' -> phi (rev rout') = O \/ phi (rev rout') < phi ws.
Proof.
  intros H. destruct (phi_spec (rev rout')) as [E|P]; [left; exact E|right].
  destruct (rpn_climb _ _ _ _ _ _ H _ P) as [j [Hj [_ Hs]]]. cbn [rev app] in Hj.
  specialize (Hs (Nat.le_0_l _)). pose proof (phi_pos _ _ Hj). lia.
Qed.

(* replacing the last digit by a standard one cannot raise phi *)
Lemma phi_snoc_std X a b: isstdb b = true -> phi (X ++ [b]) <= phi (X ++ [a]).
Proof.
  intros Hb. induction X as [|x X IH]; cbn [app phi].
  - rewrite Hb. destruct (isstdb a); lia.
  - destruct (phi (X ++ [b])) eqn:E1; destruct (phi (X ++ [a])) eqn:E2; try lia; destruct (isstdb x); lia.
Qed.

Definition pot (ws : list dx) (d0 : dg) : nat := 2 * phi ws + match d0 with D0 | D2 => 1 | _ => 0 end.

Lemma lowrs_std p e: lowrs p = Some e -> isstdb e = true.
Proof. destruct p as [[]| | | |]; cbn; intros H; try discriminate; injection H as <-; reflexivity. Qed.

Lemma iincx_pot tp ws d0 ws' d0' g: IIncX tp ws d0 ws' d0' g ->
  (phi ws = O -> phi ws' = O) /\ (phi ws' = O \/ pot ws' d0' < pot ws d0).
Proof.
  intros HI. destruct HI as [ws d0 Hd0 | ws tx rout Hr | ws tx p rest Hp Hr | ws tx p e rest tx2 rout2 Hl Hr Hr2].
  - unfold pot. split; [auto|]. destruct (phi ws) eqn:E; [left; reflexivity|right]. destruct Hd0 as [-> | ->]; cbn; lia.
  - destruct (pass_phi _ _ _ _ _ Hr) as [E|E]; unfold pot; split; try lia; auto.
  - destruct (pass_phi _ _ _ _ _ Hr) as [E|E]; cbn [rev] in E;
      pose proof (phi_snoc_std (rev rest) (Sd p) (Sd (sc p)) eq_refl) as Le; unfold pot; split; lia.
  - destruct (pass_phi _ _ _ _ _ Hr) as [E|E]; destruct (pass_phi _ _ _ _ _ Hr2) as [E2|E2]; cbn [rev] in E, E2;
      pose proof (phi_snoc_std (rev rest) p e (lowrs_std _ _ Hl)) as Le; unfold pot; split; lia.
Qed.

Lemma phi0_std w: phi w = O -> allstd w.
Proof.
  induction w as [|x w IH]; intros H; [constructor|]. cbn [phi] in H.
  destruct (phi w) eqn:E; [|discriminate]. destruct x; cbn in H; try discriminate.
  constructor; [eexists; reflexivity | apply IH; reflexivity].
Qed.

Lemma incKX2 tp: topok tp -> forall k ws d0 l0 r, InvX ws d0 -> d0 <> Dm ->
  (wvx (ws ++ [Sd d0]) + Z.of_nat k < capx (S (length ws)))%Z ->
  exists ws' d0' N, RecTX l0 tp ws d0 ([0]^^(2 * k) *> r) -->* RecTX (l0 <* [1]^^N) tp ws' d0' r /\
    InvX ws' d0' /\ d0' <> Dm /\ length ws' = length ws /\ wvx (ws' ++ [Sd d0']) = (wvx (ws ++ [Sd d0]) + Z.of_nat k)%Z /\
    N + clsx (ws' ++ [Sd d0']) = clsx (ws ++ [Sd d0]) + 2 * k /\
    (phi ws = O -> phi ws' = O) /\ (pot ws d0 <= k -> phi ws' = O).
Proof.
  intros Htp. induction k as [|k IH]; intros ws d0 l0 r HI Hd0 Hcap.
  - exists ws, d0, O. split; [cbn [lpow Str_app Nat.mul]; finish|]. repeat split; auto; try lia.
    intros Hp. unfold pot in Hp. destruct d0; lia.
  - destruct (iincx_exists tp ws d0 Htp HI Hd0) as [ws1 [d1 [N1 [HII [HI1 [Hd1 [L1 [V1 C1]]]]]]]]; [lia|].
    destruct (iincx_pot _ _ _ _ _ _ HII) as [P0 P1].
    destruct (IH ws1 d1 (l0 <* [1]^^N1) r HI1 Hd1) as [ws2 [d2 [N2 [Hs [HI2 [Hd2 [L2 [V2 [C2 [Q0' Q1']]]]]]]]]];
      [rewrite V1, L1; lia|].
    exists ws2, d2, (N2 + N1). split.
    + replace (2 * S k) with (2 + 2 * k) by lia. rewrite lpow_add, Str_app_assoc.
      change ([0]^^2) with [0;0]. follow (iincx_sound tp ws d0 ws1 d1 ([1]^^N1) l0 ([0]^^(2 * k) *> r) HII Htp).
      follow Hs. rewrite side_app, <- lpow_add. finish.
    + repeat split; auto; try lia.
      all: try (intros Hp; destruct P1 as [E|E]; [apply Q0'; exact E | apply Q1'; lia]).
Qed.
End Climb.
Print Assumptions Climb.iincx_pot.
Print Assumptions Climb.incKX2.
