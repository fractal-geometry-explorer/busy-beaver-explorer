(** Many visits of a zone at once: a port of lean/Jump.lean, counts in [N]. *)
From Coq Require Import Lists.List NArith Lia Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 H172044Sim H172044Mac H172044Zone.
Set Default Goal Selector "!".

Definition b2n (b : bool) : N := if b then 1%N else 0%N.

(** ** Parity facts *)

Lemma d2 : forall x, x = (2 * N.div2 x + b2n (N.odd x))%N.
Proof. intros x. pose proof (N.div2_odd x). destruct (N.odd x); cbn [N.b2n b2n] in *; lia. Qed.

Lemma par_even : forall x, N.odd x = false -> N.odd (x + 1) = true /\ N.div2 (x + 1) = N.div2 x.
Proof.
  intros x H. pose proof (d2 x) as E1. pose proof (d2 (x + 1)) as E2. rewrite H in E1.
  destruct (N.odd (x + 1)); cbn [N.b2n b2n] in *; [split; [reflexivity|lia]|exfalso; lia].
Qed.

Lemma par_odd : forall x, N.odd x = true -> N.odd (x + 1) = false /\ N.div2 (x + 1) = (N.div2 x + 1)%N.
Proof.
  intros x H. pose proof (d2 x) as E1. pose proof (d2 (x + 1)) as E2. rewrite H in E1.
  destruct (N.odd (x + 1)); cbn [N.b2n b2n] in *; [exfalso; lia|split; [reflexivity|lia]].
Qed.

Lemma div2_plus2 : forall x, N.div2 (x + 2) = (N.div2 x + 1)%N.
Proof.
  intros x. pose proof (d2 x) as E1. pose proof (d2 (x + 2)) as E2.
  destruct (N.odd x), (N.odd (x + 2)); cbn [N.b2n b2n] in *; lia.
Qed.

Lemma div2_le : forall x, (N.div2 x <= x)%N.
Proof. intros x. pose proof (d2 x). destruct (N.odd x); cbn [N.b2n b2n] in *; lia. Qed.

(** ** The increment in N coordinates *)

Fixpoint incN (ps : list (bool * N)) : option (list (bool * N)) :=
  match ps with
  | [] => None
  | (false, M) :: r => Some ((true, (M - 1)%N) :: r)
  | (true, M) :: r =>
    match incN r with
    | Some r' => Some ((false, M) :: r')
    | None => None
    end
  end.

(** [V] increments at once; [c] is the number of times the bit was 1 or became 1. *)
Fixpoint addV (V : N) (ps : list (bool * N)) : list (bool * N) :=
  match ps with
  | [] => []
  | (b, M) :: r =>
    let c := (V + b2n b)%N in
    (N.odd c, (M + b2n b - N.div2 (c + 1))%N) :: addV (N.div2 c) r
  end.

Fixpoint ovf (V : N) (ps : list (bool * N)) : N :=
  match ps with
  | [] => V
  | (b, _) :: r => ovf (N.div2 (V + b2n b)) r
  end.

Definition bump (d : N) (ps : list (bool * N)) : list (bool * N) :=
  match ps with
  | [] => []
  | (b, M) :: r => (b, (M + d)%N) :: r
  end.

Lemma addV_zero : forall ps, addV 0 ps = ps.
Proof.
  induction ps as [|[b M] r IH]; [reflexivity|].
  destruct b; simpl; rewrite IH; f_equal; f_equal; lia.
Qed.

Lemma ovf_succ : forall ps V, ovf (V + 1) ps = 0%N -> ovf V ps = 0%N.
Proof.
  induction ps as [|[b M] r IH]; intros V H; simpl in *; [lia|].
  replace (V + 1 + b2n b)%N with (V + b2n b + 1)%N in H by lia.
  destruct (N.odd (V + b2n b)) eqn:Eo.
  - destruct (par_odd _ Eo) as [_ E]. rewrite E in H. apply IH. exact H.
  - destruct (par_even _ Eo) as [_ E]. rewrite E in H. exact H.
Qed.

Lemma addV_succ : forall ps V, ovf (V + 1) ps = 0%N -> incN (addV V ps) = Some (addV (V + 1) ps).
Proof.
  induction ps as [|[b M] r IH]; intros V H; simpl in *; [lia|].
  replace (V + 1 + b2n b)%N with (V + b2n b + 1)%N in * by lia.
  set (c := (V + b2n b)%N) in *.
  destruct (N.odd c) eqn:Eo.
  - destruct (par_odd _ Eo) as [Eo' E]. rewrite E in *. rewrite Eo'.
    rewrite (IH _ H).
    replace (c + 1 + 1)%N with (c + 2)%N by lia. rewrite div2_plus2. reflexivity.
  - destruct (par_even _ Eo) as [Eo' E]. rewrite E in *. rewrite Eo'.
    replace (c + 1 + 1)%N with (c + 2)%N by lia. rewrite div2_plus2.
    f_equal. f_equal. f_equal. lia.
Qed.

(** ** Back to the tape *)

Fixpoint physP (ps : list (bool * N)) (top : N) : list (bool * N) :=
  match ps with
  | [] => []
  | [(b, _)] => [(b, (top - b2n b)%N)]
  | (b, _) :: ((b', M') :: _) as rest => (b, (M' + b2n b' - b2n b)%N) :: physP rest top
  end.

Definition n0of (ps : list (bool * N)) : N :=
  match ps with [] => 0%N | (b, M) :: _ => (M + b2n b)%N end.

Fixpoint goodAll (ps : list (bool * N)) : bool :=
  match ps with [] => true | (_, M) :: r => N.leb 2 M && goodAll r end.

Definition goodN (ps : list (bool * N)) (top : N) : bool :=
  match ps with [] => false | _ :: r => goodAll r && N.leb 2 top end.

Lemma hd_physP : forall ps top, hdb (physP ps top) = hdb ps.
Proof. intros [|[b M] [|[b' M'] r]] top; reflexivity. Qed.

Lemma physP_bump : forall d ps top, physP (bump d ps) top = physP ps top.
Proof. intros d [|[b M] [|[b' M'] r]] top; reflexivity. Qed.

Lemma hd_incN : forall ps ps', incN ps = Some ps' -> hdb ps' = negb (hdb ps).
Proof.
  intros [|[[] M] r] ps' H; simpl in H; try discriminate.
  - destruct (incN r); inversion H; reflexivity.
  - inversion H; reflexivity.
Qed.

Lemma incN_nil : forall ps, incN ps = Some [] -> False.
Proof.
  intros [|[[] M] r] H; simpl in H; try discriminate.
  revert H. destruct (incN r); intro H; discriminate.
Qed.

Lemma inc_physP : forall top, (2 <= top)%N -> forall ps ps',
  goodAll (List.tl ps) = true -> incN ps = Some ps' -> inc (physP ps top) = Some (physP ps' top).
Proof.
  intros top Htop ps. induction ps as [|[b M] r IH]; intros ps' Hg H; [discriminate|].
  destruct r as [|[b' M'] rest].
  - destruct b; simpl in H; [discriminate|]. inversion H; subst. simpl.
    rewrite N.sub_0_r. destruct (N.eqb_spec top 0); [lia|reflexivity].
  - simpl in Hg. apply andb_true_iff in Hg. destruct Hg as [HM' Hg]. apply N.leb_le in HM'.
    destruct b.
    + change (match incN ((b', M') :: rest) with Some r' => Some ((false, M) :: r') | None => None end
        = Some ps') in H.
      revert H. destruct (incN ((b', M') :: rest)) as [q|] eqn:Eq; intro H; [|discriminate].
      inversion H; subst ps'. clear H.
      assert (IHq : inc (physP ((b', M') :: rest) top) = Some (physP q top)).
      { apply IH; [destruct rest as [|[]]; simpl; auto|reflexivity]. }
      pose proof (hd_incN _ _ Eq) as Hq. simpl in Hq.
      change (inc ((true, (M' + b2n b' - b2n true)%N) :: physP ((b', M') :: rest) top) =
              Some (physP ((false, M) :: q) top)).
      assert (Hh : hdb (physP ((b', M') :: rest) top) = b') by (rewrite hd_physP; reflexivity).
      remember (physP ((b', M') :: rest) top) as P eqn:HP. clear HP.
      cbn [inc]. rewrite Hh.
      destruct (N.eqb (M' + b2n b' - b2n true) 0) eqn:E0.
      { apply N.eqb_eq in E0. destruct b'; simpl in E0; lia. }
      rewrite IHq.
      destruct q as [|[b'' M''] q']; [exfalso; exact (incN_nil _ Eq)|].
      simpl in Hq. subst b''.
      destruct b'; simpl in Eq.
      * revert Eq. destruct (incN rest) as [z|]; intro Eq; inversion Eq; subst. simpl.
        destruct q' as [|[]]; simpl; f_equal; f_equal; f_equal; lia.
      * inversion Eq; subst. simpl.
        destruct q' as [|[]]; simpl; f_equal; f_equal; f_equal; lia.
    + simpl in H. inversion H; subst ps'. clear H.
      simpl. destruct (N.eqb (M' + b2n b' - 0) 0) eqn:E0.
      { apply N.eqb_eq in E0. destruct b'; simpl in E0; lia. }
      destruct rest as [|[]]; simpl; f_equal; f_equal; f_equal; f_equal; lia.
Qed.

Lemma goodAll_incN : forall ps ps', incN ps = Some ps' -> goodAll ps' = true -> goodAll ps = true.
Proof.
  induction ps as [|[[] M] r IH]; intros ps' H Hg; simpl in H; try discriminate.
  - destruct (incN r) as [r'|] eqn:E; inversion H; subst. simpl in *.
    apply andb_true_iff in Hg. destruct Hg as [H1 H2]. rewrite H1. simpl. apply (IH r' eq_refl H2).
  - inversion H; subst. simpl in *.
    apply andb_true_iff in Hg. destruct Hg as [H1 H2]. apply N.leb_le in H1.
    rewrite H2. apply andb_true_iff. split; [apply N.leb_le; lia|reflexivity].
Qed.

Lemma goodN_incN : forall top ps ps', incN ps = Some ps' -> goodN ps' top = true -> goodN ps top = true.
Proof.
  intros top [|[[] M] r] ps' H Hg; simpl in H; try discriminate.
  - destruct (incN r) as [r'|] eqn:E; inversion H; subst. simpl in *.
    apply andb_true_iff in Hg. destruct Hg as [H1 H2]. rewrite (goodAll_incN _ _ E H1). exact H2.
  - inversion H; subst. exact Hg.
Qed.

Definition zoneN (ps : list (bool * N)) (top : N) (t : side) : side := zoneT (n0of ps) (physP ps top) t.

Lemma visitN : forall ps ps' top t, goodN ps top = true -> incN (bump 2 ps) = Some ps' ->
  (zoneN ps top t) {{A}}> 0inf -->* (zoneN ps' top t) {{A}}> 0inf.
Proof.
  intros ps ps' top t Hg H.
  destruct ps as [|[b M] r]; [discriminate|].
  simpl in Hg. apply andb_true_iff in Hg. destruct Hg as [Hg Ht]. apply N.leb_le in Ht.
  pose proof (inc_physP top Ht (bump 2 ((b, M) :: r)) ps' Hg H) as Hi.
  rewrite physP_bump in Hi.
  pose proof (visit (n0of ((b, M) :: r)) _ _ t Hi) as Hv.
  unfold zoneN. rewrite hd_physP in Hv.
  replace (n0of ps') with (n0of ((b, M) :: r) + (if hdb ((b, M) :: r) then 1 else 2))%N; [exact Hv|].
  destruct b; simpl in H.
  - destruct (incN r); inversion H; subst. simpl. lia.
  - inversion H; subst. simpl. lia.
Qed.

Lemma ovf_bump : forall d V ps, ovf V (bump d ps) = ovf V ps.
Proof. intros d V [|[b M] r]; reflexivity. Qed.

Lemma bump_addV : forall V d ps,
  bump 2 (addV V (bump (2 * V + d) ps)) = addV V (bump (2 * V + d + 2) ps).
Proof.
  intros V d [|[b M] r]; [reflexivity|]. cbn [bump addV].
  pose proof (div2_le (V + b2n b + 1)). f_equal. f_equal. lia.
Qed.

Lemma goodN_bump : forall d top ps, goodN (bump d ps) top = goodN ps top.
Proof. intros d top [|[b M] r]; reflexivity. Qed.

Definition after (V : N) (ps : list (bool * N)) : list (bool * N) := addV V (bump (2 * V) ps).

Lemma after_zero : forall ps, after 0 ps = ps.
Proof.
  intros ps. unfold after. rewrite addV_zero. destruct ps as [|[b M] r]; [reflexivity|].
  simpl. f_equal. f_equal. lia.
Qed.

Theorem jump : forall ps top t V, ovf V ps = 0%N -> goodN (after V ps) top = true ->
  (zoneN ps top t) {{A}}> 0inf -->* (zoneN (after V ps) top t) {{A}}> 0inf.
Proof.
  intros ps top t V. induction V as [|V IH] using N.peano_ind; intros Ho Hg.
  - rewrite after_zero. apply evstep_refl.
  - rewrite <- N.add_1_r in *.
    pose proof (ovf_succ _ _ Ho) as Ho'.
    assert (Hs : incN (bump 2 (after V ps)) = Some (after (V + 1) ps)).
    { unfold after. pose proof (bump_addV V 0 ps) as E. rewrite N.add_0_r in E. rewrite E.
      replace (2 * (V + 1))%N with (2 * V + 2)%N by lia.
      apply addV_succ. rewrite ovf_bump. exact Ho. }
    assert (Hg' : goodN (after V ps) top = true).
    { pose proof (goodN_incN _ _ _ Hs Hg) as G. rewrite goodN_bump in G. exact G. }
    eapply evstep_trans; [apply (IH Ho' Hg')|].
    apply (visitN _ _ _ _ Hg' Hs).
Qed.
