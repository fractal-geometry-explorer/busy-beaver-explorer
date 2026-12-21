(** Many visits of a zone at once: a port of lean/Jump.lean, counts in [N]. *)
From Coq Require Import Lists.List NArith ZArith Lia Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 H172044CSim H172044CMac H172044CZone.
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

Lemma incN_bump : forall d ps x, incN (bump d ps) = Some x -> exists y, incN ps = Some y.
Proof.
  intros d [|[[] M] r] x H; simpl in H; try discriminate.
  - destruct (incN r) as [r'|] eqn:E; [|discriminate]. exists ((false, M) :: r'). simpl. rewrite E. reflexivity.
  - eexists. reflexivity.
Qed.

(** The steps of a visit in the coordinates N_j: 6 N_j + 4 for every level the carry reaches, and 11. *)
Fixpoint chain (ps : list (bool * N)) : N :=
  match ps with
  | [] => 0%N
  | (b, M) :: r => (6 * M + 4 + if b then chain r else 0)%N
  end.

Lemma chain_vcnt : forall top ps y, goodAll (List.tl ps) = true -> incN ps = Some y ->
  vcnt (n0of ps) (physP ps top) = (11 + chain ps)%N.
Proof.
  intros top ps. induction ps as [|[b M] r IH]; intros y Hg H; [discriminate|].
  destruct b.
  - destruct r as [|[b' M'] rest]; [discriminate|].
    change (match incN ((b', M') :: rest) with Some r' => Some ((false, M) :: r') | None => None end
      = Some y) in H.
    destruct (incN ((b', M') :: rest)) as [z|] eqn:Ez; [|discriminate].
    cbn [List.tl goodAll] in Hg. apply andb_prop in Hg. destruct Hg as [HM Hg]. apply N.leb_le in HM.
    assert (Hg' : goodAll (List.tl ((b', M') :: rest)) = true) by exact Hg.
    assert (IHr := IH z Hg' eq_refl).
    unfold vcnt in *. cbn [physP n0of ccnt chain b2n] in *.
    destruct rest as [|p rest']; cbn [physP ccnt] in *; destruct b'; cbn [b2n] in *; lia.
  - unfold vcnt. destruct r as [|[b' M'] rest]; cbn [physP n0of ccnt chain b2n]; lia.
Qed.

Lemma visitN : forall ps ps' top t, goodN ps top = true -> incN (bump 2 ps) = Some ps' ->
  (zoneN ps top t) {{A}}> 0inf ->> N.to_nat (11 + chain ps) / (zoneN ps' top t) {{A}}> 0inf.
Proof.
  intros ps ps' top t Hg H.
  destruct ps as [|[b M] r]; [discriminate|].
  destruct (incN_bump _ _ _ H) as [y Hy].
  simpl in Hg. apply andb_true_iff in Hg. destruct Hg as [Hg Ht]. apply N.leb_le in Ht.
  rewrite <- (chain_vcnt top ((b, M) :: r) y Hg Hy).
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


(** ** The number of steps of V visits, in closed form *)

(** [Qz n] is the sum of [div2 x] for [x < n]. *)
Definition Qz (n : N) : Z :=
  let m := Z.of_N (N.div2 n) in if N.odd n then (m * m)%Z else (m * (m - 1))%Z.

Lemma Qz_succ : forall n, Qz (n + 1) = (Qz n + Z.of_N (N.div2 n))%Z.
Proof.
  intros n. unfold Qz. destruct (N.odd n) eqn:E.
  - destruct (par_odd n E) as [E1 E2]. rewrite E1, E2. rewrite N2Z.inj_add. lia.
  - destruct (par_even n E) as [E1 E2]. rewrite E1, E2. lia.
Qed.

Fixpoint Gt (V : N) (ps : list (bool * N)) : Z :=
  match ps with
  | [] => 0%Z
  | (b, M) :: r =>
    (Z.of_N V * (6 * Z.of_N (M + b2n b) + 4) - 6 * Qz (V + b2n b + 1) + Gt (N.div2 (V + b2n b)) r)%Z
  end.

(** No count of a level would go below 0 (checked by the simulator). *)
Fixpoint ntr (V : N) (ps : list (bool * N)) : bool :=
  match ps with
  | [] => true
  | (b, M) :: r => andb (N.leb (N.div2 (V + b2n b + 1)) (M + b2n b)) (ntr (N.div2 (V + b2n b)) r)
  end.

Definition ntrT (V : N) (ps : list (bool * N)) : bool :=
  match ps with [] => true | (b, _) :: r => ntr (N.div2 (V + b2n b)) r end.

Lemma div2_mono : forall x y, (x <= y)%N -> (N.div2 x <= N.div2 y)%N.
Proof. intros x y H. pose proof (d2 x). pose proof (d2 y). destruct (N.odd x), (N.odd y); cbn [b2n] in *; lia. Qed.

Lemma ntr_mono : forall ps V W, ntr V ps = true -> (W <= V)%N -> ntr W ps = true.
Proof.
  induction ps as [|[b M] r IH]; intros V W H Hle; [reflexivity|].
  cbn [ntr] in *. apply andb_prop in H. destruct H as [H1 H2]. apply N.leb_le in H1.
  apply andb_true_intro. split.
  - apply N.leb_le. pose proof (div2_mono (W + b2n b + 1) (V + b2n b + 1) ltac:(lia)). lia.
  - apply (IH _ _ H2). apply div2_mono. lia.
Qed.

Lemma ntrT_mono : forall ps V W, ntrT V ps = true -> (W <= V)%N -> ntrT W ps = true.
Proof.
  intros [|[b M] r] V W H Hle; [reflexivity|]. cbn [ntrT] in *.
  apply (ntr_mono _ _ _ H). apply div2_mono. lia.
Qed.

Lemma chain_addV : forall ps V, ntr V ps = true ->
  Z.of_N (chain (addV V ps)) = (Gt (V + 1) ps - Gt V ps)%Z.
Proof.
  induction ps as [|[b M] r IH]; intros V H; [reflexivity|].
  cbn [ntr] in H. apply andb_prop in H. destruct H as [H1 H2]. apply N.leb_le in H1.
  cbn [addV chain Gt].
  replace (V + 1 + b2n b)%N with (V + b2n b + 1)%N by lia.
  replace (V + b2n b + 1 + 1)%N with ((V + b2n b + 1) + 1)%N by lia.
  rewrite (Qz_succ (V + b2n b + 1)).
  remember (V + b2n b)%N as c eqn:Hc.
  destruct (N.odd c) eqn:Eo.
  - destruct (par_odd c Eo) as [_ E2]. rewrite E2.
    rewrite N2Z.inj_add, N2Z.inj_add, N2Z.inj_mul, N2Z.inj_sub by lia.
    rewrite (IH (N.div2 c) H2). rewrite Hc in *. rewrite !N2Z.inj_add. lia.
  - destruct (par_even c Eo) as [_ E2]. rewrite E2.
    rewrite N2Z.inj_add, N2Z.inj_add, N2Z.inj_mul, N2Z.inj_sub by lia.
    rewrite Hc in *. rewrite !N2Z.inj_add. lia.
Qed.

Lemma Gt_bump : forall W d ps, ps <> [] -> Gt W (bump d ps) = (Gt W ps + 6 * Z.of_N W * Z.of_N d)%Z.
Proof. intros W d [|[b M] r] H; [congruence|]. cbn [bump Gt]. rewrite !N2Z.inj_add. ring. Qed.

Lemma ntr_bump : forall V ps, ntrT V ps = true -> ntr V (bump (2 * V) ps) = true.
Proof.
  intros V [|[b M] r] H; [reflexivity|]. cbn [ntrT] in H. cbn [bump ntr].
  rewrite H. rewrite andb_true_r. apply N.leb_le.
  pose proof (d2 (V + b2n b + 1)). destruct (N.odd (V + b2n b + 1)), b; cbn [b2n] in *; lia.
Qed.

Lemma Gt_zero : forall ps, Gt 0 ps = 0%Z.
Proof.
  induction ps as [|[b M] r IH]; [reflexivity|]. cbn [Gt].
  destruct b; cbn [b2n]; simpl N.add; simpl N.div2; rewrite IH; reflexivity.
Qed.

(** The steps of [V] visits from [ps]. *)
Definition Jz (V : N) (ps : list (bool * N)) : Z :=
  (11 * Z.of_N V + 6 * Z.of_N V * (Z.of_N V - 1) + Gt V ps)%Z.

Lemma Jz_succ : forall V ps, ps <> [] -> ntrT V ps = true ->
  Jz (V + 1) ps = (Jz V ps + Z.of_N (11 + chain (after V ps)))%Z.
Proof.
  intros V ps Hp H. unfold Jz, after.
  rewrite !N2Z.inj_add. rewrite (chain_addV _ _ (ntr_bump V ps H)). rewrite !Gt_bump by exact Hp.
  rewrite !N2Z.inj_add, !N2Z.inj_mul. ring.
Qed.

Lemma Jz_nonneg : forall V ps, ps <> [] -> ntrT V ps = true -> (0 <= Jz V ps)%Z.
Proof.
  intros V ps Hp. induction V as [|V IH] using N.peano_ind; intros H.
  - unfold Jz. rewrite Gt_zero. lia.
  - rewrite <- N.add_1_r in *. rewrite (Jz_succ V ps Hp (ntrT_mono ps (V + 1) V H ltac:(lia))).
    pose proof (IH (ntrT_mono ps (V + 1) V H ltac:(lia))). lia.
Qed.

Theorem jump : forall ps top t V, ovf V ps = 0%N -> goodN (after V ps) top = true -> ntrT V ps = true ->
  (zoneN ps top t) {{A}}> 0inf ->> Z.to_nat (Jz V ps) / (zoneN (after V ps) top t) {{A}}> 0inf.
Proof.
  intros ps top t V. induction V as [|V IH] using N.peano_ind; intros Ho Hg Hn.
  - rewrite after_zero. unfold Jz. rewrite Gt_zero. constructor.
  - rewrite <- N.add_1_r in *.
    pose proof (ovf_succ _ _ Ho) as Ho'.
    assert (Hn' : ntrT V ps = true) by (apply (ntrT_mono _ _ _ Hn); lia).
    assert (Hs : incN (bump 2 (after V ps)) = Some (after (V + 1) ps)).
    { unfold after. pose proof (bump_addV V 0 ps) as E. rewrite N.add_0_r in E. rewrite E.
      replace (2 * (V + 1))%N with (2 * V + 2)%N by lia.
      apply addV_succ. rewrite ovf_bump. exact Ho. }
    assert (Hg' : goodN (after V ps) top = true).
    { pose proof (goodN_incN _ _ _ Hs Hg) as G. rewrite goodN_bump in G. exact G. }
    assert (Hp : ps <> []) by (intro; subst; discriminate).
    rewrite (Jz_succ V ps Hp Hn'). pose proof (Jz_nonneg V ps Hp Hn').
    eapply ms_trans; [apply (IH Ho' Hg' Hn')|apply (visitN _ _ _ _ Hg' Hs)|lia].
Qed.

(** The same sum with one multiplication per level, for the evaluation. *)
Fixpoint Gf (V : N) (ps : list (bool * N)) : Z :=
  match ps with
  | [] => 0%Z
  | (b, M) :: r =>
    let c := (V + b2n b)%N in
    let m := Z.of_N (N.div2 (c + 1)) in
    let e := if N.odd c then 1%Z else 0%Z in
    let a := (6 * Z.of_N (M + b2n b) + 4)%Z in
    (m * (2 * a - 6 * (m - e)) - (e + Z.of_N (b2n b)) * a + Gf (N.div2 c) r)%Z
  end.

Lemma Gf_Gt : forall ps V, Gf V ps = Gt V ps.
Proof.
  induction ps as [|[b M] r IH]; intros V; [reflexivity|]. cbn [Gf Gt]. rewrite IH.
  unfold Qz. replace (V + b2n b + 1 + 1)%N with (V + b2n b + 1 + 1)%N by reflexivity.
  remember (V + b2n b)%N as c eqn:Hc.
  pose proof (d2 c) as Ec. pose proof (d2 (c + 1)) as Ec1.
  destruct (N.odd c) eqn:Eo.
  - destruct (par_odd c Eo) as [E1 E2]. rewrite E1. rewrite E2 in *. cbn [b2n] in *.
    assert (Hv : Z.of_N V = (Z.of_N c - Z.of_N (b2n b))%Z) by (subst c; rewrite N2Z.inj_add; lia).
    rewrite Hv. rewrite N2Z.inj_add. replace (Z.of_N c) with (2 * Z.of_N (N.div2 c) + 1)%Z by lia. ring.
  - destruct (par_even c Eo) as [E1 E2]. rewrite E1. rewrite E2 in *. cbn [b2n] in *.
    assert (Hv : Z.of_N V = (Z.of_N c - Z.of_N (b2n b))%Z) by (subst c; rewrite N2Z.inj_add; lia).
    rewrite Hv. replace (Z.of_N c) with (2 * Z.of_N (N.div2 c))%Z by lia. ring.
Qed.

Definition Jf (V : N) (ps : list (bool * N)) : Z :=
  let v := Z.of_N V in (v * (6 * v + 5) + Gf V ps)%Z.

Lemma Jf_Jz : forall V ps, Jf V ps = Jz V ps.
Proof. intros. unfold Jf, Jz. rewrite Gf_Gt. ring. Qed.
