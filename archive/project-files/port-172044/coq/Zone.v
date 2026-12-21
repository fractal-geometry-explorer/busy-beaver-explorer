From Coq Require Import Lists.List NArith Lia Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 H172044Sim H172044Mac.
Set Default Goal Selector "!".

(** 101, the repeat of 011 read one cell later. *)
Definition U : list Sym := [1;0;1].

Lemma rot : forall n (s : side), W ^^ n *> 1 >> s = 1 >> U ^^ n *> s.
Proof.
  induction n as [|n IH]; intros s.
  - reflexivity.
  - simpl lpow. unfold W, U in *. simpl. rewrite IH. reflexivity.
Qed.

Lemma wrep_succ : forall n (t : side), W ^^ N.to_nat (N.succ n) *> t = W *> W ^^ N.to_nat n *> t.
Proof. intros. rewrite N2Nat.inj_succ. change (W ^^ S (N.to_nat n)) with (W ++ W ^^ N.to_nat n). apply Str_app_assoc. Qed.

Lemma wrep_succ' : forall n (t : side), W ^^ N.to_nat (N.succ n) *> t = W ^^ N.to_nat n *> W *> t.
Proof. intros. rewrite wrep_succ. symmetry. apply lpow_shift'. Qed.

Definition nb (b : bool) : Sym := if b then 0 else 1.

(** The levels: (bit, count) pairs, lowest first. *)
Fixpoint lvT (lv : list (bool * N)) (t : side) : side :=
  match lv with
  | [] => t
  | (b, n) :: r => 1 >> nb b >> W ^^ N.to_nat n *> lvT r t
  end.

Definition zoneT (n0 : N) (lv : list (bool * N)) (t : side) : side := 0 >> W ^^ N.to_nat n0 *> lvT lv t.

Definition hdb (lv : list (bool * N)) : bool :=
  match lv with [] => false | (b, _) :: _ => b end.

Fixpoint inc (lv : list (bool * N)) : option (list (bool * N)) :=
  match lv with
  | [] => None
  | (false, n) :: r => if N.eqb n 0%N then None else Some ((true, (n - 1)%N) :: r)
  | (true, n) :: r =>
    if N.eqb n 0%N then None else
    match inc r with
    | Some r' => Some ((false, if hdb r then n else (n + 1)%N) :: r')
    | None => None
    end
  end.

(** ** The pieces *)

Lemma p_start : forall T, (0 >> 1 >> T) {{A}}> 0inf -->* T {{D}}> 1 >> 1 >> 0 >> 0 >> 1 >> 0inf.
Proof. intros. do 6 step. apply evstep_refl. Qed.

Lemma p_left : forall n L R, (U ^^ n *> L) {{D}}> 1 >> R -->* L {{D}}> 1 >> X ^^ n *> R.
Proof.
  intros n L R.
  pose proof (shiftD n (1 >> L) R) as H. rewrite rot in H. exact H.
Qed.

Lemma p_pass : forall T R,
  (0 >> 1 >> 1 >> 0 >> 1 >> T) {{D}}> 1 >> R -->* T {{D}}> 1 >> 1 >> 0 >> 1 >> 1 >> 0 >> R.
Proof. intros. do 5 step. apply evstep_refl. Qed.

Lemma p_turn : forall T R, (1 >> 1 >> T) {{D}}> 1 >> R -->* (W *> T) {{C}}> R.
Proof. intros. do 5 step. apply evstep_refl. Qed.

Lemma p_sep : forall L R, L {{C}}> 1 >> 0 >> 1 >> 1 >> 0 >> R -->* (1 >> 1 >> W *> L) {{C}}> R.
Proof. intros. do 5 step. apply evstep_refl. Qed.

Lemma p_end : forall L, L {{C}}> 1 >> 0 >> 0 >> 1 >> 0inf -->* (0 >> W *> L) {{A}}> 0inf.
Proof. intros. do 4 step. simpl_tape. apply evstep_refl. Qed.

(** ** The carry *)

Definition ext (lv lv' : list (bool * N)) (t : side) : side :=
  if hdb lv then lvT lv' t else W *> lvT lv' t.

Lemma wN_add : forall a b (t : side), W ^^ N.to_nat (a + b) *> t = W ^^ N.to_nat a *> W ^^ N.to_nat b *> t.
Proof. intros. rewrite N2Nat.inj_add, lpow_add, Str_app_assoc. reflexivity. Qed.

Lemma wN_succ_l : forall n (t : side), W ^^ N.to_nat (n + 1) *> t = W *> W ^^ N.to_nat n *> t.
Proof.
  intros. replace (n + 1)%N with (N.succ n) by lia. rewrite N2Nat.inj_succ.
  change (W ^^ S (N.to_nat n)) with (W ++ W ^^ N.to_nat n). apply Str_app_assoc.
Qed.

Lemma wN_succ_r : forall n (t : side), W ^^ N.to_nat (n + 1) *> t = W ^^ N.to_nat n *> W *> t.
Proof. intros. rewrite wN_succ_l. symmetry. apply lpow_shift'. Qed.

Lemma wN_1 : forall (t : side), W ^^ N.to_nat 1 *> t = W *> t.
Proof. intros. reflexivity. Qed.

Lemma N_succ_pred : forall n, N.eqb n 0 = false -> n = N.succ (n - 1).
Proof. intros n H. apply N.eqb_neq in H. lia. Qed.

Lemma carry : forall (t : side) lv b n r lv' R (Fn : side -> side), lv = (b, n) :: r -> inc lv = Some lv' ->
  (forall L, L {{C}}> R -->* (Fn L) {{A}}> 0inf) ->
  (nb b >> W ^^ N.to_nat n *> lvT r t) {{D}}> 1 >> R -->* (Fn (ext lv lv' t)) {{A}}> 0inf.
Proof.
  intros t lv. induction lv as [|p lv0 IH]; intros b n r lv' R Fn Heq Hinc HF; [discriminate|].
  inversion Heq; subst p lv0. clear Heq.
  destruct b.
  - (* bit 1: pass and carry on *)
    simpl in Hinc. destruct (N.eqb n 0) eqn:En; [discriminate|].
    destruct r as [|[b2 n2] r2]; [discriminate|].
    destruct (inc ((b2, n2) :: r2)) as [r'|] eqn:Ei; [|discriminate].
    inversion Hinc; subst lv'. clear Hinc.
    rewrite (N_succ_pred n En). set (m := (n - 1)%N).
    rewrite wrep_succ. simpl lvT. unfold W at 1. simpl Str_app. rewrite rot.
    eapply evstep_trans; [apply p_pass|].
    eapply evstep_trans; [apply p_left|].
    eapply evstep_trans.
    + apply (IH b2 n2 r2 r' (X ^^ N.to_nat m *> 1 >> 0 >> 1 >> 1 >> 0 >> R)
        (fun L => Fn (1 >> 1 >> W ^^ S (N.to_nat m) *> L)) eq_refl eq_refl).
      intros L. eapply evstep_trans; [apply macR_tape|]. apply HF.
    + unfold ext. simpl hdb. simpl lvT. simpl nb.
      destruct b2; simpl hdb.
      * rewrite N2Nat.inj_succ. apply evstep_refl.
      * replace (N.succ m + 1)%N with (N.succ (N.succ m)) by lia. rewrite !N2Nat.inj_succ.
        rewrite lpow_shift'. change (W ^^ S (S (N.to_nat m))) with (W ++ W ^^ S (N.to_nat m)).
        rewrite Str_app_assoc. apply evstep_refl.
  - (* bit 0: turn *)
    simpl in Hinc. destruct (N.eqb n 0) eqn:En; [discriminate|].
    inversion Hinc; subst lv'. clear Hinc.
    rewrite (N_succ_pred n En) at 1. rewrite wrep_succ. simpl nb. unfold W at 1. simpl Str_app.
    eapply evstep_trans; [apply p_turn|].
    eapply evstep_trans; [apply HF|].
    unfold ext. simpl. apply evstep_refl.
Qed.

Theorem visit : forall n0 lv lv' t, inc lv = Some lv' ->
  (zoneT n0 lv t) {{A}}> 0inf -->* (zoneT (n0 + if hdb lv then 1 else 2)%N lv' t) {{A}}> 0inf.
Proof.
  intros n0 lv lv' t H.
  destruct lv as [|[b n] r]; [discriminate|].
  unfold zoneT at 1. simpl lvT. rewrite rot.
  eapply evstep_trans; [apply p_start|].
  eapply evstep_trans; [apply p_left|].
  eapply evstep_trans.
  - apply (carry t ((b, n) :: r) b n r lv' (X ^^ N.to_nat n0 *> 1 >> 0 >> 0 >> 1 >> 0inf)
      (fun L => 0 >> W ^^ N.to_nat (n0 + 1) *> L) eq_refl H).
    intros L. eapply evstep_trans; [apply shiftC|].
    eapply evstep_trans; [apply p_end|].
    rewrite wN_succ_l. apply evstep_refl.
  - unfold ext, zoneT. simpl hdb. destruct b.
    + apply evstep_refl.
    + replace (n0 + 2)%N with (n0 + 1 + 1)%N by lia.
      rewrite (wN_succ_r (n0 + 1)). apply evstep_refl.
Qed.
