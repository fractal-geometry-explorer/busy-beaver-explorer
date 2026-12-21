From Coq Require Import Lists.List NArith Lia Bool String.
Import ListNotations.
From BusyCoq Require Import Individual62 H172044Sim.
Set Default Goal Selector "!".

Definition tm := Eval compute in (TM_from_str "1RB1RD_1RC1RB_1LD0RA_1RA0LE_1LF0LC_---1LE"%string).
Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).

(** 011 read from its right end, and 100 read from its left end. *)
Definition W : list Sym := [1;1;0].
Definition X : list Sym := [1;0;0].

Lemma shiftD : forall k (Y r : side), (W ^^ k *> Y) <{{D}} r -->* Y <{{D}} X ^^ k *> r.
Proof. unfold W, X. es. Qed.

Lemma shiftC : forall k (L r : side), L {{C}}> X ^^ k *> r -->* (W ^^ k *> L) {{C}}> r.
Proof. unfold W, X. es. Qed.

Lemma macL_tape : forall k (Y r : side),
  D;; (0 >> W ^^ (S k) *> 1 >> Y) {{1}} r -->* D;; Y {{1}} (X ^^ k *> 1 >> 0 >> 1 >> 1 >> 0 >> r).
Proof.
  intros k Y r. simpl lpow. unfold W at 1. simpl Str_app.
  do 5 step.
  apply (shiftD k (1 >> Y)).
Qed.

Lemma macR_tape : forall m (L r : side),
  L {{C}}> X ^^ m *> 1 >> 0 >> 1 >> 1 >> 0 >> r -->* (1 >> 1 >> W ^^ (S m) *> L) {{C}}> r.
Proof.
  intros m L r. eapply evstep_trans; [apply shiftC|].
  do 5 step. apply evstep_refl.
Qed.
