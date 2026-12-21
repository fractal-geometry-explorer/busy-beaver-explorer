From Coq Require Import Lists.List NArith Lia Bool String.
Import ListNotations.
From BusyCoq Require Import Individual62 H172044CSim.
Set Default Goal Selector "!".

Definition tm := Eval compute in (TM_from_str "1RB1RD_1RC1RB_1LD0RA_1RA0LE_1LF0LC_---1LE"%string).
Notation "c ->> n / c'" := (c -[ tm ]->> n / c') (at level 40, n at next level).

(** One counted step. *)
Ltac cstep := eapply multistep_S; [prove_step | simpl_tape].
Ltac csteps n := replace n with (S (pred n)) by lia; cstep.

(** 011 read from its right end, and 100 read from its left end. *)
Definition W : list Sym := [1;1;0].
Definition X : list Sym := [1;0;0].

Lemma shiftD : forall k (Y r : side), (W ^^ k *> Y) <{{D}} r ->> (3 * k) / Y <{{D}} X ^^ k *> r.
Proof.
  induction k as [|k IH]; intros Y r.
  - constructor.
  - replace (3 * S k)%nat with (S (S (S (3 * k)))) by lia.
    cbn [lpow]. rewrite !Str_app_assoc. rewrite <- (lpow_shift' _ _ X).
    unfold W at 1. cbn [Str_app].
    do 3 cstep.
    apply (IH Y (X *> r)).
Qed.

Lemma shiftC : forall k (L r : side), L {{C}}> X ^^ k *> r ->> (3 * k) / (W ^^ k *> L) {{C}}> r.
Proof.
  induction k as [|k IH]; intros L r.
  - constructor.
  - replace (3 * S k)%nat with (S (S (S (3 * k)))) by lia.
    cbn [lpow]. rewrite !Str_app_assoc. rewrite <- (lpow_shift' _ _ W).
    unfold X at 1. cbn [Str_app].
    do 3 cstep.
    apply (IH (W *> L) r).
Qed.

Lemma macL_tape : forall k (Y r : side),
  D;; (0 >> W ^^ (S k) *> 1 >> Y) {{1}} r ->> (5 + 3 * k) / D;; Y {{1}} (X ^^ k *> 1 >> 0 >> 1 >> 1 >> 0 >> r).
Proof.
  intros k Y r. simpl lpow. unfold W at 1. simpl Str_app.
  do 5 cstep.
  apply (shiftD k (1 >> Y)).
Qed.

Lemma macR_tape : forall m (L r : side),
  L {{C}}> X ^^ m *> 1 >> 0 >> 1 >> 1 >> 0 >> r ->> (3 * m + 5) / (1 >> 1 >> W ^^ (S m) *> L) {{C}}> r.
Proof.
  intros m L r. eapply ms_trans; [apply shiftC| |reflexivity].
  do 5 cstep. constructor.
Qed.
