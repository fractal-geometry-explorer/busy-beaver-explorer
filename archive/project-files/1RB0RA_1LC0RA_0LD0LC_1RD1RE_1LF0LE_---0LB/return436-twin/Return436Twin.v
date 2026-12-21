From BusyCoq Require Import Individual62 ES_v3 Return436.
Require Import NArith String.

(* The twin of #436 is its table started in F, mirrored. From F the
   blank tape gives #436's seed with one more 1 at the right end, and
   the same return-count evaluator then reaches a halt. *)
Module TM436Twin.
Import TM436.
Definition tm' := Eval compute in (TM_from_str "1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB").

Definition ren (q : Q) : Q :=
  match q with
  | A => B | B => C | C => D | D => E | E => F | F => A
  end.

Ltac compare_tables :=
  split;
  [intros q s H; destruct q, s; cbv in H |- *; congruence
  |intros q s w d q' H; destruct q, s; cbv in H |- *; inversion H; subst; reflexivity].
Lemma twin_perm : Perm (flip tm) tm' ren.
Proof. compare_tables. Qed.

Definition seed' :=
  wma (putd 3 (X 0 (W1 (Dn 0 (X 0 (W1 (X 0 (Dn 0 (W1 (W1 (W1 Nil))))))))))).
Lemma boot' : reaches (F;; tape0) (enter blank (tape_of seed')).
Proof. esx. Qed.

Definition check' d n :=
  match solve d (fun _ _ => None) n seed' with
  | None => false | Some w => terminal w end.

Lemma check'_ok d n : check' d n = true -> halts tm (F;; tape0).
Proof.
  unfold check'. destruct (solve d _ n seed') as [v|] eqn:K; [|discriminate].
  intro H. apply (solve_ok d (fun _ _ => None) ltac:(intros ? ? ?; discriminate)) in K.
  eapply halts_evstep; [exact (terminal_ok _ H)|].
  eapply evstep_trans; [apply boot'|].
  exact (on_blank _ _ _ K).
Qed.

Definition returns : N := 0%N.

Theorem halt: halts tm' c0.
Proof.
  apply (perm_halts _ _ _ F tape0 twin_perm).
  change (F;; tape0) with (flip_conf (F;; tape0)). apply flip_halts.
  apply (check'_ok 23 returns). vm_check_eq.
Qed.
End TM436Twin.
Print Assumptions TM436Twin.halt.
