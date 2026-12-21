(* 1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0LC--- halts (PR #100, ID 127983).
   Started on blank tape it is, up to renaming states and reflection, the shared
   source table of T4Shared started in C. *)
From BusyCoq Require Import Individual62 T4Shared.
From Coq Require Import String.
Local Open Scope string_scope.

Module TM1.
Definition tm := Eval compute in (TM_from_str "1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0LC---").

Definition permState (q : Q) : Q :=
  match q with
  | A => C | B => D | C => A | D => B | E => E | F => F
  end.

Lemma perm_src : Perm (flip src_tm) tm permState.
Proof.
  split.
  - intros q s H. destruct q, s; cbv in H |- *; try discriminate; reflexivity.
  - intros q s s' d q' H. destruct q, s; cbv in H |- *; inversion H; subst; reflexivity.
Qed.

Lemma cert_ok : checker 19 C = true.
Proof. vm_check_eq. Qed.

Theorem halt : halts tm c0.
Proof.
  pose proof (checker_src_halt _ _ cert_ok) as H.
  apply flip_halts in H.
  change (flip_conf (C;; tape0)) with (C;; tape0) in H.
  exact (perm_halts _ _ _ _ _ perm_src H).
Qed.
End TM1.

Print Assumptions TM1.halt.
