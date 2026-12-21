(* 1RB0LE_1RC1RB_1LD0RA_1LA1LC_0LC0LF_0RB--- halts (PR #102, ID 67137).
   Started on blank tape it is, up to renaming states, the shared
   source table of T4Shared started in D. *)
From BusyCoq Require Import Individual62 T4Shared.
From Coq Require Import String.
Local Open Scope string_scope.

Module TM1.
Definition tm := Eval compute in (TM_from_str "1RB0LE_1RC1RB_1LD0RA_1LA1LC_0LC0LF_0RB---").

Definition permState (q : Q) : Q :=
  match q with
  | A => B | B => C | C => D | D => A | E => E | F => F
  end.

Lemma perm_src : Perm src_tm tm permState.
Proof.
  split.
  - intros q s H. destruct q, s; cbv in H |- *; try discriminate; reflexivity.
  - intros q s s' d q' H. destruct q, s; cbv in H |- *; inversion H; subst; reflexivity.
Qed.

Lemma cert_ok : checker 20 D = true.
Proof. vm_check_eq. Qed.

Theorem halt : halts tm c0.
Proof.
  pose proof (checker_src_halt _ _ cert_ok) as H.
  exact (perm_halts _ _ _ _ _ perm_src H).
Qed.
End TM1.

Print Assumptions TM1.halt.
