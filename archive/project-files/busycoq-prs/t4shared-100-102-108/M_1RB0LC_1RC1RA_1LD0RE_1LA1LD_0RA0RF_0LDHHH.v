(* 1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA0RF_0LD--- halts (PR #108, ID 155900).
   Started on blank tape it is, up to renaming states and reflection, the shared
   source table of T4Shared started in B. *)
From BusyCoq Require Import Individual62 T4Shared.
From Coq Require Import String.
Local Open Scope string_scope.

Module TM1.
Definition tm := Eval compute in (TM_from_str "1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA0RF_0LD---").

Definition permState (q : Q) : Q :=
  match q with
  | A => D | B => A | C => B | D => C | E => E | F => F
  end.

Lemma perm_src : Perm (flip src_tm) tm permState.
Proof.
  split.
  - intros q s H. destruct q, s; cbv in H |- *; try discriminate; reflexivity.
  - intros q s s' d q' H. destruct q, s; cbv in H |- *; inversion H; subst; reflexivity.
Qed.

Lemma cert_ok : checker 19 B = true.
Proof. vm_check_eq. Qed.

Theorem halt : halts tm c0.
Proof.
  pose proof (checker_src_halt _ _ cert_ok) as H.
  apply flip_halts in H.
  change (flip_conf (B;; tape0)) with (B;; tape0) in H.
  exact (perm_halts _ _ _ _ _ perm_src H).
Qed.
End TM1.

Print Assumptions TM1.halt.
