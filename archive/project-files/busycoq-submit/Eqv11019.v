From BusyCoq Require Import BBinf Individual62.
Require Import Ascii String List PeanoNat NArith.


Lemma Permute_halts_iff tm tm' f q t:
  Perm tm tm' f ->
  halts tm (q,t) <->
  halts tm' (f q,t).
Proof.
  intro H.
  split; intro.
  - eapply perm_halts; eauto.
  - eapply perm_halts'; eauto.
Qed.

Open Scope N.

Definition Q_from_char'(x:ascii):Q :=
match Q_from_char x with
| Some y => y
| _ => A
end.

Fixpoint mp_from_str(x:string)(n:Q):Q :=
match x with
| String x0 (String x1 (String x2 (String x3 (String x4 (String x5 _))))) =>
  match n with
  | A => Q_from_char' x0
  | B => Q_from_char' x1
  | C => Q_from_char' x2
  | D => Q_from_char' x3
  | E => Q_from_char' x4
  | F => Q_from_char' x5
  end
| _ => n
end.

Ltac solve_evstep T :=
  eapply without_counter;
  eapply multistep_c_spec with (n:=N.to_nat T);
  vm_compute;
  simpl_tape;
  reflexivity.

Ltac solve_eqv tm tm' f T1 T2 :=
  rewrite (halts_evstep_iff tm);
  [ | solve_evstep T1 ];
  rewrite (halts_evstep_iff tm');
  [ | solve_evstep T2 ];
  eapply (Permute_halts_iff tm tm' f);
  split;
  [ intros q s; destruct q,s; cbn; congruence
  | intros q s s' d q'; destruct q,s; cbn; intros H; inverts H; reflexivity ].

Module TM58.
Definition tm := TM_from_str "1LB1RE_1RC0LD_1LE0LB_0LC0RE_1RB0RF_---1RA".
Definition tm' := TM_from_str "1RB0RD_1RC0LF_1LA0LB_---1RE_1LB1RA_0LC0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof.
  solve_eqv tm tm' (mp_from_str "EBCFAD") 10 1.
Time Qed.
End TM58.

Module TM357.
Definition tm := TM_from_str "1LB0LC_1RC0RE_1RA0LD_0LA0RB_---1RF_1LC1RB".
Definition tm' := TM_from_str "1RB0RD_1RC0LF_1LA0LB_---1RE_1LB1RA_0LC0RA".
Lemma eqv: halts tm c0 <-> halts tm' c0.
Proof.
  solve_eqv tm tm' (mp_from_str "CABFDE") 5 1.
Time Qed.
End TM357.

From BusyCoq Require M_1RB0RD_1RC0LF_1LA0LB_HHH1RE_1LB1RA_0LC0RA.

Theorem nonhalt58 : ~ halts TM58.tm c0.
Proof. intros H. apply TM58.eqv in H. exact (M_1RB0RD_1RC0LF_1LA0LB_HHH1RE_1LB1RA_0LC0RA.nonhalt H). Qed.
Theorem nonhalt357 : ~ halts TM357.tm c0.
Proof. intros H. apply TM357.eqv in H. exact (M_1RB0RD_1RC0LF_1LA0LB_HHH1RE_1LB1RA_0LC0RA.nonhalt H). Qed.
Print Assumptions nonhalt58.
Print Assumptions nonhalt357.
