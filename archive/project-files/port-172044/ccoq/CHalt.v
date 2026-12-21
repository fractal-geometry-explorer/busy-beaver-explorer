From Coq Require Import Lists.List Arith PArith NArith Lia.
From BusyCoq Require Import Individual62 H172044CSim H172044CMac H172044CRun.
Set Default Goal Selector "!".

(** Splitting a counted run, and the uniqueness of the halting time. *)
Lemma ms_split : forall tm n d c c'', c -[ tm ]->> (n + d) / c'' -> exists c', c -[ tm ]->> n / c' /\ c' -[ tm ]->> d / c''.
Proof.
  intros tm n. induction n as [|n IH]; intros d c c'' H.
  - exists c. split; [constructor|exact H].
  - simpl in H. inversion H as [|k1 x1 c1 x2 Hs Hr]; subst.
    destruct (IH d c1 c'' Hr) as [c' [H1 H2]]. exists c'. split; [econstructor; eassumption|exact H2].
Qed.

Lemma halted_stuck : forall tm c c', halted tm c -> ~ (c -[ tm ]-> c').
Proof.
  intros tm [q [[l s] r]] c' Hh Hs. unfold halted in Hh.
  inversion Hs; subst; congruence.
Qed.

Lemma halts_in_le : forall tm c n m, halts_in tm c n -> halts_in tm c m -> (n <= m)%nat -> n = m.
Proof.
  intros tm c n m [ch1 [H1 Hh1]] [ch2 [H2 Hh2]] Hle.
  destruct (ms_split tm n (m - n) c ch2 ltac:(replace (n + (m - n))%nat with m by lia; exact H2)) as [c' [G1 G2]].
  pose proof (multistep_deterministic _ _ _ _ _ H1 G1) as E. subst c'.
  destruct (m - n)%nat eqn:Ed; [lia|].
  inversion G2 as [|k1 x1 c1 x2 Hs Hr]; subst. exfalso. exact (halted_stuck _ _ _ Hh1 Hs).
Qed.

Lemma halts_in_unique : forall tm c n m, halts_in tm c n -> halts_in tm c m -> n = m.
Proof.
  intros tm c n m H1 H2. destruct (Nat.le_ge_cases n m).
  - exact (halts_in_le _ _ _ _ H1 H2 H).
  - symmetry. exact (halts_in_le _ _ _ _ H2 H1 H).
Qed.

(** The number of steps to the halting configuration (the halting transition, the bbchallenge convention,
    adds one: 853177647932005270554892218084645935472995035642746848454477793277027802995098762076895667304703808111420498351739937140047615589683). *)
Definition K : N := 853177647932005270554892218084645935472995035642746848454477793277027802995098762076895667304703808111420498351739937140047615589682%N.

Lemma run_halts : run 33554432%positive start = RHalt K.
Proof. vm_cast_no_check (eq_refl (RHalt K)). Time Qed.

Theorem halts_172044 : halts tm c0.
Proof. exists (N.to_nat K). exact (run_halts_in _ _ run_halts). Qed.

(** The machine reaches its halting configuration after exactly K steps, and only then. *)
Theorem steps_172044 : halts_in tm c0 (N.to_nat K) /\ forall n, halts_in tm c0 n -> n = N.to_nat K.
Proof.
  pose proof (run_halts_in _ _ run_halts) as H. split; [exact H|].
  intros n Hn. exact (halts_in_unique _ _ _ _ Hn H).
Qed.

Print Assumptions halts_172044.
Print Assumptions steps_172044.
