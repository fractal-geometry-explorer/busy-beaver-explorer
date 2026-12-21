From Coq Require Import Lists.List PArith NArith.
From BusyCoq Require Import Individual62 H172044Sim H172044Mac H172044Run.
Set Default Goal Selector "!".

(** The simulator, started on blank tape, meets the halting transition within 2^25 rounds (evaluated by the
    kernel's virtual machine, [vm_compute]). *)
Lemma run_halts : run 33554432 start = RHalt.
Proof. vm_cast_no_check (eq_refl RHalt). Time Qed.

Theorem halts_172044 : halts tm c0.
Proof.
  pose proof (run_sound 33554432 start) as H. rewrite run_halts in H.
  rewrite semc_start in H. exact H.
Qed.

Print Assumptions halts_172044.
