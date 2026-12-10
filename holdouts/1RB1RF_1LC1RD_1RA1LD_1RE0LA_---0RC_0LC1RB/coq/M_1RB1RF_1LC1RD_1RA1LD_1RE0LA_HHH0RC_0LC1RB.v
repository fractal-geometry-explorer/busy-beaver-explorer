(* 1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB never halts.

   With the states renamed (A->B, B->C, C->A), this is the table of
   1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC started in state B; that machine's proof
   (M_1RB1LD_1RC1RF_1LA1RD_1RE0LB_HHH0RA_0LA1RC) is pull request 146's with the twin's base rules.
   After 42 steps the tape is one of that proof's raw configurations
   (REra true [VZ0] false), and its symbolic engine reaches the invariant InvM5
   after 263,397 steps; the rest of the argument is pull request 146's. *)

From BusyCoq Require Import Individual62.
From BusyCoq Require M_1RB1LD_1RC1RF_1LA1RD_1RE0LB_HHH0RA_0LA1RC.
From Coq Require Import Bool List NArith Lia String.
Import ListNotations.

Module M157488 := M_1RB1LD_1RC1RF_1LA1RD_1RE0LB_HHH0RA_0LA1RC.Internal.

Module Internal.
Import M157488.
Set Default Goal Selector "!".
Local Open Scope N_scope.

(* Start in state B: the same table started elsewhere reaches a raw configuration after 42 steps. *)
Definition rawStartB : RawState := REra true [VZ0] false.

Lemma entryB_steps : (B;; tape0) -[ tm ]->+ encodeRaw rawStartB.
Proof.
  unfold tape0, s0.
  eapply progress_intro; [tm_step_one | norm_tape_step].
  do 41 step_ev.
  match goal with |- evstep _ ?a ?b => replace b with a; [apply evstep_refl|] end.
  unfold encodeRaw, rawStartB, expandV.
  cbn [encLeft1 encRight1 repSymN N.iter Pos.iter N.add Pos.add Pos.succ].
  repeat f_equal; try (symmetry; apply zero_cons_0inf).
Qed.

Definition mkEntryStartB : TowerSymState :=
  mkTowerSymState true [SVZ0] false DTEmpty 0 MCEmpty false.

Lemma mkEntryStartB_evalWF : EvalStateWF 0 tierDummy (fun _ => 0) mkEntryStartB rawStartB.
Proof.
  unfold EvalStateWF, mkEntryStartB, rawStartB. cbn.
  split; [split; [lia | intros sid sd hlk; unfold lookupDef in hlk; rewrite dtLookupPos_empty in hlk; discriminate] |].
  split; [intros sid sd hlk; unfold lookupDef in hlk; rewrite dtLookupPos_empty in hlk; discriminate |].
  split; [intros sid m v hlk; unfold cacheLookup in hlk; rewrite cacheLookupAux_empty in hlk; discriminate |].
  split; [intros sid m v hlk; unfold cacheLookup in hlk; rewrite cacheLookupAux_empty in hlk; discriminate |].
  exists [VZ0]. split; [reflexivity | repeat split; exact I].
Qed.

Definition checkEntryRunB (steps : positive) : bool :=
  match runTowerSymPos 350 0 steps mkEntryStartB with
  | None => false
  | Some st => checkEntryInvM5StateStrict st
  end.

Lemma checkEntryRunB_sound (steps : positive) (h : checkEntryRunB steps = true) :
  exists x t0 t1 t2 t3 t4,
    encodeRaw rawStartB -[ tm ]->* encodeRaw (mkM5Raw x t0 t1 t2 t3 t4) /\
    InvM5 x t0 t1 t2 t3 t4.
Proof.
  unfold checkEntryRunB in h.
  destruct (runTowerSymPos 350 0 steps mkEntryStartB) as [stEnd |] eqn:Hrun; [| discriminate h].
  destruct (runTowerSymPos_sound 350 0 tierDummy tierOk_dummy steps (fun _ => 0) mkEntryStartB stEnd rawStartB
    mkEntryStartB_evalWF Hrun) as [_ [env' [rEnd [_ [hreach hewf]]]]].
  destruct (checkEntryInvM5StateStrict_sound 0 tierDummy env' tierOk_dummy stEnd rEnd hewf h)
    as [x [t0 [t1 [t2 [t3 [t4 [hr hinv]]]]]]].
  subst rEnd. exists x, t0, t1, t2, t3, t4. split; assumption.
Qed.

Lemma entryB_run_ok : checkEntryRunB 263397%positive = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Theorem nonhaltB : ~ halts tm (B;; tape0).
Proof.
  destruct (checkEntryRunB_sound 263397%positive entryB_run_ok)
    as [x0 [t0 [t1 [t2 [t3 [t4 [hrun hinv0]]]]]]].
  eapply multistep_nonhalt.
  - exact (s_trans (p_to_s entryB_steps) hrun).
  - eapply progress_nonhalt with (P := fun c =>
      exists x a0 a1 a2 a3 a4, c = encodeRaw (mkM5Raw x a0 a1 a2 a3 a4) /\ InvM5 x a0 a1 a2 a3 a4).
    + intros c [x [a0 [a1 [a2 [a3 [a4 [-> hinv]]]]]]].
      destruct (invM5_step_of_cases m5_cases_all x a0 a1 a2 a3 a4 hinv)
        as [x' [a0' [a1' [a2' [a3' [a4' [hprog hinv']]]]]]].
      exists (encodeRaw (mkM5Raw x' a0' a1' a2' a3' a4')).
      split; [exists x', a0', a1', a2', a3', a4'; split; [reflexivity | exact hinv'] | exact hprog].
    + exists x0, t0, t1, t2, t3, t4. split; [reflexivity | exact hinv0].
Qed.

End Internal.
Import Internal.
Local Open Scope string_scope.

Definition tm : TM := TM_from_str "1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB".

Definition rename (q : Q) : Q := match q with A => B | B => C | C => A | D => D | E => E | F => F end.

Lemma renamed : Perm tm M157488.tm rename.
Proof.
  split.
  - intros [] [] H; vm_compute in H |- *; congruence.
  - intros [] [] w d q H; vm_compute in H |- *; inversion H; reflexivity.
Qed.

Theorem nonhalt : ~ halts tm c0.
Proof.
  apply (perm_nonhalt tm M157488.tm rename A tape0); [apply renamed | apply nonhaltB].
Qed.
