Title: Eqv_F03: 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB--- halts iff 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC--- halts

Base: BB6

This adds verify/Eqv_F03*.v, which proves that two BB(6) holdouts halt
together:

    tm  = 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB---   (bbchallenge 114477)
    tm' = 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---   (bbchallenge 70169)

    Theorem F03.eqv : halts tm c0 <-> halts tm' c0.

Print Assumptions F03.eqv: closed under the global context. Neither machine
is decided; this turns two open holdouts into one question.

The two tables differ only in F0. tm writes 0 and moves right into B. tm'
does F0 -> 1RC, C0 -> 0LD, D1 -> 0RB, which writes the same cells and ends
in the same configuration whenever the cell right of F is 0.

Proof.
- The abstract system and its invariant are a port to Rocq of Google
  DeepMind's word-run reduction for tm (see Attribution). A state is a mode
  (B going right, C going left, E going right, F going right) and two
  run-length stacks of tape words. stepMacro1 is one macro step;
  to_config reads a state as a configuration, the same reading for both
  machines.
- Eqv_F03_Sound: every stepMacro1 step is a run of both machines. The F0
  detour only happens in the FR rule, which already checks that the next
  two cells are 0, so the step needs no side condition. E facing 011 halts
  in both machines (E0 -> 1RA, A1 -> 0RF, F1 undefined). Both machines reach
  s0 from the blank tape in 59 steps.
- The invariant valid s is DeepMind's validState, with the recursive checks
  given an explicit fuel argument (Rocq needs structural recursion), plus the
  frame conditions on both stacks. Eqv_F03_LStack and Eqv_F03_RStack port
  the left-stack and right-stack algebra, and Eqv_F03_Pres proves
  valid_step: from a valid state, stepMacro1 either gives a valid state or
  stops at E facing 011.
- Eqv_F03 glues these with halts_iff from TM.v (f := stepMacro1,
  C := to_config, P := valid), as in Eqv_R04. valid s0 is one vm_compute
  at fuel 64.
- The Lean file does not decide tm. Its theorem is_word_run_cryptid says
  that tm is a "word-run cryptid": its run is exactly the run of this
  abstract system, which also meets DeepMind's non-triviality conditions
  (the reachability and nowhere-density witnesses). Its step function
  stepMacro runs six stepMacro1 steps at once on long tapes, as a speed-up.
  This port uses stepMacro1 directly and leaves out the cryptid
  conditions, because the equivalence only needs the system, the
  invariant, step soundness and the halting shape.

Files (in build order): Eqv_F03_Defs, Eqv_F03_Tape, Eqv_F03_Sound,
Eqv_F03_Valid, Eqv_F03_Frames, Eqv_F03_RStack, Eqv_F03_LStack,
Eqv_F03_Inv, Eqv_F03_Pres, Eqv_F03.

Check: in verify/, after the core up to Individual62.v, the ten files
(about 4,600 lines) compile one after another with coqc -Q . BusyCoq in
about 45 s with Coq 8.18.0, on the BB6 head 1acb814.
coqchk -Q . BusyCoq BusyCoq.Eqv_F03 accepts it. Like Eqv_R04.v, the files
are not added to the Makefile's ALLVFILES.

Attribution.
- The word-run reduction, the system stepMacro1, the invariant validState
  and the structure of the preservation proof are ported from Google
  DeepMind's Lean proof for 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB---,
  google-deepmind/cryptids pull request 61, file
  BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RBHHH.lean,
  Copyright Google LLC, Apache License 2.0. Definitions and lemma names
  follow that file where possible; file headers say which sections they port.
  DeepMind's file treats tm only; the equivalence with tm' is not in it.
- The pairing of the two machines and the observation that they differ only
  by the F0 detour come from this project's Lean proof halts_iff_pair
  (tools/deepmind/wordrun/f03/F03Pair.lean in
  fractal-geometry-explorer/busy-beaver-explorer).
- Machine names and ids are from the bbchallenge BB(6) holdout list
  (https://wiki.bbchallenge.org/w/images/5/5e/BB6_holdouts_608.txt).
- TM.v halts_iff and the layout of the glue follow busycoq's existing
  Eqv_*.v files.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_014Lng7sGwTVRMNY8YeTfWXJ
