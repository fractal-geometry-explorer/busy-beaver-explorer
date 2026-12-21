# F03 busycoq port: working notes

The user chose the full Rocq port of DeepMind's word-run reduction for the F03 pair
1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB--- / 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---.

- busycoq clone: /home/user/busycoq, branch claude/project-thread-df0m3o reset to origin/BB6 (1acb814).
  Coq 8.18 comes from apt (`sudo apt-get update && sudo apt-get install -y coq`).
  Build the deps with `cd verify && make Makefile.coq && make -f Makefile.coq Individual62.vo`.
- Lean source: /tmp/cryptids/BusyBeaver/BB6/Accelerations/WordRunReduction/M_..._0RBHHH.lean.
  If /tmp is gone, re-fetch the cryptids PR 61 source.
- Files (copies are kept here):
  - Eqv_F03_Defs.v: the system, stepMacro1, and the validity checks with fuel. Checked: s64 matches,
    and validity holds for 3,000 steps from s0.
- Plan:
  - f := stepMacro1 (the 6-fold acceleration is dropped), P := valid, C := to_config (the same for both
    machines), via TM.v halts_iff as in Eqv_R04.
  - F0 detour: Y does F0 -> 1RC, C0 -> 0LD, D1 -> 0RB, which equals X's F0 -> 0RB when the next cell is 0.
  - Port order: TM soundness lemmas, then validity preservation, then none-halts, then glue.

## Tape half (thread "Port the F03 tape half to Coq"), done 2026-12-05
- Eqv_F03_Sound.v (module F03S, imports F03D and F03T, changes neither). Compiles with Coq 8.18
  in about 6 s; every theorem is closed under the global context (no axioms, no admits).
- stepMacro1_runs b s s' : stepMacro1 s = Some s' -> to_config s -[machine b]->+ to_config s'.
  No side conditions: the F0 detour only happens in the FR rule, which already checks the next two cells are 0.
- er_d011_halts / stuck_halts: E facing D011 halts in both machines (E0 1RA, A1 0RF, F1 undefined).
- start_runs b : c0 -[machine b]->* to_config s0.
- step_hyp P Hpres Hstuck: the step hypothesis of TM.v halts_iff (f := stepMacro1, C := to_config),
  given Hpres (P preserved) and Hstuck (P s -> stepMacro1 s = None -> md s = ER /\ RR s = (D011,_)::_).
  Hstuck is invariant-half work: in Lean it uses stepClChain_alg, stepClChain_ep_alg, stepBrEp_alg,
  stepBrNormal_alg, fr_353_alg and z00_step_ok inside stepMacro1_none_halts.

## Invariant half: conventions (all files)
- File order: Eqv_F03_Defs (F03D), Eqv_F03_Tape (F03T), Eqv_F03_Sound (F03S), Eqv_F03_Valid (F03V: fuel_S, fuel_le),
  Eqv_F03_RStack (F03R, Lean section 6, lines 2849-5522), Eqv_F03_LStack (F03L: lines 1500-2848),
  Eqv_F03_Main (section 7 plus the glue). Each file imports the earlier ones it needs. Do not edit Defs; put new
  helpers in your own file.
- Lean to Rocq names: MergedRunFrames specL -> mergedL, MergedRunFrames specR -> mergedR,
  AnchoredFrames specR -> anchoredR, stackBitLen specL -> lenL. Lean `x = true` with decide becomes Nat.leb or
  Nat.eqb as in Defs.
- Fuel: the ok* checks take fuel n as their first argument. In hypotheses, `okX args = true` becomes
  `okX n args = true` for a universally quantified n. In conclusions use the same n when the Lean proof only
  rewrites with equations at equal depth (for example mono lemmas). Otherwise conclude `exists n', okX n' ... = true`.
  fuel_le (Eqv_F03_Valid) lifts any fuel to a larger one. Lean's termination_by proofs are not needed; prove by
  induction on n (or by strong induction on a measure if needed).
- Lean equations like `unfold okEr` become `cbn [okEr]` on fuel `S n`. Use fuel_le to get a successor fuel.
- Eqv_F03_Frames.v (F03F, imports only Defs) holds mergedR/anchoredR/mergedL lemmas for pushW001, peelW001,
  bumpZeroR, prependZ00, pushZerosR, peelZeroR, pushO1/pushO01/pushO01Cnt/peelO1/peelO01/pushZeroFromO1, and the
  *_ne_nil lemmas (Lean section 4, mrg*/anc*). Its `fr` tactic solves most frame goals after destructing lists.
- Eqv_F03_LStack.v (F03L) has `dlia`, which is lia with Nat div/mod by constants eliminated (plain lia in 8.18
  can't do mod). Use rewrite lemmas vst_one/vst_O1/vst_O01 instead of cbn on validSlTail, because cbn unfolds mod.

## Main thread status, 2026-12-05 23:20
- Eqv_F03_Inv.v (F03I), Eqv_F03_Pres.v (F03P: valid_step), Eqv_F03.v (F03.eqv) compile against Eqv_F03_RStub.v.
  Print Assumptions F03.eqv lists only F03R.empty_R_bounce and F03R.z00_step_ok.
- To finish: replace RStub by Eqv_F03_RStack.v (change the import in Eqv_F03_Pres.v from Eqv_F03_RStub to
  Eqv_F03_RStack), delete RStub, full build of all ten files, coqchk, fill the TODOs in PR_DRAFT.md,
  one commit on claude/project-thread-df0m3o, ask the coordinator before pushing, PR against BB6.

## R-stack section (thread "Port the F03 tape half to Coq"), done 2026-12-05
- Eqv_F03_RStack.v (module F03R, imports only F03D and F03V; 2,170 lines, about 18 s with Coq 8.18).
  Ports Lean section 6 (lines 2849-5522). No admits, no axioms.
- empty_R_bounce and z00_step_ok match Eqv_F03_RStub.v word for word. Checked by restating them in a scratch
  file and closing them with `exact`, and by a full build (Frames, LStack, Inv, Pres with RStub -> RStack,
  then Eqv_F03.v). Print Assumptions on eqv: "Closed under the global context".
- all2R_grow_ok returns GA/GB/GC (the three Lean closure facts), for any ar.
- Committed 5fc9cb6 on claude/project-thread-df0m3o; bundle at f03-busycoq/eqv_f03.bundle. Not pushed yet (waiting for coordinator's push slot).
