# What others know about 1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RAHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RAHHH.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^1,421 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> ### `stepBox` helpers, 6-way `drainMAR`, 4-way `sweepMBL`, `c4b_acc`, and `stepBox_terminates`

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
step_sD_succ
    (d : ℕ) (b : Bool) (L0 : List (ℕ × ℕ)) (tR : zB) : (⟨some sF, ⟨0, encLeft L0, rWord (d + 1, b) +> tR⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ ⟨some sF, ⟨0, encLeft (push1L L0), rWord (d, b) +> tR⟩⟩
step_sD_zero_false
    (L0 : List (ℕ × ℕ)) (tR : zB) : (⟨some sF, ⟨0, encLeft L0, rWord (0, false) +> tR⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ ⟨some sF, ⟨0, encLeft (push1L L0), 0 >> tR⟩⟩
step_sD_zero_true
    (L0 : List (ℕ × ℕ)) (tR : zB) : (⟨some sF, ⟨0, encLeft L0, rWord (0, true) +> tR⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ ⟨some sF, ⟨0, encLeft (push1L L0), 0 >> 0 >> tR⟩⟩
sweep_sD_false
    (d : ℕ) (L0 : List (ℕ × ℕ)) (tR : zB) : (⟨some sF, ⟨0, encLeft L0, rWord (d, false) +> tR⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ ⟨some sF, ⟨0, encLeft (push1LN (d + 1) L0), 0 >> tR⟩⟩
sweep_sD_true
    (d : ℕ) (L0 : List (ℕ × ℕ)) (tR : zB) : (⟨some sF, ⟨0, encLeft L0, rWord (d, true) +> tR⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ ⟨some sF, ⟨0, encLeft (push1LN (d + 1) L0), 0 >> 0 >> tR⟩⟩
step_fromSD0
    (L0 : List (ℕ × ℕ)) (d : ℕ) (b : Bool) (Rt : List (ℕ × Bool)) : (⟨some sF, ⟨0, encLeft L0, encRight ((d, b) :: Rt)⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ evalMacro (stepFromSD0 L0 d b Rt)
sweep_sF
    (o : ℕ) (Lt : List (ℕ × ℕ)) (accR : zB) : (((oWord o +> encLeft Lt) <{{sE}} accR) : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ ⟨some sE, ⟨0, encLeft Lt, onesThen o accR⟩⟩
step_fromSF0
    (Lt : List (ℕ × ℕ)) (R_pos : List (ℕ × Bool)) : (⟨some sE, ⟨0, encLeft Lt, encRight R_pos⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ evalMacro (stepFromSF0 Lt R_pos)
step_AR_halts
    (L : List (ℕ × ℕ)) (d : ℕ) (b : Bool) (Rt : List (ℕ × Bool)) : ∃ cfg', ((evalMacroCfg .mAR L ((d + 1, b) :: Rt)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
macro_step_sound
    (m : MacroMode) (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) (m' : MacroMode) (L' : List (ℕ × ℕ)) (R' : List (ℕ × Bool)) (h : stepMacro m L R = some (m', L', R')) : (evalMacroCfg m L R) [target_tm]⊢⁺ evalMacroCfg m' L' R'
macro_step_or_halt
    (m : MacroMode) (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (∃ m' L' R', stepMacro m L R = some (m', L', R') ∧ (evalMacroCfg m L R) [target_tm]⊢⁺ evalMacroCfg m' L' R') ∨ (∃ cfg', ((evalMacroCfg m L R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone)
step_mAR_t100
    (L : List (ℕ × ℕ)) (tR : zB) : (((encLeft L) {{sB}}> (rTokWord .t100 +> tR)) : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ ((encLeft (push10L (push0L L))) {{sB}}> tR)
sweep_t100_prefix
    (ts : List RTok) (L : List (ℕ × ℕ)) : (((encLeft L) {{sB}}> encToks ts) : Cfg (Fin 2) (Fin 6)) [target_tm]⊢* ((encLeft (stripT100 L ts).1) {{sB}}> encToks (stripT100 L ts).2)
exit_mBL_to_mD1
    (R : List (ℕ × Bool)) : (evalMacroCfg .mBL [] R) [target_tm]⊢⁺ evalCfg (.mD1, (pairsToSegR R).1, (pairsToSegR R).2)
exit_mBL_00
    (R : List (ℕ × Bool)) : (evalMacroCfg .mBL [(0, 0)] R) [target_tm]⊢⁺ evalCfg (.mB2, (pairsToSegR R).1, (pairsToSegR R).2)
exit_mBL_0_succ
    (o : ℕ) (R : List (ℕ × Bool)) : (evalMacroCfg .mBL [(0, o + 1)] R) [target_tm]⊢⁺ evalCfg (.mB1, (pairsToSegR ((o, false) :: normHeadR R)).1, (pairsToSegR ((o, false) :: normHeadR R)).2)
exit_mBL_10
    (R : List (ℕ × Bool)) : (evalMacroCfg .mBL [(1, 0)] R) [target_tm]⊢⁺ evalCfg (.mD1, (pairsToSegR (normHeadR ((0, false) :: normHeadR R))).1, (pairsToSegR (normHeadR ((0, false) :: normHeadR R))).2)
exit_state_reaches_seg
    (s : MacroState) (hex : isExitState s = true) : ∃ s', ValidSeg s' ∧ ((evalMacro s) [target_tm]⊢* evalCfg s')
macro_drains_of_acc
    (s : MacroState) (hacc : Acc StepBoxRel s) : ∃ cfg', ((evalMacro s) [target_tm]⊢* cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
finish_from_macro
    (c0 : Cfg (Fin 2) (Fin 6)) (m : MacroMode) (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) (h0 : c0 [target_tm]⊢⁺ evalMacroCfg m L R) : ∃ cfg', (c0 [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
step_mB1_to_mD1
    (d : ℕ) (ts : List RTok) : (evalCfg (.mB1, d, ts)) [target_tm]⊢⁺ evalCfg (.mD1, 0, .t10 :: addOnes d ts)
step_mB2_to_mD1
    (d : ℕ) (ts : List RTok) : (evalCfg (.mB2, d, ts)) [target_tm]⊢⁺ evalCfg (.mD1, 0, .t100 :: addOnes d ts)
step_mD1_t10
    (ts : List RTok) : (evalCfg (.mD1, 0, .t10 :: ts)) [target_tm]⊢⁺ evalMacroCfg .mAR (stripT100 [(0, 0), (0, 1)] ts).1 (toPairs 0 (stripT100 [(0, 0), (0, 1)] ts).2)
segmented_step_sound
    (s : SegState) (_ : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
exit_mCR_nil_cons
    (p : ℕ × Bool) (Rt : List (ℕ × Bool)) : (evalMacroCfg .mCR [] (p :: Rt)) [target_tm]⊢⁺ evalCfg (.mD1, (pairsToSegR (normHeadR (p :: Rt))).1, (pairsToSegR (normHeadR (p :: Rt))).2)
segmented_system_closed
    ∀ s : SegState, ValidSeg s → ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `B> 1 1` | 1 | 1 of 1 cells wrong, 37,444,047 times | `step_AR_halts` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Skelet 1-like Class 1.
- Newer tracker: Our experiments suggest the outcome turns on chaotic digits.
- Tracker: simulated to: 1.0e17 steps

## Used here

- DeepMind's map ran here for 603,979,775 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^139.4 steps (trusted).
- Our own model ran deeper, a run that the ledger does not count: 10^4,300,000 visits of the right end without a halt (`README.md`, computed; `tools/outside/our_depths.json`).
