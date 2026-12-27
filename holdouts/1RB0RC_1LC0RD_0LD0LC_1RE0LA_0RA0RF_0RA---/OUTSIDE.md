# What others know about 1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RA---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RAHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RAHHH.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^66.2 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalSegCfg .mD [.L2] []
step_mD_nil
    (L : List TokL) : (evalSegCfg .mD L []) [target_tm]⊢⁺ evalSegCfg .mAR (.L2 :: L) []
step_mD_0
    (L : List TokL) (R : List ℕ) : (evalSegCfg .mD L (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mAL (.L2 :: L) R
step_mD_1_nil
    (L : List TokL) : (evalSegCfg .mD L [1]) [target_tm]⊢⁺ evalSegCfg .mCR (.L2 :: L) [00]
step_mD_1_1_nil
    (L : List TokL) : (evalSegCfg .mD L [11]) [target_tm]⊢⁺ evalSegCfg .mAR (.L3b :: .L2 :: L) []
step_mD_1_1_0_nil
    (L : List TokL) : (evalSegCfg .mD L [110]) [target_tm]⊢⁺ evalSegCfg .mCR (.L2 :: L) []
step_mD_1_1_succ
    (k : ℕ) (L : List TokL) (R : List ℕ) : (evalSegCfg .mD L (1 :: 1 :: (k + 1) :: R)) [target_tm]⊢⁺ evalSegCfg .mAR (.L3b :: .L2 :: L) (k :: R)
step_mD_1_2
    (L : List TokL) (R : List ℕ) : (evalSegCfg .mD L (1 :: 2 :: R)) [target_tm]⊢⁺ evalSegCfg .mD (.L3b :: .L2 :: L) R
step_mD_1_succ3
    (k : ℕ) (L : List TokL) (R : List ℕ) : (evalSegCfg .mD L (1 :: (k + 3) :: R)) [target_tm]⊢⁺ evalSegCfg .mCR (.L2 :: L) (0 :: 0 :: k :: R)
step_mD_succ2
    (k : ℕ) (L : List TokL) (R : List ℕ) : (evalSegCfg .mD L ((k + 2) :: R)) [target_tm]⊢⁺ evalSegCfg .mAR (.L2 :: L) (k :: R)
step_mAR_nil
    (L : List TokL) : (evalSegCfg .mAR L []) [target_tm]⊢⁺ evalSegCfg .mAL L [2]
step_mAR_0
    (L : List TokL) (R : List ℕ) : (evalSegCfg .mAR L (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mCR L R
step_mAR_1
    (L : List TokL) (R : List ℕ) : (evalSegCfg .mAR L (1 :: R)) [target_tm]⊢⁺ evalSegCfg .mD (.L2 :: L) R
step_mAR_succ2
    (k : ℕ) (L : List TokL) (R : List ℕ) : (evalSegCfg .mAR L ((k + 2) :: R)) [target_tm]⊢⁺ evalSegCfg .mAL L (2 :: k :: R)
step_mCR_nil
    (L : List TokL) : (evalSegCfg .mCR L []) [target_tm]⊢⁺ evalSegCfg .mAR (.L2 :: L) []
step_mCR_0
    (L : List TokL) (R : List ℕ) : (evalSegCfg .mCR L (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mBR L R
step_mCR_succ
    (k : ℕ) (L : List TokL) (R : List ℕ) : (evalSegCfg .mCR L ((k + 1) :: R)) [target_tm]⊢⁺ evalSegCfg .mAR (.L2 :: L) (k :: R)
step_mBR_nil
    (L : List TokL) : (evalSegCfg .mBR L []) [target_tm]⊢⁺ evalSegCfg .mAR L [2]
step_mBR_0
    (L : List TokL) (R : List ℕ) : (evalSegCfg .mBR L (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mD (.L3 :: L) R
step_mBR_succ
    (k : ℕ) (L : List TokL) (R : List ℕ) : (evalSegCfg .mBR L ((k + 1) :: R)) [target_tm]⊢⁺ evalSegCfg .mAR L (2 :: k :: R)
step_mAL_nil
    (R : List ℕ) : (evalSegCfg .mAL [] R) [target_tm]⊢⁺ evalSegCfg .mAR [] (1 :: R)
step_mAL_L2
    (L : List TokL) (R : List ℕ) : (evalSegCfg .mAL (.L2 :: L) R) [target_tm]⊢⁺ evalSegCfg .mCL L (0 :: R)
step_mAL_L3
    (L : List TokL) (R : List ℕ) : (evalSegCfg .mAL (.L3 :: L) R) [target_tm]⊢⁺ evalSegCfg .mCL L (1 :: R)
step_mAL_L3b
    (L : List TokL) (R : List ℕ) : (evalSegCfg .mAL (.L3b :: L) R) [target_tm]⊢⁺ evalSegCfg .mAL L (2 :: R)
stepAL_sound
    (L : List TokL) (R : List ℕ) : (evalSegCfg .mAL L R) [target_tm]⊢⁺ evalCfg (stepAL L R)
step_mCL_nil_nil
    (evalSegCfg .mCL [] []) [target_tm]⊢⁺ evalSegCfg .mAR [] []
step_mCL_L2_nil
    (L : List TokL) : (evalSegCfg .mCL (.L2 :: L) []) [target_tm]⊢⁺ evalSegCfg .mAL L []
step_mCL_L3_nil
    (L : List TokL) : (evalSegCfg .mCL (.L3 :: L) []) [target_tm]⊢⁺ evalSegCfg .mAR L []
step_mCL_L3b_nil
    (L : List TokL) : (evalSegCfg .mCL (.L3b :: L) []) [target_tm]⊢⁺ evalSegCfg .mBR L []
step_mD_1_0_halts
    (L : List TokL) (R' : List ℕ) : ∃ cfg_h, ((evalSegCfg .mD L (1 :: 0 :: R')) [target_tm]⊢⁺ cfg_h) ∧ (step target_tm cfg_h).isNone
segmented_step_sound
    (m : SegMode) (L : List TokL) (R : List ℕ) (m' : SegMode) (L' : List TokL) (R' : List ℕ) (h : stepMacro m L R = some (m', L', R')) : (evalSegCfg m L R) [target_tm]⊢⁺ evalSegCfg m' L' R'
step_mD_1_1_0_cons
    (k : ℕ) (L : List TokL) (R : List ℕ) : (evalSegCfg .mD L (1 :: 1 :: 0 :: k :: R)) [target_tm]⊢⁺ evalSegCfg .mCR (.L2 :: L) ((k + 2) :: R)
step_mCL_nil_cons
    (k : ℕ) (R : List ℕ) : (evalSegCfg .mCL [] (k :: R)) [target_tm]⊢⁺ evalSegCfg .mAR [] ((k + 2) :: R)
step_mCL_L2_cons
    (k : ℕ) (L : List TokL) (R : List ℕ) : (evalSegCfg .mCL (.L2 :: L) (k :: R)) [target_tm]⊢⁺ evalSegCfg .mAL L ((k + 3) :: R)
step_mCL_L3_cons
    (k : ℕ) (L : List TokL) (R : List ℕ) : (evalSegCfg .mCL (.L3 :: L) (k :: R)) [target_tm]⊢⁺ evalSegCfg .mAR L ((k + 3) :: R)
step_mCL_L3b_cons
    (k : ℕ) (L : List TokL) (R : List ℕ) : (evalSegCfg .mCL (.L3b :: L) (k :: R)) [target_tm]⊢⁺ evalSegCfg .mBR L ((k + 1) :: R)
segmented_system_closed
    (s : SegState) (_ : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `D> 0 1 1` | 2 | 1 of 2 cells wrong, 23,125 times | `step_mD_1_0_halts` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "F05 twin windows: ten pairs": already in our reduction. Already used: `lean/Twin.lean` of each pair counts a 1 left of D as a halt of both machines. The board's condition was written more strictly than the proof needs: a 1 left of D does not have to be excluded. The board text is corrected.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Skelet 1-like Class 1.
- Newer tracker: Like Skelet #1. busycoq's macro step carries over to it (checked two ways). The front of the tape stays a growing base-5 counter.
- Tracker: simulated to: 1.0e17 steps

## Used here

- DeepMind's step map ran here for 6,780,813,312 macro steps (300 seconds, 7 December), no halt (`holdouts/dm_stepmaps_deep.json`).
- DeepMind's map ran here for 100,663,295 macro steps (5 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^200.5 steps (trusted).
