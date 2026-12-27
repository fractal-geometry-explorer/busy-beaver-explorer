# What others know about 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LE---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LEHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LEHHH.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^60.1 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalSegCfg .mD [] []
step_mD_nil
    (R : List TokR) : (evalSegCfg .mD [] R) [target_tm]⊢⁺ evalSegCfg .mAR [] (.L2 :: R)
step_mD_0
    (L : List ℕ) (R : List TokR) : (evalSegCfg .mD (0 :: L) R) [target_tm]⊢⁺ evalSegCfg .mAL L (.L2 :: R)
step_mD_1_nil
    (R : List TokR) : (evalSegCfg .mD [1] R) [target_tm]⊢⁺ evalSegCfg .mCR [00] (.L2 :: R)
step_mD_1_1_nil
    (R : List TokR) : (evalSegCfg .mD [11] R) [target_tm]⊢⁺ evalSegCfg .mAR [] (.L3b :: .L2 :: R)
step_mD_1_1_0_nil
    (R : List TokR) : (evalSegCfg .mD [110] R) [target_tm]⊢⁺ evalSegCfg .mCR [] (.L2 :: R)
step_mD_1_1_succ
    (k : ℕ) (L : List ℕ) (R : List TokR) : (evalSegCfg .mD (1 :: 1 :: (k + 1) :: L) R) [target_tm]⊢⁺ evalSegCfg .mAR (k :: L) (.L3b :: .L2 :: R)
step_mD_1_2
    (L : List ℕ) (R : List TokR) : (evalSegCfg .mD (1 :: 2 :: L) R) [target_tm]⊢⁺ evalSegCfg .mD L (.L3b :: .L2 :: R)
step_mD_1_succ3
    (k : ℕ) (L : List ℕ) (R : List TokR) : (evalSegCfg .mD (1 :: (k + 3) :: L) R) [target_tm]⊢⁺ evalSegCfg .mCR (0 :: 0 :: k :: L) (.L2 :: R)
step_mD_succ2
    (k : ℕ) (L : List ℕ) (R : List TokR) : (evalSegCfg .mD ((k + 2) :: L) R) [target_tm]⊢⁺ evalSegCfg .mAR (k :: L) (.L2 :: R)
step_mAR_nil
    (R : List TokR) : (evalSegCfg .mAR [] R) [target_tm]⊢⁺ evalSegCfg .mAL [2] R
step_mAR_0
    (L : List ℕ) (R : List TokR) : (evalSegCfg .mAR (0 :: L) R) [target_tm]⊢⁺ evalSegCfg .mCR L R
step_mAR_1
    (L : List ℕ) (R : List TokR) : (evalSegCfg .mAR (1 :: L) R) [target_tm]⊢⁺ evalSegCfg .mD L (.L2 :: R)
step_mAR_succ2
    (k : ℕ) (L : List ℕ) (R : List TokR) : (evalSegCfg .mAR ((k + 2) :: L) R) [target_tm]⊢⁺ evalSegCfg .mAL (2 :: k :: L) R
step_mCR_nil
    (R : List TokR) : (evalSegCfg .mCR [] R) [target_tm]⊢⁺ evalSegCfg .mAR [] (.L2 :: R)
step_mCR_0
    (L : List ℕ) (R : List TokR) : (evalSegCfg .mCR (0 :: L) R) [target_tm]⊢⁺ evalSegCfg .mBR L R
step_mCR_succ
    (k : ℕ) (L : List ℕ) (R : List TokR) : (evalSegCfg .mCR ((k + 1) :: L) R) [target_tm]⊢⁺ evalSegCfg .mAR (k :: L) (.L2 :: R)
step_mBR_nil
    (R : List TokR) : (evalSegCfg .mBR [] R) [target_tm]⊢⁺ evalSegCfg .mAR [2] R
step_mBR_0
    (L : List ℕ) (R : List TokR) : (evalSegCfg .mBR (0 :: L) R) [target_tm]⊢⁺ evalSegCfg .mD L (.L3 :: R)
step_mBR_succ
    (k : ℕ) (L : List ℕ) (R : List TokR) : (evalSegCfg .mBR ((k + 1) :: L) R) [target_tm]⊢⁺ evalSegCfg .mAR (2 :: k :: L) R
step_mAL_nil
    (L : List ℕ) : (evalSegCfg .mAL L []) [target_tm]⊢⁺ evalSegCfg .mAR (1 :: L) []
step_mAL_L2
    (L : List ℕ) (R : List TokR) : (evalSegCfg .mAL L (.L2 :: R)) [target_tm]⊢⁺ evalSegCfg .mCL (0 :: L) R
step_mAL_L3
    (L : List ℕ) (R : List TokR) : (evalSegCfg .mAL L (.L3 :: R)) [target_tm]⊢⁺ evalSegCfg .mCL (1 :: L) R
step_mAL_L3b
    (L : List ℕ) (R : List TokR) : (evalSegCfg .mAL L (.L3b :: R)) [target_tm]⊢⁺ evalSegCfg .mAL (2 :: L) R
stepAL_sound
    (L : List ℕ) (R : List TokR) : (evalSegCfg .mAL L R) [target_tm]⊢⁺ evalCfg (stepAL L R)
step_mCL_nil_nil
    (evalSegCfg .mCL [] []) [target_tm]⊢⁺ evalSegCfg .mAR [] []
step_mCL_nil_L2
    (R : List TokR) : (evalSegCfg .mCL [] (.L2 :: R)) [target_tm]⊢⁺ evalSegCfg .mAL [] R
step_mCL_nil_L3
    (R : List TokR) : (evalSegCfg .mCL [] (.L3 :: R)) [target_tm]⊢⁺ evalSegCfg .mAR [] R
step_mCL_nil_L3b
    (R : List TokR) : (evalSegCfg .mCL [] (.L3b :: R)) [target_tm]⊢⁺ evalSegCfg .mBR [] R
step_mD_1_0_halts
    (L' : List ℕ) (R : List TokR) : ∃ cfg_h, ((evalSegCfg .mD (1 :: 0 :: L') R) [target_tm]⊢⁺ cfg_h) ∧ (step target_tm cfg_h).isNone
segmented_step_sound
    (m : SegMode) (L : List ℕ) (R : List TokR) (m' : SegMode) (L' : List ℕ) (R' : List TokR) (h : stepMacro m L R = some (m', L', R')) : (evalSegCfg m L R) [target_tm]⊢⁺ evalSegCfg m' L' R'
step_mD_1_1_0_cons
    (k : ℕ) (L : List ℕ) (R : List TokR) : (evalSegCfg .mD (1 :: 1 :: 0 :: k :: L) R) [target_tm]⊢⁺ evalSegCfg .mCR ((k + 2) :: L) (.L2 :: R)
step_mCL_cons_nil
    (k : ℕ) (L : List ℕ) : (evalSegCfg .mCL (k :: L) []) [target_tm]⊢⁺ evalSegCfg .mAR ((k + 2) :: L) []
step_mCL_cons_L2
    (k : ℕ) (L : List ℕ) (R : List TokR) : (evalSegCfg .mCL (k :: L) (.L2 :: R)) [target_tm]⊢⁺ evalSegCfg .mAL ((k + 3) :: L) R
step_mCL_cons_L3
    (k : ℕ) (L : List ℕ) (R : List TokR) : (evalSegCfg .mCL (k :: L) (.L3 :: R)) [target_tm]⊢⁺ evalSegCfg .mAR ((k + 3) :: L) R
step_mCL_cons_L3b
    (k : ℕ) (L : List ℕ) (R : List TokR) : (evalSegCfg .mCL (k :: L) (.L3b :: R)) [target_tm]⊢⁺ evalSegCfg .mBR ((k + 1) :: L) R
segmented_system_closed
    (s : SegState) (_ : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `1 1 C> 0` | 2 | 1 of 2 cells wrong, 25,224 times | `step_mD_1_0_halts` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "F05 twin windows: ten pairs": already in our reduction. Already used: `lean/Twin.lean` of each pair counts a 1 left of D as a halt of both machines. The board's condition was written more strictly than the proof needs: a 1 left of D does not have to be excluded. The board text is corrected.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Skelet 1-like Class 1.
- Newer tracker: Near copy of a proved machine or a Skelet #1 sibling: one table entry differs, and it stops firing after about 1e8 steps.
- Tracker: simulated to: 1.0e17 steps

## Used here

- DeepMind's step map ran here for 16,641,818,624 macro steps (900 seconds, 7 December), no halt (`holdouts/dm_stepmaps_deep.json`).
- DeepMind's map ran here for 83,886,079 macro steps (5 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^200.3 steps (trusted).
