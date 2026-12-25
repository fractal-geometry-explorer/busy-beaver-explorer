# What others know about 1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LD---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LDHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LDHHH.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^384.0 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalSegCfg .mAR [0] [1]
step_mD_nil
    (R : List ℕ) : (evalSegCfg .mD [] R) [target_tm]⊢⁺ evalSegCfg .mAR [] (1 :: R)
step_mD_0
    (L R : List ℕ) : (evalSegCfg .mD (0 :: L) R) [target_tm]⊢⁺ evalSegCfg .mAL L R
step_mD_1_nil
    (R : List ℕ) : (evalSegCfg .mD [1] R) [target_tm]⊢⁺ evalSegCfg .mER [] (2 :: R)
step_mD_1_succ
    (k : ℕ) (L R : List ℕ) : (evalSegCfg .mD (1 :: (k + 1) :: L) R) [target_tm]⊢⁺ evalSegCfg .mER (k :: L) (2 :: R)
step_mD_succ2
    (k : ℕ) (L R : List ℕ) : (evalSegCfg .mD ((k + 2) :: L) R) [target_tm]⊢⁺ evalSegCfg .mAR (k :: L) (1 :: R)
step_mER_nil
    (R : List ℕ) : (evalSegCfg .mER [] R) [target_tm]⊢⁺ evalSegCfg .mAR [] (0 :: R)
step_mER_0_nil
    (R : List ℕ) : (evalSegCfg .mER [0] R) [target_tm]⊢⁺ evalSegCfg .mER [] (1 :: R)
step_mER_0_succ
    (k : ℕ) (L R : List ℕ) : (evalSegCfg .mER (0 :: (k + 1) :: L) R) [target_tm]⊢⁺ evalSegCfg .mER (k :: L) (1 :: R)
step_mER_succ
    (k : ℕ) (L R : List ℕ) : (evalSegCfg .mER ((k + 1) :: L) R) [target_tm]⊢⁺ evalSegCfg .mAR (k :: L) (0 :: R)
step_mAR_nil
    (R : List ℕ) : (evalSegCfg .mAR [] R) [target_tm]⊢⁺ evalSegCfg .mBR [] R
step_mAR_0
    (L R : List ℕ) : (evalSegCfg .mAR (0 :: L) R) [target_tm]⊢⁺ evalSegCfg .mCR L (0 :: R)
step_mAR_succ
    (k : ℕ) (L R : List ℕ) : (evalSegCfg .mAR ((k + 1) :: L) R) [target_tm]⊢⁺ evalSegCfg .mBR (k :: L) R
step_mCR_nil_nil
    (evalSegCfg .mCR [] []) [target_tm]⊢⁺ evalSegCfg .mAR [] [1]
step_mCR_0
    (L R : List ℕ) : (evalSegCfg .mCR (0 :: L) R) [target_tm]⊢⁺ evalSegCfg .mCL L R
step_mCR_succ_nil
    (k : ℕ) (L : List ℕ) : (evalSegCfg .mCR ((k + 1) :: L) []) [target_tm]⊢⁺ evalSegCfg .mAR (k :: L) [1]
step_mBR_nil
    (R : List ℕ) : (evalSegCfg .mBR [] R) [target_tm]⊢⁺ evalSegCfg .mCL [0] R
step_mBR_0
    (L R : List ℕ) : (evalSegCfg .mBR (0 :: L) R) [target_tm]⊢⁺ evalSegCfg .mD L (1 :: R)
step_mBR_succ
    (k : ℕ) (L R : List ℕ) : (evalSegCfg .mBR ((k + 1) :: L) R) [target_tm]⊢⁺ evalSegCfg .mCL (0 :: k :: L) R
step_mAL_nil
    (L : List ℕ) : (evalSegCfg .mAL L []) [target_tm]⊢⁺ evalSegCfg .mCL (0 :: L) []
step_mAL_0
    (L R : List ℕ) : (evalSegCfg .mAL L (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mCL (0 :: L) R
step_E_oWord
    (m k : ℕ) (L R : List ℕ) : ((ListBlank.cons 0 (zWord k +> encLeft L)) {{1}}> (oWord m +> encRight R)) [target_tm]⊢⁺ evalSegCfg .mCL ((m + k + 1) :: L) R
step_mAL_succ
    (m : ℕ) (L R : List ℕ) : (evalSegCfg .mAL L ((m + 1) :: R)) [target_tm]⊢⁺ evalSegCfg .mCL ((m + 1) :: L) R
step_mCL_nil_nil
    (evalSegCfg .mCL [] []) [target_tm]⊢⁺ evalSegCfg .mAR [] [1]
step_mCL_nil_0_nil
    (evalSegCfg .mCL [] [0]) [target_tm]⊢⁺ evalSegCfg .mAR [] [1]
step_mCL_nil_1
    (R : List ℕ) : (evalSegCfg .mCL [] (1 :: R)) [target_tm]⊢⁺ evalSegCfg .mAL [] R
step_mCL_nil_2
    (R : List ℕ) : (evalSegCfg .mCL [] (2 :: R)) [target_tm]⊢⁺ evalSegCfg .mCR [] (0 :: R)
step_mCL_nil_succ3
    (m : ℕ) (R : List ℕ) : (evalSegCfg .mCL [] ((m + 3) :: R)) [target_tm]⊢⁺ evalSegCfg .mBR [] ((m + 2) :: R)
step_mD_1_0_halts
    (L' R : List ℕ) : ∃ cfg_h, ((evalSegCfg .mD (1 :: 0 :: L') R) [target_tm]⊢⁺ cfg_h) ∧ (step target_tm cfg_h).isNone
step_mER_0_0_halts
    (L' R : List ℕ) : ∃ cfg_h, ((evalSegCfg .mER (0 :: 0 :: L') R) [target_tm]⊢⁺ cfg_h) ∧ (step target_tm cfg_h).isNone
raw_step_sound
    (m : SegMode) (L R : List ℕ) (m' : SegMode) (L' R' : List ℕ) (h : stepMacro m L R = some (m', L', R')) : (evalSegCfg m L R) [target_tm]⊢⁺ evalSegCfg m' L' R'
segmented_step_sound
    (m : SegMode) (L R : List ℕ) (m' : SegMode) (L' R' : List ℕ) (h : stepMacroV m L R = some (m', L', R')) : (evalSegCfg m L R) [target_tm]⊢⁺ evalSegCfg m' L' R'
stepOut_trans
    {cfg₁ cfg₂} (h12 : cfg₁ [target_tm]⊢⁺ cfg₂) (res : ∃ cfg', (cfg₂ [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)) : ∃ cfg', (cfg₁ [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
step_mER_zero_drain
    (Lt R : List ℕ) (hs : ValidSeg (.mER, 0 :: Lt, R)) : ∃ cfg', ((evalSegCfg .mER (0 :: Lt) R) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
step_mCR_nil_cons
    (n : ℕ) (R : List ℕ) : (evalSegCfg .mCR [] (n :: R)) [target_tm]⊢⁺ evalSegCfg .mAR [] ((n + 1) :: R)
step_mCR_succ_cons
    (k n : ℕ) (L R : List ℕ) : (evalSegCfg .mCR ((k + 1) :: L) (n :: R)) [target_tm]⊢⁺ evalSegCfg .mAR (k :: L) ((n + 1) :: R)
step_mCL_cons_nil
    (k : ℕ) (L : List ℕ) : (evalSegCfg .mCL (k :: L) []) [target_tm]⊢⁺ evalSegCfg .mAR ((k + 1) :: L) [1]
step_mCL_cons_0_nil
    (k : ℕ) (L : List ℕ) : (evalSegCfg .mCL (k :: L) [0]) [target_tm]⊢⁺ evalSegCfg .mAR ((k + 1) :: L) [1]
step_mCL_nil_0_cons
    (n : ℕ) (R : List ℕ) : (evalSegCfg .mCL [] (0 :: n :: R)) [target_tm]⊢⁺ evalSegCfg .mAR [] ((n + 1) :: R)
step_mCL_cons_0_cons
    (k n : ℕ) (L R : List ℕ) : (evalSegCfg .mCL (k :: L) (0 :: n :: R)) [target_tm]⊢⁺ evalSegCfg .mAR ((k + 1) :: L) ((n + 1) :: R)
step_mCL_cons_1
    (k : ℕ) (L R : List ℕ) : (evalSegCfg .mCL (k :: L) (1 :: R)) [target_tm]⊢⁺ evalSegCfg .mAL ((k + 2) :: L) R
step_mCL_cons_2
    (k : ℕ) (L R : List ℕ) : (evalSegCfg .mCL (k :: L) (2 :: R)) [target_tm]⊢⁺ evalSegCfg .mCR ((k + 3) :: L) (0 :: R)
step_mCL_cons_succ3
    (k m : ℕ) (L R : List ℕ) : (evalSegCfg .mCL (k :: L) ((m + 3) :: R)) [target_tm]⊢⁺ evalSegCfg .mBR ((k + 1) :: L) ((m + 2) :: R)
segmented_system_closed
    (s : SegState) (hs : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `1 D> 1` | 1 | 1 of 1 cells wrong, 4 times | `step_mER_0_0_halts` |
| `1 1 C> 0` | 2 | 1 of 2 cells wrong, 25,511 times | `step_mD_1_0_halts` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "RoundGood: six start-twin pairs": already in our reduction. The shape is where the machine started in A halts. Our pair theorem already treats it as the halting case; RoundGood is about earlier moments, where the two runs differ.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Skelet 1-like Class 1.
- Newer tracker: Near copy of a proved machine or a Skelet #1 sibling: one table entry differs, and it stops firing after about 1e8 steps.
- Tracker: simulated to: 1.0e17 steps

## Used here

- DeepMind's step map ran here for 16,564,813,824 macro steps (900 seconds, 7 December), no halt (`holdouts/dm_stepmaps_deep.json`).
- DeepMind's map ran here for 83,886,079 macro steps (5 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^242.8 steps (trusted).
- DeepMind states a deeper reach (10^384.0).
