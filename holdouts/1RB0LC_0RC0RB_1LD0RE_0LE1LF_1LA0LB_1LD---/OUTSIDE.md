# What others know about 1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LD---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LDHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LDHHH.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^58.6 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalSegCfg .mD [] []
step_mD_nil
    (R : List ℕ) : (evalSegCfg .mD [] R) [target_tm]⊢⁺ evalSegCfg .mAR [] (0 :: R)
step_mD_0
    (L R : List ℕ) : (evalSegCfg .mD (0 :: L) R) [target_tm]⊢⁺ evalSegCfg .mAL L (0 :: R)
step_mD_1_to_F
    (L R : List ℕ) : (evalSegCfg .mD (1 :: L) R) [target_tm]⊢⁺ evalF 1 L (0 :: R)
step_F_nil
    (m : ℕ) (R : List ℕ) : (evalF m [] R) [target_tm]⊢⁺ evalSegCfg .mBR [] ((m + 1) :: R)
step_F_1
    (m : ℕ) (L R : List ℕ) : (evalF m (1 :: L) R) [target_tm]⊢⁺ evalF (m + 2) L R
step_F_2
    (m : ℕ) (L R : List ℕ) : (evalF m (2 :: L) R) [target_tm]⊢⁺ evalSegCfg .mCR L ((m + 1) :: R)
step_F_succ3
    (m k : ℕ) (L R : List ℕ) : (evalF m ((k + 3) :: L) R) [target_tm]⊢⁺ evalSegCfg .mBR (k :: L) ((m + 1) :: R)
stepF_sound
    (m : ℕ) (L R : List ℕ) (m' : SegMode) (L' R' : List ℕ) (h : stepF m L R = some (m', L', R')) : (evalF m L R) [target_tm]⊢⁺ evalSegCfg m' L' R'
stepF_halts
    (m : ℕ) (L R : List ℕ) (h : stepF m L R = none) : ∃ cfg_h, (evalF m L R = cfg_h ∨ ((evalF m L R) [target_tm]⊢⁺ cfg_h)) ∧ (step target_tm cfg_h).isNone
step_mD_1_halts
    (L' R : List ℕ) (h : stepF 1 L' (0 :: R) = none) : ∃ cfg_h, ((evalSegCfg .mD (1 :: L') R) [target_tm]⊢⁺ cfg_h) ∧ (step target_tm cfg_h).isNone
step_mD_succ2
    (k : ℕ) (L R : List ℕ) : (evalSegCfg .mD ((k + 2) :: L) R) [target_tm]⊢⁺ evalSegCfg .mAR (k :: L) (0 :: R)
step_mAR_nil
    (R : List ℕ) : (evalSegCfg .mAR [] R) [target_tm]⊢⁺ evalSegCfg .mBR [] (0 :: R)
step_mAR_0
    (L R : List ℕ) : (evalSegCfg .mAR (0 :: L) R) [target_tm]⊢⁺ evalSegCfg .mCR L (0 :: R)
step_mAR_succ
    (k : ℕ) (L R : List ℕ) : (evalSegCfg .mAR ((k + 1) :: L) R) [target_tm]⊢⁺ evalSegCfg .mBR (k :: L) (0 :: R)
step_mCR_nil_nil
    (evalSegCfg .mCR [] []) [target_tm]⊢⁺ evalSegCfg .mAR [] []
step_mCR_nil_0
    (R : List ℕ) : (evalSegCfg .mCR [] (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mD [] R
step_mCR_nil_succ
    (m : ℕ) (R : List ℕ) : (evalSegCfg .mCR [] ((m + 1) :: R)) [target_tm]⊢⁺ evalSegCfg .mAR [] ((m + 1) :: R)
step_mCR_0_nil
    (L : List ℕ) : (evalSegCfg .mCR (0 :: L) []) [target_tm]⊢⁺ evalSegCfg .mBR L [0]
step_mCR_succ_nil
    (k : ℕ) (L : List ℕ) : (evalSegCfg .mCR ((k + 1) :: L) []) [target_tm]⊢⁺ evalSegCfg .mAR (k :: L) []
step_mCR_succ_0
    (k : ℕ) (L R : List ℕ) : (evalSegCfg .mCR ((k + 1) :: L) (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mD ((k + 2) :: L) R
step_mCR_succ_succ
    (k m : ℕ) (L R : List ℕ) : (evalSegCfg .mCR ((k + 1) :: L) ((m + 1) :: R)) [target_tm]⊢⁺ evalSegCfg .mAR (k :: L) ((m + 1) :: R)
step_mBR_0
    (L R : List ℕ) : (evalSegCfg .mBR (0 :: L) R) [target_tm]⊢⁺ evalSegCfg .mD L R
step_mBR_nil_nil
    (evalSegCfg .mBR [] []) [target_tm]⊢⁺ evalSegCfg .mAR [1] []
step_mBR_nil_0
    (R : List ℕ) : (evalSegCfg .mBR [] (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mAL [2] R
step_mBR_nil_1
    (R : List ℕ) : (evalSegCfg .mBR [] (1 :: R)) [target_tm]⊢⁺ evalSegCfg .mCR [3] R
step_mBR_nil_succ2
    (m : ℕ) (R : List ℕ) : (evalSegCfg .mBR [] ((m + 2) :: R)) [target_tm]⊢⁺ evalSegCfg .mBR [1] ((m + 1) :: R)
step_mBR_succ_nil
    (k : ℕ) (L : List ℕ) : (evalSegCfg .mBR ((k + 1) :: L) []) [target_tm]⊢⁺ evalSegCfg .mAR (1 :: k :: L) []
step_mBR_succ_0
    (k : ℕ) (L R : List ℕ) : (evalSegCfg .mBR ((k + 1) :: L) (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mAL (2 :: k :: L) R
step_mBR_succ_1
    (k : ℕ) (L R : List ℕ) : (evalSegCfg .mBR ((k + 1) :: L) (1 :: R)) [target_tm]⊢⁺ evalSegCfg .mCR (3 :: k :: L) R
step_mBR_succ_succ2
    (k m : ℕ) (L R : List ℕ) : (evalSegCfg .mBR ((k + 1) :: L) ((m + 2) :: R)) [target_tm]⊢⁺ evalSegCfg .mBR (1 :: k :: L) ((m + 1) :: R)
step_mAL_nil
    (L : List ℕ) : (evalSegCfg .mAL L []) [target_tm]⊢⁺ evalSegCfg .mCL (0 :: L) []
step_E_oWord
    (m k : ℕ) (L R : List ℕ) : ((ListBlank.cons 0 (zWord k +> encLeft L)) {{1}}> (oWord m +> encRight R)) [target_tm]⊢⁺ evalSegCfg .mCL ((m + k + 1) :: L) R
step_mAL_succ
    (m : ℕ) (L R : List ℕ) : (evalSegCfg .mAL L (m :: R)) [target_tm]⊢⁺ evalSegCfg .mCL ((m + 1) :: L) R
step_mCL_nil_nil
    (evalSegCfg .mCL [] []) [target_tm]⊢⁺ evalSegCfg .mAR [] []
step_mCL_nil_0
    (R : List ℕ) : (evalSegCfg .mCL [] (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mAL [] R
step_mCL_nil_1
    (R : List ℕ) : (evalSegCfg .mCL [] (1 :: R)) [target_tm]⊢⁺ evalSegCfg .mCR [] R
step_mCL_nil_succ2
    (m : ℕ) (R : List ℕ) : (evalSegCfg .mCL [] ((m + 2) :: R)) [target_tm]⊢⁺ evalSegCfg .mBR [] ((m + 1) :: R)
segmented_step_sound
    (m : SegMode) (L R : List ℕ) (m' : SegMode) (L' R' : List ℕ) (h : stepMacro m L R = some (m', L', R')) : (evalSegCfg m L R) [target_tm]⊢⁺ evalSegCfg m' L' R'
step_mCR_0_cons
    (m : ℕ) (L R : List ℕ) : (evalSegCfg .mCR (0 :: L) (m :: R)) [target_tm]⊢⁺ evalSegCfg .mBR L ((m + 1) :: R)
step_mCL_cons_nil
    (k : ℕ) (L : List ℕ) : (evalSegCfg .mCL (k :: L) []) [target_tm]⊢⁺ evalSegCfg .mAR ((k + 1) :: L) []
step_mCL_cons_0
    (k : ℕ) (L R : List ℕ) : (evalSegCfg .mCL (k :: L) (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mAL ((k + 2) :: L) R
step_mCL_cons_1
    (k : ℕ) (L R : List ℕ) : (evalSegCfg .mCL (k :: L) (1 :: R)) [target_tm]⊢⁺ evalSegCfg .mCR ((k + 3) :: L) R
step_mCL_cons_succ2
    (k m : ℕ) (L R : List ℕ) : (evalSegCfg .mCL (k :: L) ((m + 2) :: R)) [target_tm]⊢⁺ evalSegCfg .mBR ((k + 1) :: L) ((m + 1) :: R)
segmented_system_closed
    (s : SegState) (_ : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `1 1 C> 0` | 2 | 1 of 2 cells wrong, 19,173 times | `step_mD_1_halts` |
| `1 1 0 1 C> 0` | 4 | 1 of 4 cells wrong, 7 times; always the cell 1 to the left | `step_mD_1_halts` |
| `1 1 0 1 0 1 C> 0` | 6 | 2 of 6 cells wrong, 16,004 times | `step_mD_1_halts` |
| `1 1 0 1 0 1 0 1 0 1 C> 0` | 10 | 3 of 10 cells wrong, 15,982 times | `step_mD_1_halts` |

- Not shown to be complete: there may be other ways to halt.
- Against our open condition "F05 twin windows: ten pairs": already in our reduction. Already used: `lean/Twin.lean` of each pair counts a 1 left of D as a halt of both machines. The board's condition was written more strictly than the proof needs: a 1 left of D does not have to be excluded. The board text is corrected.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.

## Wiki and community tracker

- Tracker class: Skelet 1-like Class 1.
- Newer tracker: Near copy of a proved machine or a Skelet #1 sibling: one table entry differs, and it stops firing after about 1e8 steps.
- Tracker: simulated to: 1.0e17 steps

## Used here

- DeepMind's step map ran here for 6,354,239,488 macro steps (300 seconds, 7 December), no halt (`holdouts/dm_stepmaps_deep.json`).
- DeepMind's map ran here for 88,080,383 macro steps (5 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^200.4 steps (trusted).
