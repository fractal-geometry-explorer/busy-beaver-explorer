# What others know about 1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RB---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RBHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RBHHH.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^58.6 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalSegCfg .mAR [] []
step_mD_nil
    (L : List ℕ) : (evalSegCfg .mD L []) [target_tm]⊢⁺ evalSegCfg .mAR (0 :: L) []
step_mD_0
    (L R : List ℕ) : (evalSegCfg .mD L (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mAL (0 :: L) R
step_mD_1_to_F
    (L R : List ℕ) : (evalSegCfg .mD L (1 :: R)) [target_tm]⊢⁺ evalF 1 (0 :: L) R
step_F_nil
    (m : ℕ) (L : List ℕ) : (evalF m L []) [target_tm]⊢⁺ evalSegCfg .mBR ((m + 1) :: L) []
step_F_1
    (m : ℕ) (L R : List ℕ) : (evalF m L (1 :: R)) [target_tm]⊢⁺ evalF (m + 2) L R
step_F_2
    (m : ℕ) (L R : List ℕ) : (evalF m L (2 :: R)) [target_tm]⊢⁺ evalSegCfg .mCR ((m + 1) :: L) R
step_F_succ3
    (m k : ℕ) (L R : List ℕ) : (evalF m L ((k + 3) :: R)) [target_tm]⊢⁺ evalSegCfg .mBR ((m + 1) :: L) (k :: R)
stepF_sound
    (m : ℕ) (L R : List ℕ) (m' : SegMode) (L' R' : List ℕ) (h : stepF m L R = some (m', L', R')) : (evalF m L R) [target_tm]⊢⁺ evalSegCfg m' L' R'
stepF_halts
    (m : ℕ) (L R : List ℕ) (h : stepF m L R = none) : ∃ cfg_h, (evalF m L R = cfg_h ∨ ((evalF m L R) [target_tm]⊢⁺ cfg_h)) ∧ (step target_tm cfg_h).isNone
step_mD_1_halts
    (L R' : List ℕ) (h : stepF 1 (0 :: L) R' = none) : ∃ cfg_h, ((evalSegCfg .mD L (1 :: R')) [target_tm]⊢⁺ cfg_h) ∧ (step target_tm cfg_h).isNone
step_mD_succ2
    (k : ℕ) (L R : List ℕ) : (evalSegCfg .mD L ((k + 2) :: R)) [target_tm]⊢⁺ evalSegCfg .mAR (0 :: L) (k :: R)
step_mAR_nil
    (L : List ℕ) : (evalSegCfg .mAR L []) [target_tm]⊢⁺ evalSegCfg .mBR (0 :: L) []
step_mAR_0
    (L R : List ℕ) : (evalSegCfg .mAR L (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mCR (0 :: L) R
step_mAR_succ
    (k : ℕ) (L R : List ℕ) : (evalSegCfg .mAR L ((k + 1) :: R)) [target_tm]⊢⁺ evalSegCfg .mBR (0 :: L) (k :: R)
step_mCR_nil_nil
    (evalSegCfg .mCR [] []) [target_tm]⊢⁺ evalSegCfg .mAR [] []
step_mCR_0_nil
    (L : List ℕ) : (evalSegCfg .mCR (0 :: L) []) [target_tm]⊢⁺ evalSegCfg .mD L []
step_mCR_succ_nil
    (m : ℕ) (L : List ℕ) : (evalSegCfg .mCR ((m + 1) :: L) []) [target_tm]⊢⁺ evalSegCfg .mAR ((m + 1) :: L) []
step_mCR_nil_0
    (R : List ℕ) : (evalSegCfg .mCR [] (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mBR [0] R
step_mCR_nil_succ
    (k : ℕ) (R : List ℕ) : (evalSegCfg .mCR [] ((k + 1) :: R)) [target_tm]⊢⁺ evalSegCfg .mAR [] (k :: R)
step_mCR_0_succ
    (k : ℕ) (L R : List ℕ) : (evalSegCfg .mCR (0 :: L) ((k + 1) :: R)) [target_tm]⊢⁺ evalSegCfg .mD L ((k + 2) :: R)
step_mCR_succ_succ
    (m k : ℕ) (L R : List ℕ) : (evalSegCfg .mCR ((m + 1) :: L) ((k + 1) :: R)) [target_tm]⊢⁺ evalSegCfg .mAR ((m + 1) :: L) (k :: R)
step_mBR_0
    (L R : List ℕ) : (evalSegCfg .mBR L (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mD L R
step_mBR_nil_nil
    (evalSegCfg .mBR [] []) [target_tm]⊢⁺ evalSegCfg .mAR [] [1]
step_mBR_0_nil
    (L : List ℕ) : (evalSegCfg .mBR (0 :: L) []) [target_tm]⊢⁺ evalSegCfg .mAL L [2]
step_mBR_1_nil
    (L : List ℕ) : (evalSegCfg .mBR (1 :: L) []) [target_tm]⊢⁺ evalSegCfg .mCR L [3]
step_mBR_succ2_nil
    (m : ℕ) (L : List ℕ) : (evalSegCfg .mBR ((m + 2) :: L) []) [target_tm]⊢⁺ evalSegCfg .mBR ((m + 1) :: L) [1]
step_mBR_nil_succ
    (k : ℕ) (R : List ℕ) : (evalSegCfg .mBR [] ((k + 1) :: R)) [target_tm]⊢⁺ evalSegCfg .mAR [] (1 :: k :: R)
step_mBR_0_succ
    (k : ℕ) (L R : List ℕ) : (evalSegCfg .mBR (0 :: L) ((k + 1) :: R)) [target_tm]⊢⁺ evalSegCfg .mAL L (2 :: k :: R)
step_mBR_1_succ
    (k : ℕ) (L R : List ℕ) : (evalSegCfg .mBR (1 :: L) ((k + 1) :: R)) [target_tm]⊢⁺ evalSegCfg .mCR L (3 :: k :: R)
step_mBR_succ2_succ
    (m k : ℕ) (L R : List ℕ) : (evalSegCfg .mBR ((m + 2) :: L) ((k + 1) :: R)) [target_tm]⊢⁺ evalSegCfg .mBR ((m + 1) :: L) (1 :: k :: R)
step_mAL_nil
    (R : List ℕ) : (evalSegCfg .mAL [] R) [target_tm]⊢⁺ evalSegCfg .mCL [] (0 :: R)
step_E_oWord
    (m k : ℕ) (L R : List ℕ) : ((oWord m +> encLeft L) <{{4}} (ListBlank.cons 0 (zWord k +> encRight R))) [target_tm]⊢⁺ evalSegCfg .mCL L ((m + k + 1) :: R)
step_mAL_succ
    (m : ℕ) (L R : List ℕ) : (evalSegCfg .mAL (m :: L) R) [target_tm]⊢⁺ evalSegCfg .mCL L ((m + 1) :: R)
step_mCL_nil_nil
    (evalSegCfg .mCL [] []) [target_tm]⊢⁺ evalSegCfg .mAR [] []
step_mCL_0_nil
    (L : List ℕ) : (evalSegCfg .mCL (0 :: L) []) [target_tm]⊢⁺ evalSegCfg .mAL L []
step_mCL_1_nil
    (L : List ℕ) : (evalSegCfg .mCL (1 :: L) []) [target_tm]⊢⁺ evalSegCfg .mCR L []
step_mCL_succ2_nil
    (m : ℕ) (L : List ℕ) : (evalSegCfg .mCL ((m + 2) :: L) []) [target_tm]⊢⁺ evalSegCfg .mBR ((m + 1) :: L) []
segmented_step_sound
    (m : SegMode) (L R : List ℕ) (m' : SegMode) (L' R' : List ℕ) (h : stepMacro m L R = some (m', L', R')) : (evalSegCfg m L R) [target_tm]⊢⁺ evalSegCfg m' L' R'
step_mCR_cons_0
    (m : ℕ) (L R : List ℕ) : (evalSegCfg .mCR (m :: L) (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mBR ((m + 1) :: L) R
step_mCL_nil_cons
    (k : ℕ) (R : List ℕ) : (evalSegCfg .mCL [] (k :: R)) [target_tm]⊢⁺ evalSegCfg .mAR [] ((k + 1) :: R)
step_mCL_0_cons
    (k : ℕ) (L R : List ℕ) : (evalSegCfg .mCL (0 :: L) (k :: R)) [target_tm]⊢⁺ evalSegCfg .mAL L ((k + 2) :: R)
step_mCL_1_cons
    (k : ℕ) (L R : List ℕ) : (evalSegCfg .mCL (1 :: L) (k :: R)) [target_tm]⊢⁺ evalSegCfg .mCR L ((k + 3) :: R)
step_mCL_succ2_cons
    (m k : ℕ) (L R : List ℕ) : (evalSegCfg .mCL ((m + 2) :: L) (k :: R)) [target_tm]⊢⁺ evalSegCfg .mBR ((m + 1) :: L) ((k + 1) :: R)
segmented_system_closed
    (s : SegState) (_ : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 12760](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L12760): proved to halt together with `1RB---_0RC1RA_1RD0RE_1LE0RF_0LF0LE_1RB0LC`

## Wiki and community tracker

- Tracker class: Skelet 1-like Class 1.
- Newer tracker: Near copy of a proved machine or a Skelet #1 sibling: one table entry differs, and it stops firing after about 1e8 steps.
- Tracker: simulated to: 1.0e17 steps

## Used here

- DeepMind's step map ran here for 7,004,422,144 macro steps (300 seconds, 7 December), no halt (`holdouts/dm_stepmaps_deep.json`).
- Deepest run in our ledger: 10^200.1 steps (trusted).
