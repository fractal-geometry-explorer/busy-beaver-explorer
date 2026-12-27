# What others know about 1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LA---_1RA0LC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LAHHH_1RA0LC.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LAHHH_1RA0LC.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^10.9 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
step_mAR_nil
    (L : List ℕ) : (evalSegCfg .mAR L []) [target_tm]⊢⁺ evalSegCfg .mB (1 :: L) []
step_mAR_zero
    (L R1 : List ℕ) : (evalSegCfg .mAR L (0 :: R1)) [target_tm]⊢⁺ evalSegCfg .mFR (1 :: L) R1
step_mAR_succ
    (r : ℕ) (L R1 : List ℕ) : (evalSegCfg .mAR L ((r + 1) :: R1)) [target_tm]⊢⁺ evalSegCfg .mB (1 :: L) (r :: R1)
step_mB_nil
    (L : List ℕ) : (evalSegCfg .mB L []) [target_tm]⊢⁺ evalSegCfg .mCR (1 :: L) []
step_mB_zero
    (L R1 : List ℕ) : (evalSegCfg .mB L (0 :: R1)) [target_tm]⊢⁺ evalSegCfg .mB (0 :: L) R1
step_mB_succ
    (r : ℕ) (L R1 : List ℕ) : (evalSegCfg .mB L ((r + 1) :: R1)) [target_tm]⊢⁺ evalSegCfg .mCR (1 :: L) (r :: R1)
step_mCR_nil
    (L : List ℕ) : (evalSegCfg .mCR L []) [target_tm]⊢⁺ evalSegCfg .mDR (0 :: L) []
step_mCR_zero
    (L R1 : List ℕ) : (evalSegCfg .mCR L (0 :: R1)) [target_tm]⊢⁺ evalSegCfg .mFL L (0 :: R1)
step_mCR_succ
    (r : ℕ) (L R1 : List ℕ) : (evalSegCfg .mCR L ((r + 1) :: R1)) [target_tm]⊢⁺ evalSegCfg .mDR (0 :: L) (r :: R1)
step_mFR_nil
    (L : List ℕ) : (evalSegCfg .mFR L []) [target_tm]⊢⁺ evalSegCfg .mAR (1 :: L) []
step_mFR_zero
    (L R1 : List ℕ) : (evalSegCfg .mFR L (0 :: R1)) [target_tm]⊢⁺ evalSegCfg .mCL L (push0R R1)
step_mFR_succ
    (r : ℕ) (L R1 : List ℕ) : (evalSegCfg .mFR L ((r + 1) :: R1)) [target_tm]⊢⁺ evalSegCfg .mAR (1 :: L) (r :: R1)
step_mAL_nil
    (R : List ℕ) : (evalSegCfg .mAL [] R) [target_tm]⊢⁺ evalSegCfg .mB [1] R
step_mAL_zero
    (L1 R : List ℕ) : (evalSegCfg .mAL (0 :: L1) R) [target_tm]⊢⁺ evalSegCfg .mB (1 :: L1) R
step_mAL_ones
    (m : ℕ) (L1 R : List ℕ) : (evalSegCfg .mAL ((m + 1) :: L1) R) [target_tm]⊢⁺ evalSegCfg .mFR ((m + 1) :: L1) R
step_mCL_nil
    (R : List ℕ) : (evalSegCfg .mCL [] R) [target_tm]⊢⁺ evalSegCfg .mDR [0] R
step_mCL_zero
    (L1 R : List ℕ) : (evalSegCfg .mCL (0 :: L1) R) [target_tm]⊢⁺ evalSegCfg .mDR (0 :: L1) R
step_mFL_nil
    (R : List ℕ) : (evalSegCfg .mFL [] R) [target_tm]⊢⁺ evalSegCfg .mAR [1] R
step_mFL_zero
    (L1 R : List ℕ) : (evalSegCfg .mFL (0 :: L1) R) [target_tm]⊢⁺ evalSegCfg .mAR (1 :: L1) R
step_sweepL
    (m : ℕ) (isF : Bool) (L1 R : List ℕ) : (evalSegCfg (if isF then .mFL else .mCL) ((m + 1) :: L1) R) [target_tm]⊢⁺ evalCfg (sweepL isF m L1 R)
step_mDR_nil_nil
    (evalSegCfg .mDR [] []) [target_tm]⊢⁺ evalSegCfg .mAL [] [00]
step_mDR_zero_nil
    (L1 : List ℕ) : (evalSegCfg .mDR (0 :: L1) []) [target_tm]⊢⁺ evalSegCfg .mAL L1 [00]
step_mDR_nil_succ
    (r : ℕ) (R1 : List ℕ) : (evalSegCfg .mDR [] ((r + 1) :: R1)) [target_tm]⊢⁺ evalSegCfg .mAL [] (0 :: 0 :: r :: R1)
step_mDR_zero_succ
    (r : ℕ) (L1 R1 : List ℕ) : (evalSegCfg .mDR (0 :: L1) ((r + 1) :: R1)) [target_tm]⊢⁺ evalSegCfg .mAL L1 (0 :: 0 :: r :: R1)
step_mDR_L_zero_nil
    (L : List ℕ) : (evalSegCfg .mDR L [0]) [target_tm]⊢⁺ evalSegCfg .mAL (1 :: L) [0]
step_mDR_L_zero_succ
    (r2 : ℕ) (L R2 : List ℕ) : (evalSegCfg .mDR L (0 :: (r2 + 1) :: R2)) [target_tm]⊢⁺ evalSegCfg .mAL (1 :: L) (0 :: r2 :: R2)
step_mDR_ones_nil_halts
    (m : ℕ) (L1 : List ℕ) : ∃ cfg_h, ((evalSegCfg .mDR ((m + 1) :: L1) []) [target_tm]⊢⁺ cfg_h) ∧ (step target_tm cfg_h).isNone
step_mDR_ones_succ_halts
    (m r : ℕ) (L1 R1 : List ℕ) : ∃ cfg_h, ((evalSegCfg .mDR ((m + 1) :: L1) ((r + 1) :: R1)) [target_tm]⊢⁺ cfg_h) ∧ (step target_tm cfg_h).isNone
step_mDR_0_0_halts
    (L R2 : List ℕ) : ∃ cfg_h, ((evalSegCfg .mDR L (0 :: 0 :: R2)) [target_tm]⊢⁺ cfg_h) ∧ (step target_tm cfg_h).isNone
segmented_step_sound
    (m : SegMode) (L R : List ℕ) (m' : SegMode) (L' R' : List ℕ) (h : stepMacro m L R = some (m', L', R')) : (evalSegCfg m L R) [target_tm]⊢⁺ evalSegCfg m' L' R'
stepOut_trans
    {cfg₁ cfg₂} (h12 : cfg₁ [target_tm]⊢⁺ cfg₂) (res : ∃ cfg', (cfg₂ [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)) : ∃ cfg', (cfg₁ [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
step_mB_drain
    (L R : List ℕ) (hs : ValidSeg (.mB, L, R)) : ∃ cfg', ((evalSegCfg .mB L R) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_system_closed
    (s : SegState) (hs : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `D> 1 1` | 1 | 1 of 1 cells wrong, 88 times | `step_mDR_0_0_halts` |
| `1 D> 0` | 1 | 1 of 1 cells wrong, 226,244 times | `step_mDR_ones_nil_halts`, `step_mDR_ones_succ_halts` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 27070](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L27070): proved to halt together with `1RB1LB_1RC---_1LD1LF_1LE0LD_0LA1RF_1LC0RE`

## Other repositories

- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/iso_11_37.py](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/iso_11_37.py)

## Wiki and community tracker

- Tracker class: Cubic Mess.
- Newer tracker: Our experiments suggest the outcome turns on chaotic digits.
- Tracker: simulated to: 4.1e20 steps

## Used here

- DeepMind's step map ran here for 7,476,084,736 macro steps (300 seconds, 7 December), no halt (`holdouts/dm_stepmaps_deep.json`).
- DeepMind's map ran here for 92,274,687 macro steps (5 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^25.7 steps (trusted).
