# What others know about 1RB1RA_1LC0RB_1LE0LD_0LB1LD_0RA0LF_---0RE

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RA_1LC0RB_1LE0LD_0LB1LD_0RA0LF_HHH0RE.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RA_1LC0RB_1LE0LD_0LB1LD_0RA0LF_HHH0RE.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^549.1 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `HasSegmentedReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB1RA_1LC0RB_1LE0LD_0LB1LD_0RA0LF_---0RE`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
step_mBR_nil
    (L : List (ℕ × ℕ)) : (evalSegCfg .mBR L []) [target_tm]⊢⁺ evalSegCfg .mCL L [(0, false)]
step_mCL_nil
    (R : List (ℕ × Bool)) : (evalSegCfg .mCL [] R) [target_tm]⊢⁺ evalSegCfg .mAR [] (bumpR R)
step_mCL_0_0
    (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mCL ((0, 0) :: L) R) [target_tm]⊢⁺ evalSegCfg .mDL0 (push0L L) R
step_mCL_0_succ
    (o : ℕ) (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mCL ((0, o + 1) :: L) R) [target_tm]⊢⁺ evalSegCfg .mDL0 ((0, o) :: L) R
step_mCL_1_0_halts
    (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : ∃ cfg_h, ((evalSegCfg .mCL ((1, 0) :: L) R) [target_tm]⊢⁺ cfg_h) ∧ (step target_tm cfg_h).isNone
step_mCL_1_1
    (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mCL ((1, 1) :: L) R) [target_tm]⊢⁺ evalSegCfg .mAR (push0L (push0L (push0L L))) (bumpR R)
step_mCL_1_succ2
    (o : ℕ) (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mCL ((1, o + 2) :: L) R) [target_tm]⊢⁺ evalSegCfg .mAR ((2, o) :: L) (bumpR R)
step_mCL_succ2
    (z o : ℕ) (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mCL ((z + 2, o) :: L) R) [target_tm]⊢⁺ evalSegCfg .mAR ((z + 1, o) :: L) (bumpR R)
step_mDL0_nil
    (R : List (ℕ × Bool)) : (evalSegCfg .mDL0 [] R) [target_tm]⊢⁺ evalSegCfg .mCL [] (push100R R)
step_mDL0_0_0
    (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mDL0 ((0, 0) :: L) R) [target_tm]⊢⁺ evalSegCfg .mDL1 (push0L L) ((0, false) :: R)
step_mDL0_0_succ
    (o : ℕ) (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mDL0 ((0, o + 1) :: L) R) [target_tm]⊢⁺ evalSegCfg .mDL1 ((0, o) :: L) ((0, false) :: R)
step_mDL0_1_0
    (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mDL0 ((1, 0) :: L) R) [target_tm]⊢⁺ evalSegCfg .mCL (push0L (push0L L)) ((0, false) :: R)
step_mDL0_1_succ
    (o : ℕ) (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mDL0 ((1, o + 1) :: L) R) [target_tm]⊢⁺ evalSegCfg .mCL ((1, o) :: L) ((0, false) :: R)
step_mDL0_succ2
    (z o : ℕ) (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mDL0 ((z + 2, o) :: L) R) [target_tm]⊢⁺ evalSegCfg .mCL ((z, o) :: L) (push100R R)
step_mDL1_nil
    (R : List (ℕ × Bool)) : (evalSegCfg .mDL1 [] R) [target_tm]⊢⁺ evalSegCfg .mCL [] ((0, false) :: R)
step_mDL1_0_0
    (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mDL1 ((0, 0) :: L) R) [target_tm]⊢⁺ evalSegCfg .mDL1 (push0L L) (bumpR R)
step_mDL1_0_succ
    (o : ℕ) (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mDL1 ((0, o + 1) :: L) R) [target_tm]⊢⁺ evalSegCfg .mDL1 ((0, o) :: L) (bumpR R)
step_mDL1_sweep
    (o : ℕ) (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mDL1 ((0, o) :: L) R) [target_tm]⊢⁺ evalSegCfg .mDL1 (push0L L) (bumpRN (o + 1) R)
step_mDL1_1_0
    (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mDL1 ((1, 0) :: L) R) [target_tm]⊢⁺ evalSegCfg .mCL (push0L (push0L L)) (bumpR R)
step_mDL1_1_succ
    (o : ℕ) (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mDL1 ((1, o + 1) :: L) R) [target_tm]⊢⁺ evalSegCfg .mCL ((1, o) :: L) (bumpR R)
step_mDL1_succ2
    (z o : ℕ) (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mDL1 ((z + 2, o) :: L) R) [target_tm]⊢⁺ evalSegCfg .mCL ((z, o) :: L) ((0, false) :: R)
step_mAR_0_false
    (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mAR L ((0, false) :: R)) [target_tm]⊢⁺ evalSegCfg .mBR (push1L (push1L L)) R
step_mAR_0_true
    (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mAR L ((0, true) :: R)) [target_tm]⊢⁺ evalSegCfg .mCL (push1L (push1L L)) (bumpR R)
step_mAR_succ
    (d : ℕ) (b : Bool) (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mAR L ((d + 1, b) :: R)) [target_tm]⊢⁺ evalSegCfg .mAR (push1L L) ((d, b) :: R)
step_mAR_sweep_false
    (d : ℕ) (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mAR L ((d, false) :: R)) [target_tm]⊢⁺ evalSegCfg .mBR (push1LN (d + 2) L) R
step_mAR_sweep_true
    (d : ℕ) (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mAR L ((d, true) :: R)) [target_tm]⊢⁺ evalSegCfg .mCL (push1LN (d + 2) L) (bumpR R)
step_mBR_0_false
    (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mBR L ((0, false) :: R)) [target_tm]⊢⁺ evalSegCfg .mCL (push0L L) (bumpR R)
step_mBR_0_true
    (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mBR L ((0, true) :: R)) [target_tm]⊢⁺ evalSegCfg .mCL (push0L L) ((0, false) :: R)
step_mBR_succ
    (d : ℕ) (b : Bool) (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mBR L ((d + 1, b) :: R)) [target_tm]⊢⁺ evalSegCfg .mBR (push0L L) ((d, b) :: R)
step_mBR_sweep_false
    (d : ℕ) (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mBR L ((d, false) :: R)) [target_tm]⊢⁺ evalSegCfg .mCL (push0LN (d + 1) L) (bumpR R)
step_mBR_sweep_true
    (d : ℕ) (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mBR L ((d, true) :: R)) [target_tm]⊢⁺ evalSegCfg .mCL (push0LN (d + 1) L) ((0, false) :: R)
step_mBR_02_peel1
    (Lt : List (ℕ × ℕ)) (R_tail : List (ℕ × Bool)) : (evalSegCfg .mBR ((0, 2) :: Lt) ((0, true) :: R_tail)) [target_tm]⊢⁺ evalSegCfg .mBR ((0, 2) :: (1, 0) :: Lt) R_tail
sweep_mBR_0true
    (Rs : List (ℕ × Bool)) (Lt : List (ℕ × ℕ)) (d_bot : ℕ) : (evalSegCfg .mBR ((0, 2) :: Lt) (fullR ((0, true) :: Rs) d_bot)) [target_tm]⊢⁺ evalSegCfg .mBR ((0, 2) :: (peel0True Rs ((1, 0) :: Lt)).1) (fullR (peel0True Rs ((1, 0) :: Lt)).2 d_bot)
segmented_step_sound
    (m : SegMode) (L : List (ℕ × ℕ)) (Rs : List (ℕ × Bool)) (d_bot : ℕ) (hv : ValidSeg (m, L, Rs, d_bot)) : ∃ cfg', ((evalCfg (m, L, Rs, d_bot)) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_system_closed
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 1 C> 0` | 2 | 1 of 2 cells wrong, 20,259,239 times | `step_mCL_1_0_halts` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Bell-like.
- Newer tracker: A Bell with an escalating refill: a counter that counts down and refills at growing levels.
- Tracker: simulated to: 1.8e17 steps

## Used here

- DeepMind's map ran here for 293,601,279 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^15.2 steps (trusted).
- DeepMind states a deeper reach (10^549.1).
