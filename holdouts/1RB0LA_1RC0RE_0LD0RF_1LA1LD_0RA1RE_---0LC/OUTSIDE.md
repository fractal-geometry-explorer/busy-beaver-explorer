# What others know about 1RB0LA_1RC0RE_0LD0RF_1LA1LD_0RA1RE_---0LC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LA_1RC0RE_0LD0RF_1LA1LD_0RA1RE_HHH0LC.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LA_1RC0RE_0LD0RF_1LA1LD_0RA1RE_HHH0LC.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^533.9 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `HasSegmentedReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB0LA_1RC0RE_0LD0RF_1LA1LD_0RA1RE_---0LC`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
step_mAL_nil
    (L : List (ℕ × ℕ)) : (evalSegCfg .mAL L []) [target_tm]⊢⁺ evalSegCfg .mBR L [(0, false)]
step_mBR_nil
    (R : List (ℕ × Bool)) : (evalSegCfg .mBR [] R) [target_tm]⊢⁺ evalSegCfg .mDL [] (bumpR R)
step_mBR_0_0
    (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mBR ((0, 0) :: L) R) [target_tm]⊢⁺ evalSegCfg .mER0 (push0L L) R
step_mBR_0_succ
    (o : ℕ) (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mBR ((0, o + 1) :: L) R) [target_tm]⊢⁺ evalSegCfg .mER0 ((0, o) :: L) R
step_mBR_1_0_halts
    (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : ∃ cfg_h, ((evalSegCfg .mBR ((1, 0) :: L) R) [target_tm]⊢⁺ cfg_h) ∧ (step target_tm cfg_h).isNone
step_mBR_1_1
    (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mBR ((1, 1) :: L) R) [target_tm]⊢⁺ evalSegCfg .mDL (push0L (push0L (push0L L))) (bumpR R)
step_mBR_1_succ2
    (o : ℕ) (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mBR ((1, o + 2) :: L) R) [target_tm]⊢⁺ evalSegCfg .mDL ((2, o) :: L) (bumpR R)
step_mBR_succ2
    (z o : ℕ) (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mBR ((z + 2, o) :: L) R) [target_tm]⊢⁺ evalSegCfg .mDL ((z + 1, o) :: L) (bumpR R)
step_mER0_nil
    (R : List (ℕ × Bool)) : (evalSegCfg .mER0 [] R) [target_tm]⊢⁺ evalSegCfg .mBR [] (push100R R)
step_mER0_0_0
    (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mER0 ((0, 0) :: L) R) [target_tm]⊢⁺ evalSegCfg .mER1 (push0L L) ((0, false) :: R)
step_mER0_0_succ
    (o : ℕ) (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mER0 ((0, o + 1) :: L) R) [target_tm]⊢⁺ evalSegCfg .mER1 ((0, o) :: L) ((0, false) :: R)
step_mER0_1_0
    (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mER0 ((1, 0) :: L) R) [target_tm]⊢⁺ evalSegCfg .mBR (push0L (push0L L)) ((0, false) :: R)
step_mER0_1_succ
    (o : ℕ) (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mER0 ((1, o + 1) :: L) R) [target_tm]⊢⁺ evalSegCfg .mBR ((1, o) :: L) ((0, false) :: R)
step_mER0_succ2
    (z o : ℕ) (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mER0 ((z + 2, o) :: L) R) [target_tm]⊢⁺ evalSegCfg .mBR ((z, o) :: L) (push100R R)
step_mER1_nil
    (R : List (ℕ × Bool)) : (evalSegCfg .mER1 [] R) [target_tm]⊢⁺ evalSegCfg .mBR [] ((0, false) :: R)
step_mER1_0_0
    (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mER1 ((0, 0) :: L) R) [target_tm]⊢⁺ evalSegCfg .mER1 (push0L L) (bumpR R)
step_mER1_0_succ
    (o : ℕ) (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mER1 ((0, o + 1) :: L) R) [target_tm]⊢⁺ evalSegCfg .mER1 ((0, o) :: L) (bumpR R)
step_mER1_sweep
    (o : ℕ) (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mER1 ((0, o) :: L) R) [target_tm]⊢⁺ evalSegCfg .mER1 (push0L L) (bumpRN (o + 1) R)
step_mER1_1_0
    (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mER1 ((1, 0) :: L) R) [target_tm]⊢⁺ evalSegCfg .mBR (push0L (push0L L)) (bumpR R)
step_mER1_1_succ
    (o : ℕ) (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mER1 ((1, o + 1) :: L) R) [target_tm]⊢⁺ evalSegCfg .mBR ((1, o) :: L) (bumpR R)
step_mER1_succ2
    (z o : ℕ) (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mER1 ((z + 2, o) :: L) R) [target_tm]⊢⁺ evalSegCfg .mBR ((z, o) :: L) ((0, false) :: R)
step_mDL_0_false
    (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mDL L ((0, false) :: R)) [target_tm]⊢⁺ evalSegCfg .mAL (push1L (push1L L)) R
step_mDL_0_true
    (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mDL L ((0, true) :: R)) [target_tm]⊢⁺ evalSegCfg .mBR (push1L (push1L L)) (bumpR R)
step_mDL_succ
    (d : ℕ) (b : Bool) (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mDL L ((d + 1, b) :: R)) [target_tm]⊢⁺ evalSegCfg .mDL (push1L L) ((d, b) :: R)
step_mDL_sweep_false
    (d : ℕ) (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mDL L ((d, false) :: R)) [target_tm]⊢⁺ evalSegCfg .mAL (push1LN (d + 2) L) R
step_mDL_sweep_true
    (d : ℕ) (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mDL L ((d, true) :: R)) [target_tm]⊢⁺ evalSegCfg .mBR (push1LN (d + 2) L) (bumpR R)
step_mAL_0_false
    (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mAL L ((0, false) :: R)) [target_tm]⊢⁺ evalSegCfg .mBR (push0L L) (bumpR R)
step_mAL_0_true
    (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mAL L ((0, true) :: R)) [target_tm]⊢⁺ evalSegCfg .mBR (push0L L) ((0, false) :: R)
step_mAL_succ
    (d : ℕ) (b : Bool) (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mAL L ((d + 1, b) :: R)) [target_tm]⊢⁺ evalSegCfg .mAL (push0L L) ((d, b) :: R)
step_mAL_sweep_false
    (d : ℕ) (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mAL L ((d, false) :: R)) [target_tm]⊢⁺ evalSegCfg .mBR (push0LN (d + 1) L) (bumpR R)
step_mAL_sweep_true
    (d : ℕ) (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mAL L ((d, true) :: R)) [target_tm]⊢⁺ evalSegCfg .mBR (push0LN (d + 1) L) ((0, false) :: R)
step_mAL_02_peel1
    (Lt : List (ℕ × ℕ)) (R_tail : List (ℕ × Bool)) : (evalSegCfg .mAL ((0, 2) :: Lt) ((0, true) :: R_tail)) [target_tm]⊢⁺ evalSegCfg .mAL ((0, 2) :: (1, 0) :: Lt) R_tail
sweep_mAL_0true
    (Rs : List (ℕ × Bool)) (Lt : List (ℕ × ℕ)) (d_bot : ℕ) : (evalSegCfg .mAL ((0, 2) :: Lt) (fullR ((0, true) :: Rs) d_bot)) [target_tm]⊢⁺ evalSegCfg .mAL ((0, 2) :: (peel0True Rs ((1, 0) :: Lt)).1) (fullR (peel0True Rs ((1, 0) :: Lt)).2 d_bot)
segmented_step_sound
    (m : SegMode) (L : List (ℕ × ℕ)) (Rs : List (ℕ × Bool)) (d_bot : ℕ) (hv : ValidSeg (m, L, Rs, d_bot)) : ∃ cfg', ((evalCfg (m, L, Rs, d_bot)) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_system_closed
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `B> 0 1 0` | 2 | 1 of 2 cells wrong, 21,332,328 times | `step_mBR_1_0_halts` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Bell-like.
- Newer tracker: A Bell with an escalating refill: a counter that counts down and refills at growing levels.
- Tracker: simulated to: 1.0e17 steps

## Used here

- DeepMind's map ran here for 427,819,007 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^10.7 steps (trusted).
- DeepMind states a deeper reach (10^533.9).
