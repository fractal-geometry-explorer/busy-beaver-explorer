# What others know about 1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LBHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LBHHH.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape.
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
step_AR_sound
    (k : ℕ) (Ls Rs : List ℕ) (hv : ValidSeg (.mAR, k, Ls, Rs)) : ValidSeg (stepAR Ls Rs) ∧ ((evalCfg (.mAR, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepAR Ls Rs))
step_BR_sound
    (k : ℕ) (Ls Rs : List ℕ) (s' : SegState) (hv : ValidSeg (.mBR, k, Ls, Rs)) (h : stepBRFull Ls Rs = some s') : ValidSeg s' ∧ ((evalCfg (.mBR, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg s')
step_BR_halts
    (k : ℕ) (Ls Rs : List ℕ) (hv : ValidSeg (.mBR, k, Ls, Rs)) (h : stepBRFull Ls Rs = none) : ∃ cfg', ((evalCfg (.mBR, k, Ls, Rs)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
step_DL_sound
    (k : ℕ) (Ls Rs : List ℕ) (hv : ValidSeg (.mDL, k, Ls, Rs)) : ValidSeg (stepDL k Ls Rs) ∧ ((evalCfg (.mDL, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepDL k Ls Rs))
step_AL_sound
    (k : ℕ) (Ls Rs : List ℕ) (hv : ValidSeg (.mAL, k, Ls, Rs)) : ValidSeg (stepAL Ls Rs) ∧ ((evalCfg (.mAL, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepAL Ls Rs))
reach_EL_sweep
    (Ls : List ℕ) (r : ℕ) (Rtail : List ℕ) : ((encZs Ls) <{{4}} (encZs (r :: Rtail))) [target_tm]⊢⁺ evalCfg (stepELoop Ls r Rtail)
step_EL_sound
    (k : ℕ) (Ls Rs : List ℕ) (s' : SegState) (hv : ValidSeg (.mEL, k, Ls, Rs)) (h : stepEL Ls Rs = some s') : ValidSeg s' ∧ ((evalCfg (.mEL, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg s')
step_EL_halts
    (k : ℕ) (Ls Rs : List ℕ) (hv : ValidSeg (.mEL, k, Ls, Rs)) (h : stepEL Ls Rs = none) : ∃ cfg', ((evalCfg (.mEL, k, Ls, Rs)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
segmented_step_sound
    (s s' : SegState) (hv : ValidSeg s) (h : stepMacro s = some s') : ValidSeg s' ∧ ((evalCfg s) [target_tm]⊢⁺ evalCfg s')
segmented_system_closed
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `B> 0 1 1` | 2 | 1 of 2 cells wrong, 12,340,535 times | `step_BR_halts` |
| `0 B> 1 1 1` | 6 | 1 of 3 cells wrong, 18,506,467 times | `step_BR_halts` |
| `0 E> 0 1 1` | 4 | 1 of 3 cells wrong, 18,506,184 times | `step_EL_halts` |
| `B> 1 0 0 1 1` | 4 | 1 of 4 cells wrong, 6,169,724 times | `step_BR_halts` |
| `B> 0 1 0 0 1 1` | 7 | 1 of 5 cells wrong, 2,309,989 times | `step_BR_halts` |
| `0 B> 1 1 0 0 1 1` | 11 | 2 of 6 cells wrong, 4,634 times | `step_BR_halts` |
| `0 0 1 0 0 E> 1 0` | 14 | 1 of 6 cells wrong, 1,685 times | `step_EL_halts` |
| `0 0 1 0 E> 0 0 0` | 13 | 1 of 6 cells wrong, 2,594 times | `step_EL_halts` |

84 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v3.v, line 8559](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L8559): proved to halt together with `1RB1LE_0RC0RA_0RD0RF_1LD1LA_0LA0LE_1RB---`

## Wiki and community tracker

- Tracker class: Spaghetti.
- Newer tracker: Tangled, chaotic tape. No structure that helps a proof yet.
- Tracker: simulated to: 1.9e13 steps

## Used here

- DeepMind's step map ran here for 4,614,455,296 macro steps (300 seconds, 7 December), no halt (`holdouts/dm_stepmaps_deep.json`).
- DeepMind's map ran here for 77,594,623 macro steps (5 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^12.3 steps (trusted).
