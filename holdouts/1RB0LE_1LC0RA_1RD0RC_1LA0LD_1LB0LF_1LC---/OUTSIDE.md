# What others know about 1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LCHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LCHHH.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape.
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
reach_finishDRight
    (L_c R_d : List ℕ) (hL0 : (popBitZ L_c).1 = 0) : ((1 >> encZs L_c) {{3}}> (encZs R_d)) [target_tm]⊢⁺ evalCfg (finishDRight L_c R_d)
reach_runCRight
    (L_c R_after_1 : List ℕ) (hR : (popBitZ R_after_1).1 = 1 → (popBitZ (popBitZ R_after_1).2).1 = 0) : ((encZs L_c) {{2}}> (1 >> encZs R_after_1)) [target_tm]⊢⁺ evalCfg (runCRight L_c R_after_1)
step_AR_sound
    (k : ℕ) (Ls Rs : List ℕ) (hv : ValidSeg (.mAR, k, Ls, Rs)) : ValidSeg (stepAR Ls Rs) ∧ ((evalCfg (.mAR, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepAR Ls Rs))
step_BR_sound
    (k : ℕ) (Ls Rs : List ℕ) (hv : ValidSeg (.mBR, k, Ls, Rs)) : ValidSeg (stepBR Ls Rs) ∧ ((evalCfg (.mBR, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepBR Ls Rs))
reach_DL_sweep
    (Z : List ℕ) (r : ℕ) (Rtail : List ℕ) : ((encZs Z) <{{3}} (encZs ((r + 1) :: Rtail))) [target_tm]⊢⁺ evalCfg (stepDLoop Z r Rtail)
step_DL_sound
    (k : ℕ) (Ls Rs : List ℕ) (s' : SegState) (hv : ValidSeg (.mDL, k, Ls, Rs)) (h : stepDL k Ls Rs = some s') : ValidSeg s' ∧ ((evalCfg (.mDL, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg s')
step_DL_halts
    (k : ℕ) (Ls Rs : List ℕ) (hv : ValidSeg (.mDL, k, Ls, Rs)) (h : stepDL k Ls Rs = none) : ∃ cfg', ((evalCfg (.mDL, k, Ls, Rs)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
step_EL0_sound
    (k : ℕ) (Ls Rs : List ℕ) (s' : SegState) (hv : ValidSeg (.mEL0, k, Ls, Rs)) (h : stepEL0 k Ls Rs = some s') : ValidSeg s' ∧ ((evalCfg (.mEL0, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg s')
step_EL0_halts
    (k : ℕ) (Ls Rs : List ℕ) (hv : ValidSeg (.mEL0, k, Ls, Rs)) (h : stepEL0 k Ls Rs = none) : ∃ cfg', ((evalCfg (.mEL0, k, Ls, Rs)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
step_EL1_sound
    (k : ℕ) (Ls Rs : List ℕ) (s' : SegState) (hv : ValidSeg (.mEL1, k, Ls, Rs)) (h : stepEL1 Ls Rs = some s') : ValidSeg s' ∧ ((evalCfg (.mEL1, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg s')
step_EL1_halts
    (k : ℕ) (Ls Rs : List ℕ) (hv : ValidSeg (.mEL1, k, Ls, Rs)) (h : stepEL1 Ls Rs = none) : ∃ cfg', ((evalCfg (.mEL1, k, Ls, Rs)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
reach_EL2
    (Ls Rs : List ℕ) (hL1 : (popBitZ Ls).1 = 0) (hL2 : (popBitZ (popBitZ Ls).2).1 = 0) (hR0 : (popBitZ Rs).1 = 0) : ((evalCfg (.mEL2, 0, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepEL2 Ls Rs))
step_EL2_sound
    (k : ℕ) (Ls Rs : List ℕ) (hv : ValidSeg (.mEL2, k, Ls, Rs)) : ValidSeg (stepEL2 Ls Rs) ∧ ((evalCfg (.mEL2, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepEL2 Ls Rs))
segmented_step_sound
    (s s' : SegState) (hv : ValidSeg s) (h : stepMacro s = some s') : ValidSeg s' ∧ ((evalCfg s) [target_tm]⊢⁺ evalCfg s')
segmented_system_closed
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `1 E> 1` | 1 | 1 of 1 cells wrong, 159,143 times | `step_EL0_halts`, `step_EL1_halts` |
| `1 1 1 0 D> 1` | 4 | 1 of 4 cells wrong, 2,911,047 times | `step_DL_halts` |
| `1 1 1 0 1 D> 1` | 5 | 1 of 5 cells wrong, 2,911,047 times | `step_DL_halts` |
| `1 1 1 0 0 0 E> 1` | 8 | 2 of 6 cells wrong, 46,704 times | `step_EL0_halts`, `step_EL1_halts` |
| `1 1 1 0 0 0 D> 1 0 0 0` | 20 | 1 of 9 cells wrong, 665,989 times | `step_DL_halts` |
| `1 1 1 0 0 D> 0 0 0 0 0` | 19 | 1 of 9 cells wrong, 665,989 times | `step_DL_halts` |
| `1 1 1 0 0 0 1 D> 1 0 0` | 21 | 1 of 9 cells wrong, 665,989 times | `step_DL_halts` |
| `1 1 1 0 0 0 1 0 0 1 D> 1 1 0 0` | 28 | 3 of 13 cells wrong, 651,521 times | `step_DL_halts` |

2 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "Every fork is safe": already in our reduction. Their shapes are the last steps before a halt. Our `halt_needs_fork` and `halt_needs_word` name a necessary shape further back.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/CTLv1.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/CTLv1.v): the same table started in another state.
- [verify/Eqv_v2.v, line 9750](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L9750): proved to halt together with `1RB0RA_1LC0LB_1RE0LD_1LE0LF_1LA0RC_1LA---`

## Wiki and community tracker

- Tracker class: Unknown.
- Newer tracker: Chaotic texture or irregular lists on both sides.
- Tracker: simulated to: 1.4e13 steps

## Used here

- DeepMind's step map ran here for 3,075,080,192 macro steps (300 seconds, 7 December), no halt (`holdouts/dm_stepmaps_deep.json`).
- DeepMind's map ran here for 32,505,855 macro steps (5 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^10.1 steps (trusted).
