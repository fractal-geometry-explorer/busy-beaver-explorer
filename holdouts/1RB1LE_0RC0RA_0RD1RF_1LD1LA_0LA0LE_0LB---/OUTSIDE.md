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

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v3.v, line 8559](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L8559): proved to halt together with `1RB1LE_0RC0RA_0RD0RF_1LD1LA_0LA0LE_1RB---`

## Wiki and community tracker

- Tracker class: Spaghetti.
- Newer tracker: Tangled, chaotic tape. No structure that helps a proof yet.
- Tracker: simulated to: 1.9e13 steps

## Used here

- DeepMind's step map ran here for 4,614,455,296 macro steps (300 seconds, 7 December), no halt (`holdouts/dm_stepmaps_deep.json`).
- Deepest run in our ledger: 10^10.0 steps (trusted).
