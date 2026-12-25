# What others know about 1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RBHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RBHHH.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^1.2 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
step_AR_sound
    (k : ℕ) (Ls Rs : List ℕ) (hv : ValidSeg (.mAR, k, Ls, Rs)) : ValidSeg (stepAR k Ls Rs) ∧ ((evalCfg (.mAR, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepAR k Ls Rs))
step_BR_sound
    (k : ℕ) (Ls Rs : List ℕ) (hv : ValidSeg (.mBR, k, Ls, Rs)) : ValidSeg (stepBR Ls Rs) ∧ ((evalCfg (.mBR, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepBR Ls Rs))
step_CL_sound
    (k : ℕ) (Ls Rs : List ℕ) (hv : ValidSeg (.mCL, k, Ls, Rs)) : ValidSeg (stepCL Ls Rs) ∧ ((evalCfg (.mCL, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepCL Ls Rs))
step_DL_sound
    (k : ℕ) (Ls Rs : List ℕ) (hv : ValidSeg (.mDL, k, Ls, Rs)) : ValidSeg (stepDL Ls Rs) ∧ ((evalCfg (.mDL, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepDL Ls Rs))
reach_AL_sweep
    (Ls : List ℕ) (Rs : List ℕ) : ((encZs Ls) <{{0}} (encZs Rs)) [target_tm]⊢⁺ evalCfg (stepALoop Ls Rs)
step_AL_sound
    (k : ℕ) (Ls Rs : List ℕ) (hv : ValidSeg (.mAL, k, Ls, Rs)) : ValidSeg (stepALoop Ls Rs) ∧ ((evalCfg (.mAL, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepALoop Ls Rs))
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

- [verify/RWLAccHaltv3.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/RWLAccHaltv3.v): the same table started in another state.

## Wiki and community tracker

- Tracker class: Unknown.
- Tracker note: Simulated to 1.63e14 steps.
- Newer tracker: Another start of this table is proved to halt.
- Tracker: simulated to: 1.1e14 steps

## Used here

- DeepMind's step map ran here for 12,897,222,656 macro steps (900 seconds, 7 December), no halt (`holdouts/dm_stepmaps_deep.json`).
- Deepest run in our ledger: 10^10.8 steps (trusted).
