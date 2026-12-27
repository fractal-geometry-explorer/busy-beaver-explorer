# What others know about 1RB0RA_0RC0LE_0LD1RA_1LB0RF_0LD1LC_1RD---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RA_0RC0LE_0LD1RA_1LB0RF_0LD1LC_1RDHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0RA_0RC0LE_0LD1RA_1LB0RF_0LD1LC_1RDHHH.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^75.0 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
raw_A_0
    (Lb Rb : zB) : (Lb {{0}}> (0 >> Rb)) [target_tm]⊢⁺ ((1 >> Lb) {{1}}> Rb)
raw_A_1
    (Lb Rb : zB) : (Lb {{0}}> (1 >> Rb)) [target_tm]⊢⁺ ((0 >> Lb) {{0}}> Rb)
raw_B_0
    (Lb Rb : zB) : (Lb {{1}}> (0 >> Rb)) [target_tm]⊢⁺ ((0 >> Lb) {{2}}> Rb)
raw_B_1_L0
    (Lb Rb : zB) : ((0 >> Lb) {{1}}> (1 >> Rb)) [target_tm]⊢⁺ (Lb {{4}}> (0 >> 0 >> Rb))
raw_B_1_L1
    (Lb Rb : zB) : ((1 >> Lb) {{1}}> (1 >> Rb)) [target_tm]⊢⁺ (Lb {{4}}> (1 >> 0 >> Rb))
raw_C_0_L0
    (Lb Rb : zB) : ((0 >> Lb) {{2}}> (0 >> Rb)) [target_tm]⊢⁺ (Lb {{3}}> (0 >> 0 >> Rb))
raw_C_0_L1
    (Lb Rb : zB) : ((1 >> Lb) {{2}}> (0 >> Rb)) [target_tm]⊢⁺ (Lb {{3}}> (1 >> 0 >> Rb))
raw_C_1
    (Lb Rb : zB) : (Lb {{2}}> (1 >> Rb)) [target_tm]⊢⁺ ((1 >> Lb) {{0}}> Rb)
raw_D_0_L0
    (Lb Rb : zB) : ((0 >> Lb) {{3}}> (0 >> Rb)) [target_tm]⊢⁺ (Lb {{1}}> (0 >> 1 >> Rb))
raw_D_0_L1
    (Lb Rb : zB) : ((1 >> Lb) {{3}}> (0 >> Rb)) [target_tm]⊢⁺ (Lb {{1}}> (1 >> 1 >> Rb))
raw_D_10
    (Lb Rb : zB) : (Lb {{3}}> (1 >> 0 >> Rb)) [target_tm]⊢⁺ ((1 >> 0 >> Lb) {{3}}> Rb)
raw_D_11_halt
    (Lb Rb : zB) : (Lb {{3}}> (1 >> 1 >> Rb)) [target_tm]⊢⁺ ((0 >> Lb) {{5}}> (1 >> Rb))
raw_E_0_L0
    (Lb Rb : zB) : ((0 >> Lb) {{4}}> (0 >> Rb)) [target_tm]⊢⁺ (Lb {{3}}> (0 >> 0 >> Rb))
raw_E_0_L1
    (Lb Rb : zB) : ((1 >> Lb) {{4}}> (0 >> Rb)) [target_tm]⊢⁺ (Lb {{3}}> (1 >> 0 >> Rb))
raw_E_1_L0
    (Lb Rb : zB) : ((0 >> Lb) {{4}}> (1 >> Rb)) [target_tm]⊢⁺ (Lb {{2}}> (0 >> 1 >> Rb))
raw_E_1_L1
    (Lb Rb : zB) : ((1 >> Lb) {{4}}> (1 >> Rb)) [target_tm]⊢⁺ (Lb {{2}}> (1 >> 1 >> Rb))
reach_A_ones
    (k : ℕ) (Ls Rs : List Bool) (h : lAcc (lRun (rStartA (rState (oneRunsR k Rs))) Ls) = true) : lAcc (lRun (rStartA (rState Rs)) (zeroRunsL k Ls)) = true ∧ ((evalCfg (.mA, k, Ls, Rs)) [target_tm]⊢* evalCfg (.mA, 0, zeroRunsL k Ls, Rs))
reach_A_sweep
    (Rs : List Bool) (Ls : List Bool) (h : lAcc (lRun (rStartA (rState Rs)) Ls) = true) : ValidSeg (stepALoop Ls Rs) ∧ ((evalCfg (.mA, 0, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepALoop Ls Rs))
step_A_sound
    (k : ℕ) (Ls Rs : List Bool) (hv : ValidSeg (.mA, k, Ls, Rs)) : ValidSeg (stepALoop (zeroRunsL k Ls) Rs) ∧ ((evalCfg (.mA, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepALoop (zeroRunsL k Ls) Rs))
segmented_step_sound
    (s s' : SegState) (hv : ValidSeg s) (h : stepMacro s = some s') : ValidSeg s' ∧ ((evalCfg s) [target_tm]⊢⁺ evalCfg s')
stepMacro_none_halts
    (s : SegState) (h : stepMacro s = none) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
segmented_system_closed
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 5010](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L5010): proved to halt together with `1RB---_1LC0RA_0RE0LD_0LB1LE_0LB1RF_1RC0RF`

## Wiki and community tracker

- Tracker class: Unknown.
- Newer tracker: A list of digits between periodic blocks.
- Tracker: simulated to: 2.6e17 steps

## Used here

- DeepMind's step map ran here for 3,874,816,000 macro steps (300 seconds, 7 December), no halt (`holdouts/dm_stepmaps_deep.json`).
- DeepMind's map ran here for 52,428,799 macro steps (5 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^134.5 steps (trusted).
