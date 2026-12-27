# What others know about 1RB0LF_0LC0RE_0RA1LD_1LB0LD_0RA1RC_1LA---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LF_0LC0RE_0RA1LD_1LB0LD_0RA1RC_1LAHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LF_0LC0RE_0RA1LD_1LB0LD_0RA1RC_1LAHHH.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^51.9 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_step_18
    (blank <{{0}} blank) [target_tm]⊢⁺ ((0 >> 0 >> 1 >> default) <{{3}} (0 >> 1 >> default))
init_step_36
    ((0 >> 0 >> 1 >> default) <{{3}} (0 >> 1 >> default)) [target_tm]⊢⁺ ((0 >> 0 >> 1 >> default) <{{4}} (1 >> 0 >> 1 >> 0 >> 0 >> 1 >> default))
init_step_53
    ((0 >> 0 >> 1 >> default) <{{4}} (1 >> 0 >> 1 >> 0 >> 0 >> 1 >> default)) [target_tm]⊢⁺ evalCfg s₀
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
raw_D_0
    (Lb Rb : zB) : ((0 >> Lb) <{{3}} Rb) [target_tm]⊢⁺ (Lb <{{1}} (1 >> Rb))
raw_D_1
    (Lb Rb : zB) : ((1 >> Lb) <{{3}} Rb) [target_tm]⊢⁺ (Lb <{{3}} (0 >> Rb))
raw_B_0
    (Lb Rb : zB) : ((0 >> Lb) <{{1}} Rb) [target_tm]⊢⁺ (Lb <{{2}} (0 >> Rb))
raw_B_1_R0
    (Lb Rb : zB) : ((1 >> Lb) <{{1}} (0 >> Rb)) [target_tm]⊢⁺ ((0 >> 0 >> Lb) <{{4}} Rb)
raw_B_1_R1
    (Lb Rb : zB) : ((1 >> Lb) <{{1}} (1 >> Rb)) [target_tm]⊢⁺ ((1 >> 0 >> Lb) <{{4}} Rb)
raw_C_0_R0
    (Lb Rb : zB) : ((0 >> Lb) <{{2}} (0 >> Rb)) [target_tm]⊢⁺ ((0 >> 0 >> Lb) <{{0}} Rb)
raw_C_0_R1
    (Lb Rb : zB) : ((0 >> Lb) <{{2}} (1 >> Rb)) [target_tm]⊢⁺ ((1 >> 0 >> Lb) <{{0}} Rb)
raw_C_1
    (Lb Rb : zB) : ((1 >> Lb) <{{2}} Rb) [target_tm]⊢⁺ (Lb <{{3}} (1 >> Rb))
raw_A_0_R0
    (Lb Rb : zB) : ((0 >> Lb) <{{0}} (0 >> Rb)) [target_tm]⊢⁺ ((0 >> 1 >> Lb) <{{1}} Rb)
raw_A_0_R1
    (Lb Rb : zB) : ((0 >> Lb) <{{0}} (1 >> Rb)) [target_tm]⊢⁺ ((1 >> 1 >> Lb) <{{1}} Rb)
raw_A_10
    (Lb Rb : zB) : ((1 >> 0 >> Lb) <{{0}} Rb) [target_tm]⊢⁺ (Lb <{{0}} (1 >> 0 >> Rb))
raw_A_11_halt
    (Lb Rb : zB) : ((1 >> 1 >> Lb) <{{0}} Rb) [target_tm]⊢⁺ ((1 >> Lb) <{{5}} (0 >> Rb))
raw_E_0_R0
    (Lb Rb : zB) : ((0 >> Lb) <{{4}} (0 >> Rb)) [target_tm]⊢⁺ ((0 >> 0 >> Lb) <{{0}} Rb)
raw_E_0_R1
    (Lb Rb : zB) : ((0 >> Lb) <{{4}} (1 >> Rb)) [target_tm]⊢⁺ ((1 >> 0 >> Lb) <{{0}} Rb)
raw_E_1_R0
    (Lb Rb : zB) : ((1 >> Lb) <{{4}} (0 >> Rb)) [target_tm]⊢⁺ ((0 >> 1 >> Lb) <{{2}} Rb)
raw_E_1_R1
    (Lb Rb : zB) : ((1 >> Lb) <{{4}} (1 >> Rb)) [target_tm]⊢⁺ ((1 >> 1 >> Lb) <{{2}} Rb)
reach_D_ones
    (k : ℕ) (Ls Rs : List Bool) (h : rAcc (rRun (lStartD (lState (oneRunsL k Ls))) Rs) = true) : rAcc (rRun (lStartD (lState Ls)) (zeroRunsR k Rs)) = true ∧ ((evalCfg (.mD, k, Ls, Rs)) [target_tm]⊢* evalCfg (.mD, 0, Ls, zeroRunsR k Rs))
reach_D_sweep
    (Ls : List Bool) (Rs : List Bool) (h : rAcc (rRun (lStartD (lState Ls)) Rs) = true) : ValidSeg (stepDLoop Rs Ls) ∧ ((evalCfg (.mD, 0, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepDLoop Rs Ls))
step_D_sound
    (k : ℕ) (Ls Rs : List Bool) (hv : ValidSeg (.mD, k, Ls, Rs)) : ValidSeg (stepDLoop (zeroRunsR k Rs) Ls) ∧ ((evalCfg (.mD, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepDLoop (zeroRunsR k Rs) Ls))
segmented_step_sound
    (s s' : SegState) (hv : ValidSeg s) (h : stepMacro s = some s') : ValidSeg s' ∧ ((evalCfg s) [target_tm]⊢⁺ evalCfg s')
stepMacro_none_halts
    (s : SegState) (h : stepMacro s = none) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
segmented_system_closed
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.

## Wiki and community tracker

- Tracker class: Unknown.
- Newer tracker: A list of digits between periodic blocks.
- Tracker: simulated to: 1.0e17 steps

## Used here

- DeepMind's step map ran here for 3,901,816,832 macro steps (300 seconds, 7 December), no halt (`holdouts/dm_stepmaps_deep.json`).
- DeepMind's map ran here for 50,331,647 macro steps (5 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^135.0 steps (trusted).
