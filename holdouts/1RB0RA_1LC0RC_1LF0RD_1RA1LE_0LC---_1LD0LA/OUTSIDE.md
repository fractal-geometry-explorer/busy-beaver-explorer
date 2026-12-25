# What others know about 1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LCHHH_1LD0LA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LCHHH_1LD0LA.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^7.4 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
raw_A_1
    (Lb Rb : zB) : (Lb {{0}}> (1 >> Rb)) [target_tm]⊢⁺ ((0 >> Lb) {{0}}> Rb)
raw_A_empty
    (Lb : zB) : (Lb {{0}}> blank) [target_tm]⊢⁺ (Lb <{{2}} (0 >> 1 >> default))
raw_A_01_end
    (Lb : zB) : ((0 >> Lb) {{0}}> (0 >> 1 >> default)) [target_tm]⊢⁺ (Lb <{{2}} (0 >> 1 >> 1 >> 1 >> default))
raw_A_0101
    (Lb Rb : zB) : ((0 >> Lb) {{0}}> (0 >> 1 >> 0 >> 1 >> Rb)) [target_tm]⊢⁺ (Lb <{{2}} (0 >> 1 >> 1 >> 1 >> 1 >> Rb))
raw_A_011_end
    (Lb : zB) : ((0 >> Lb) {{0}}> (0 >> 1 >> 1 >> default)) [target_tm]⊢⁺ (Lb <{{2}} (0 >> 1 >> 1 >> 1 >> 0 >> 1 >> 1 >> 0 >> 1 >> default))
raw_A_01101
    (Lb Rb : zB) : (Lb {{0}}> (0 >> 1 >> 1 >> 0 >> 1 >> Rb)) [target_tm]⊢⁺ ((0 >> 1 >> 0 >> 0 >> 1 >> Lb) {{0}}> Rb)
raw_A_0111
    (Lb Rb : zB) : ((0 >> Lb) {{0}}> (0 >> 1 >> 1 >> 1 >> Rb)) [target_tm]⊢⁺ (Lb <{{2}} (0 >> 1 >> 1 >> 0 >> 1 >> Rb))
raw_C_1
    (Lb Rb : zB) : ((1 >> Lb) <{{2}} (0 >> 1 >> Rb)) [target_tm]⊢⁺ ((0 >> 1 >> 0 >> Lb) {{0}}> Rb)
raw_C_0010
    (Lb Rb : zB) : ((0 >> 0 >> 1 >> 0 >> Lb) <{{2}} Rb) [target_tm]⊢⁺ (Lb <{{2}} (0 >> 1 >> 1 >> 1 >> Rb))
raw_C_0011_halt
    (Lb Rb : zB) : ((0 >> 0 >> 1 >> 1 >> Lb) <{{2}} Rb) [target_tm]⊢⁺ ((1 >> Lb) <{{4}} (1 >> 1 >> 1 >> Rb))
raw_C_010
    (Lb Rb : zB) : ((0 >> 1 >> 0 >> Lb) <{{2}} Rb) [target_tm]⊢⁺ (Lb <{{2}} (0 >> 1 >> 1 >> Rb))
raw_C_011
    (Lb Rb : zB) : ((0 >> 1 >> 1 >> Lb) <{{2}} (0 >> 1 >> Rb)) [target_tm]⊢⁺ (Lb <{{2}} (0 >> 1 >> 1 >> 1 >> 1 >> Rb))
raw_C_000_01
    (Lb : zB) : ((0 >> 0 >> 0 >> Lb) <{{2}} (0 >> 1 >> default)) [target_tm]⊢⁺ ((0 >> 1 >> Lb) <{{2}} (0 >> 1 >> 1 >> 1 >> default))
raw_C_000_01101
    (Lb Rb : zB) : ((0 >> 0 >> 0 >> Lb) <{{2}} (0 >> 1 >> 1 >> 0 >> 1 >> Rb)) [target_tm]⊢⁺ ((0 >> 1 >> 0 >> 0 >> 1 >> 0 >> 0 >> 1 >> Lb) {{0}}> Rb)
raw_C_000_0111
    (Lb Rb : zB) : ((0 >> 0 >> 0 >> Lb) <{{2}} (0 >> 1 >> 1 >> 1 >> Rb)) [target_tm]⊢⁺ ((0 >> 1 >> Lb) <{{2}} (0 >> 1 >> 1 >> 0 >> 1 >> Rb))
reach_A_ones
    (k : ℕ) (Ls Rs : List Bool) (h : dfaAcc (dfaRun (rClassA (oneRuns k Rs)) Ls) = true) : dfaAcc (dfaRun (rClassA Rs) (zeroRuns k Ls)) = true ∧ ((evalCfg (.mA, k, Ls, Rs)) [target_tm]⊢* evalCfg (.mA, 0, zeroRuns k Ls, Rs))
reach_A_sweep
    (Rs : List Bool) (Ls : List Bool) (h : dfaAcc (dfaRun (rClassA Rs) Ls) = true) : ValidSeg (stepALoop Ls Rs) ∧ ((evalCfg (.mA, 0, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepALoop Ls Rs))
step_A_sound
    (k : ℕ) (Ls Rs : List Bool) (hv : ValidSeg (.mA, k, Ls, Rs)) : ValidSeg (stepALoop (zeroRuns k Ls) Rs) ∧ ((evalCfg (.mA, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepALoop (zeroRuns k Ls) Rs))
stepC000_sound
    (l Rs : List Bool) (qs : Q59) (s' : SegState) (hrc : rClassC Rs = some qs) (ha : dfaAcc (dfaRun (dfaRun qs [false, false, false]) l) = true) (h : stepC000 l Rs = some s') : ValidSeg s' ∧ (((0 >> 0 >> 0 >> encL l) <{{2}} encR Rs) [target_tm]⊢⁺ evalCfg s')
step_C_sound
    (k : ℕ) (Ls Rs : List Bool) (s' : SegState) (hv : ValidSeg (.mC, k, Ls, Rs)) (h : stepC Ls Rs = some s') : ValidSeg s' ∧ ((evalCfg (.mC, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg s')
step_C_halts
    (k : ℕ) (Ls Rs : List Bool) (hv : ValidSeg (.mC, k, Ls, Rs)) (h : stepC Ls Rs = none) : ∃ cfg', ((evalCfg (.mC, k, Ls, Rs)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
segmented_step_sound
    (s s' : SegState) (hv : ValidSeg s) (h : stepMacro s = some s') : ValidSeg s' ∧ ((evalCfg s) [target_tm]⊢⁺ evalCfg s')
segmented_system_closed
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

## Wiki and community tracker

- Tracker class: Structural counter + chaotic edge.
- Newer tracker: A structural counter with a chaotic edge. The stream-language proof used on similar machines does not carry over.
- Tracker: simulated to: 1.0e17 steps

## Used here

- DeepMind's step map ran here for 3,105,816,576 macro steps (300 seconds, 7 December), no halt (`holdouts/dm_stepmaps_deep.json`).
- Deepest run in our ledger: 10^18.2 steps (trusted).
