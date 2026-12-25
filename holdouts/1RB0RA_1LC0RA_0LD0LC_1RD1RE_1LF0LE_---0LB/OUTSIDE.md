# What others know about 1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_HHH0LB.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_HHH0LB.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^21.9 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
raw_AR_end
    (Lb : zB) : (Lb {{0}}> (0 >> default)) [target_tm]⊢⁺ ((1 >> Lb) <{{2}} (1 >> default))
raw_AR_r0
    (Lb Rb : zB) : (Lb {{0}}> (0 >> 0 >> Rb)) [target_tm]⊢⁺ ((1 >> Lb) <{{2}} (1 >> Rb))
raw_AR_r1
    (Lb Rb : zB) : (Lb {{0}}> (0 >> 1 >> 0 >> Rb)) [target_tm]⊢⁺ ((0 >> 1 >> Lb) {{0}}> (0 >> Rb))
raw_AR_r2
    (Lb Rb : zB) : (Lb {{0}}> (0 >> 1 >> 1 >> 0 >> Rb)) [target_tm]⊢⁺ ((0 >> 0 >> 1 >> Lb) {{0}}> (0 >> Rb))
raw_AR_r3
    (Lb Rb : zB) : (Lb {{0}}> (0 >> 1 >> 1 >> 1 >> 0 >> Rb)) [target_tm]⊢⁺ ((0 >> 0 >> 0 >> 1 >> Lb) {{0}}> (0 >> Rb))
raw_C_1
    (Lb Rb : zB) : ((1 >> Lb) <{{2}} Rb) [target_tm]⊢⁺ (Lb <{{2}} (0 >> Rb))
raw_E_1
    (Lb Rb : zB) : ((1 >> Lb) <{{4}} Rb) [target_tm]⊢⁺ (Lb <{{4}} (0 >> Rb))
raw_D_0
    (Lb Rb : zB) : (Lb {{3}}> (0 >> Rb)) [target_tm]⊢⁺ ((1 >> Lb) {{3}}> Rb)
raw_CD_l1_to_B
    (Lb Rb : zB) : ((0 >> 1 >> Lb) <{{2}} Rb) [target_tm]⊢⁺ (Lb <{{1}} (0 >> 1 >> Rb))
raw_EL_l1_to_B
    (Lb Rb : zB) : ((0 >> 1 >> Lb) <{{4}} Rb) [target_tm]⊢⁺ (Lb <{{1}} (0 >> 1 >> Rb))
raw_B_1
    (Lb Rb : zB) : ((1 >> Lb) <{{1}} (0 >> Rb)) [target_tm]⊢⁺ ((0 >> Lb) {{0}}> (0 >> Rb))
raw_B_0
    (Lb Rb : zB) : ((0 >> Lb) <{{1}} (0 >> Rb)) [target_tm]⊢⁺ (Lb <{{2}} (1 >> 0 >> Rb))
raw_CD_00_start
    (Lb Rb : zB) : ((0 >> 0 >> Lb) <{{2}} Rb) [target_tm]⊢⁺ ((1 >> Lb) {{3}}> (0 >> Rb))
raw_D_r1
    (Lb Rb : zB) : ((1 >> 1 >> Lb) {{3}}> (1 >> 0 >> Rb)) [target_tm]⊢⁺ ((0 >> 1 >> Lb) {{0}}> (0 >> 1 >> Rb))
raw_D_r2
    (Lb Rb : zB) : (Lb {{3}}> (1 >> 1 >> 0 >> Rb)) [target_tm]⊢⁺ ((1 >> Lb) <{{4}} (0 >> 0 >> Rb))
raw_D_r3
    (Lb Rb : zB) : (Lb {{3}}> (1 >> 1 >> 1 >> 0 >> Rb)) [target_tm]⊢⁺ ((1 >> Lb) <{{4}} (0 >> 1 >> 0 >> Rb))
raw_EL_00_halt
    (Lb Rb : zB) : ((0 >> 0 >> Lb) <{{4}} Rb) [target_tm]⊢⁺ ((0 >> Lb) <{{5}} (1 >> Rb))
reach_C_ones
    (k : ℕ) (Ls : List LTok) (Rs : List RTok) : ((encLT (oneRunsL k Ls)) <{{2}} encRT Rs) [target_tm]⊢* ((encLT Ls) <{{2}} encRT (zeroRunsR k Rs))
reach_E_ones
    (k : ℕ) (Ls : List LTok) (Rs : List RTok) : ((encLT (oneRunsL k Ls)) <{{4}} encRT Rs) [target_tm]⊢* ((encLT Ls) <{{4}} encRT (zeroRunsR k Rs))
reach_D_zeros
    (k : ℕ) (Ls : List LTok) (Rs : List RTok) : ((encLT Ls) {{3}}> encRT (zeroRunsR k Rs)) [target_tm]⊢* ((encLT (oneRunsL k Ls)) {{3}}> encRT Rs)
reach_AR_sweep
    (Rs : List RTok) (Ls : List LTok) (hv : validHub .mAR .k0 (evalL Ls) (evalR Rs) = true) : ValidSeg (stepARLoop Ls Rs) ∧ ((evalCfg (.mAR, 0, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepARLoop Ls Rs))
step_AR_sound
    (k : ℕ) (Ls : List LTok) (Rs : List RTok) (hv : ValidSeg (.mAR, k, Ls, Rs)) : ValidSeg (stepARLoop Ls Rs) ∧ ((evalCfg (.mAR, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepARLoop Ls Rs))
stepL1After_sound
    (kt : ℕ) (Lt : List LTok) (Rs : List RTok) (hv : validL1Pop2 (ksMode kt) (evalL Lt) (evalR Rs) = true) : ValidSeg (stepL1After kt Lt Rs) ∧ (((encLT Lt) <{{1}} (0 >> 1 >> encRT (zeroRunsR kt Rs))) [target_tm]⊢⁺ evalCfg (stepL1After kt Lt Rs))
stepCD00_sound
    (kt : ℕ) (L2 : List LTok) (Rs : List RTok) (hv : validCD00 (ksMode kt) (evalL L2) (evalR Rs) = true) : ValidSeg (stepCD00 kt L2 Rs) ∧ (((0 >> 0 >> encLT L2) <{{2}} encRT (zeroRunsR kt Rs)) [target_tm]⊢⁺ evalCfg (stepCD00 kt L2 Rs))
step_CD_sound
    (k : ℕ) (Ls : List LTok) (Rs : List RTok) (hv : ValidSeg (.mCD, k, Ls, Rs)) : ValidSeg (stepCD k Ls Rs) ∧ ((evalCfg (.mCD, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepCD k Ls Rs))
step_EL_sound
    (k : ℕ) (Ls : List LTok) (Rs : List RTok) (s' : SegState) (hv : ValidSeg (.mEL, k, Ls, Rs)) (h : stepEL k Ls Rs = some s') : ValidSeg s' ∧ ((evalCfg (.mEL, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg s')
step_EL_halts
    (k : ℕ) (Ls : List LTok) (Rs : List RTok) (_ : ValidSeg (.mEL, k, Ls, Rs)) (h : stepEL k Ls Rs = none) : ∃ cfg', ((evalCfg (.mEL, k, Ls, Rs)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
segmented_step_sound
    (s s' : SegState) (hv : ValidSeg s) (h : stepMacro s = some s') : ValidSeg s' ∧ ((evalCfg s) [target_tm]⊢⁺ evalCfg s')
segmented_system_closed
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 E> 0` | 1 | 1 of 1 cells wrong, 29,992,640 times | `step_EL_halts` |
| `0 0 E> 1` | 2 | 1 of 2 cells wrong, 8 times | `step_EL_halts` |
| `0 0 1 E> 1` | 3 | 1 of 3 cells wrong, 8 times | `step_EL_halts` |
| `0 0 1 1 E> 1` | 4 | 1 of 4 cells wrong, 8 times | `step_EL_halts` |
| `0 0 1 1 1 E> 1` | 5 | 1 of 5 cells wrong, 8 times | `step_EL_halts` |
| `0 0 1 1 1 1 E> 1` | 6 | 1 of 6 cells wrong, 8 times | `step_EL_halts` |
| `0 0 1 1 1 1 1 E> 1` | 7 | 1 of 7 cells wrong, 4 times; always the cell 7 to the left | `step_EL_halts` |
| `0 0 1 1 1 1 1 1 E> 1` | 8 | 1 of 8 cells wrong, 2 times; always the cell 1 to the left | `step_EL_halts` |

2 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Unknown.
- Newer tracker: One table: the second is the first mirrored and started in B. Digit rules and a reduction of the halt are proved in Rocq. A list in the real format does halt on the plain table, and the second machine misses the fatal chain by one digit near event 1e10. Long runs are chasing a real halt.
- Tracker: simulated to: 5.2e22 steps

## Used here

- DeepMind's step map ran here for 2,296,971,264 macro steps (300 seconds, 7 December), no halt (`holdouts/dm_stepmaps_deep.json`).
- DeepMind's map ran here for 35,651,583 macro steps (5 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^16.8 steps (trusted).
- Our own model ran deeper, a run that the ledger does not count: 10^6248 returns without a halt (`README.md`, computed; `tools/outside/our_depths.json`).
