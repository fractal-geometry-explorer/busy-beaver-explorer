# What others know about 1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LEHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LEHHH.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^56.4 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
raw_B_1
    (Lb Rb : zB) : (Lb {{1}}> (1 >> Rb)) [target_tm]⊢⁺ ((1 >> Lb) {{1}}> Rb)
raw_B_0_00
    (Lb Rb : zB) : ((0 >> Lb) {{1}}> (0 >> 0 >> Rb)) [target_tm]⊢⁺ (Lb <{{2}} (0 >> 0 >> 1 >> Rb))
raw_B_1_00
    (Lb Rb : zB) : ((1 >> Lb) {{1}}> (0 >> 0 >> Rb)) [target_tm]⊢⁺ (Lb <{{2}} (1 >> 0 >> 1 >> Rb))
raw_B_010
    (Lb Rb : zB) : (Lb {{1}}> (0 >> 1 >> 0 >> Rb)) [target_tm]⊢⁺ ((1 >> 0 >> 1 >> Lb) {{1}}> Rb)
raw_B_011
    (Lb Rb : zB) : (Lb {{1}}> (0 >> 1 >> 1 >> Rb)) [target_tm]⊢⁺ (Lb <{{2}} (1 >> 1 >> 0 >> Rb))
raw_C_000
    (Lb Rb : zB) : ((0 >> 0 >> 0 >> Lb) <{{2}} Rb) [target_tm]⊢⁺ ((1 >> Lb) {{1}}> (1 >> 1 >> Rb))
raw_C_00100
    (Lb Rb : zB) : ((0 >> 0 >> 1 >> 0 >> 0 >> Lb) <{{2}} Rb) [target_tm]⊢⁺ (Lb <{{2}} (0 >> 1 >> 0 >> 1 >> 1 >> Rb))
raw_C_00101
    (Lb Rb : zB) : ((0 >> 0 >> 1 >> 0 >> 1 >> Lb) <{{2}} Rb) [target_tm]⊢⁺ (Lb <{{2}} (1 >> 1 >> 0 >> 1 >> 1 >> Rb))
raw_C_0011_halt
    (Lb Rb : zB) : ((0 >> 0 >> 1 >> 1 >> Lb) <{{2}} Rb) [target_tm]⊢⁺ ((1 >> Lb) <{{5}} (0 >> 1 >> 1 >> Rb))
raw_C_010
    (Lb Rb : zB) : ((0 >> 1 >> 0 >> Lb) <{{2}} Rb) [target_tm]⊢⁺ (Lb <{{2}} (0 >> 0 >> 1 >> Rb))
raw_C_011
    (Lb Rb : zB) : ((0 >> 1 >> 1 >> Lb) <{{2}} Rb) [target_tm]⊢⁺ (Lb <{{2}} (1 >> 0 >> 1 >> Rb))
raw_C_1_0
    (Lb Rb : zB) : ((1 >> Lb) <{{2}} (0 >> Rb)) [target_tm]⊢⁺ ((1 >> 0 >> Lb) {{1}}> Rb)
raw_C_10_1
    (Lb Rb : zB) : ((1 >> 0 >> Lb) <{{2}} (1 >> Rb)) [target_tm]⊢⁺ (Lb <{{2}} (0 >> 1 >> 0 >> Rb))
raw_C_11_1
    (Lb Rb : zB) : ((1 >> 1 >> Lb) <{{2}} (1 >> Rb)) [target_tm]⊢⁺ (Lb <{{2}} (1 >> 1 >> 0 >> Rb))
reach_B_ones
    (k : ℕ) (Ls : List Bool) (Rs : List RTok) (h : lAcc (lRun (rStartB (rState (oneRuns k Rs))) Ls) = true) : lAcc (lRun (rStartB (rState Rs)) (oneRunsL k Ls)) = true ∧ ((evalCfg (.mB, k, Ls, Rs)) [target_tm]⊢* evalCfg (.mB, 0, oneRunsL k Ls, Rs))
reach_B_sweep
    (Rs : List RTok) (Ls : List Bool) (h : lAcc (lRun (rStartB (rState Rs)) Ls) = true) : ValidSeg (stepBLoop Ls Rs) ∧ ((evalCfg (.mB, 0, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepBLoop Ls Rs))
step_B_sound
    (k : ℕ) (Ls : List Bool) (Rs : List RTok) (hv : ValidSeg (.mB, k, Ls, Rs)) : ValidSeg (stepBLoop (oneRunsL k Ls) Rs) ∧ ((evalCfg (.mB, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepBLoop (oneRunsL k Ls) Rs))
step_C_sound
    (k : ℕ) (Ls : List Bool) (Rs : List RTok) (s' : SegState) (hv : ValidSeg (.mC, k, Ls, Rs)) (h : stepC Ls Rs = some s') : ValidSeg s' ∧ ((evalCfg (.mC, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg s')
step_C_halts
    (k : ℕ) (Ls : List Bool) (Rs : List RTok) (hv : ValidSeg (.mC, k, Ls, Rs)) (h : stepC Ls Rs = none) : ∃ cfg', ((evalCfg (.mC, k, Ls, Rs)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
segmented_step_sound
    (s s' : SegState) (hv : ValidSeg s) (h : stepMacro s = some s') : ValidSeg s' ∧ ((evalCfg s) [target_tm]⊢⁺ evalCfg s')
step_C_000_aux
    (l : List Bool) (Rs : List RTok) (ha : lAcc (lRun (lRun (rStartC (rState Rs)) [false, false, false]) l) = true) : ValidSeg (.mB, 2, true :: l, Rs) ∧ (((0 >> 0 >> 0 >> encL l) <{{2}} encR Rs) [target_tm]⊢⁺ evalCfg (.mB, 2, true :: l, Rs))
step_C_00100_aux
    (l : List Bool) (Rs : List RTok) (ha : lAcc (lRun (lRun (rStartC (rState Rs)) [false, false, true, false, false]) l) = true) : ValidSeg (.mC, 0, l, .tB :: .tB :: .tA :: Rs) ∧ (((0 >> 0 >> 1 >> 0 >> 0 >> encL l) <{{2}} encR Rs) [target_tm]⊢⁺ evalCfg (.mC, 0, l, .tB :: .tB :: .tA :: Rs))
step_C_10_A_aux
    (l2 : List Bool) (r : List RTok) (s' : SegState) (ha : lAcc (lRun (lRun (rStartC (rState (.tA :: r))) [true, false]) l2) = true) (h : stepC_10_A l2 r = some s') : ValidSeg s' ∧ (((1 >> 0 >> encL l2) <{{2}} encR (.tA :: r)) [target_tm]⊢⁺ evalCfg s')
segmented_system_closed
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `1 1 0 C> 0` | 3 | 1 of 3 cells wrong, 20,073,350 times; always the cell 1 to the left | `step_C_halts` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 20580](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L20580): proved to halt together with `1LB0RC_1LC0LE_1RD0LF_1RA1RD_0LA1LA_1LE---`

## Wiki and community tracker

- Tracker class: Unknown.
- Newer tracker: Looks like a structured block or counter machine. Not decoded.
- Tracker: simulated to: 6.9e34 steps

## Used here

- DeepMind's step map ran here for 4,106,092,544 macro steps (300 seconds, 7 December), no halt (`holdouts/dm_stepmaps_deep.json`).
- DeepMind's map ran here for 67,108,863 macro steps (5 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^15.0 steps (trusted).
- DeepMind states a deeper reach (10^56.4).
