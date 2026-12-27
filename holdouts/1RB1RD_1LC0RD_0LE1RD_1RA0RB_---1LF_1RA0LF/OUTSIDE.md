# What others know about 1RB1RD_1LC0RD_0LE1RD_1RA0RB_---1LF_1RA0LF

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RD_1LC0RD_0LE1RD_1RA0RB_HHH1LF_1RA0LF.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RD_1LC0RD_0LE1RD_1RA0RB_HHH1LF_1RA0LF.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^1,831 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
step_D_nil_false
    (k : ℕ) (Ls : List (ℕ × ℕ)) : (cfgD false k Ls []) [target_tm]⊢⁺ cfgE (k + 2) Ls []
step_D_nil_true
    (k : ℕ) (Ls : List (ℕ × ℕ)) : (cfgD true k Ls []) [target_tm]⊢⁺ cfgE k Ls []
step_D_11_step
    (k : ℕ) (Ls : List (ℕ × ℕ)) (Zs' : List ℕ) (hL : ValidLD k Ls) : (cfgD true k Ls (0 :: Zs')) [target_tm]⊢⁺ cfgD false (push00 k Ls).1 (push00 k Ls).2 Zs'
step_D_01_step
    (k : ℕ) (Ls : List (ℕ × ℕ)) (Zs' : List ℕ) : (cfgD false k Ls (1 :: Zs')) [target_tm]⊢⁺ cfgD false (k + 2) Ls Zs'
step_D_001_step
    (k : ℕ) (Ls : List (ℕ × ℕ)) (Zs' : List ℕ) : (cfgD false k Ls (2 :: Zs')) [target_tm]⊢⁺ cfgD false 0 ((0, k) :: Ls) Zs'
step_D_0001_step
    (k : ℕ) (Ls : List (ℕ × ℕ)) (Zs' : List ℕ) : (cfgD false k Ls (3 :: Zs')) [target_tm]⊢⁺ cfgD false 0 ((1, k) :: Ls) Zs'
step_D_ge4_false
    (d k : ℕ) (Ls : List (ℕ × ℕ)) (Zs' : List ℕ) : (cfgD false k Ls ((d + 4) :: Zs')) [target_tm]⊢⁺ cfgE (k + 2) Ls (d :: Zs')
step_D_ge1_true
    (d k : ℕ) (Ls : List (ℕ × ℕ)) (Zs' : List ℕ) : (cfgD true k Ls ((d + 1) :: Zs')) [target_tm]⊢⁺ cfgE k Ls (d :: Zs')
reach_sweepD_to_E
    (Zs : List ℕ) (p : Bool) (k : ℕ) (Ls : List (ℕ × ℕ)) (hL : ValidLD k Ls) (hZ : ValidZs Zs) : ValidLD (sweepDOut Zs p k Ls).1 (sweepDOut Zs p k Ls).2.1 ∧ ValidZs (1 :: (sweepDOut Zs p k Ls).2.2) ∧ ((cfgD p k Ls Zs) [target_tm]⊢⁺ cfgE (sweepDOut Zs p k Ls).1 (sweepDOut Zs p k Ls).2.1 (sweepDOut Zs p k Ls).2.2)
reach_A_to_E
    (k1 : ℕ) (Ls : List (ℕ × ℕ)) (Zs : List ℕ) (hZ : ValidZs Zs) : ValidLD (stepAToEOut k1 Ls Zs).1 (stepAToEOut k1 Ls Zs).2.1 ∧ ValidZs (1 :: (stepAToEOut k1 Ls Zs).2.2) ∧ ((evalCfg (.mA, k1 + 1, Ls, Zs)) [target_tm]⊢⁺ cfgE (stepAToEOut k1 Ls Zs).1 (stepAToEOut k1 Ls Zs).2.1 (stepAToEOut k1 Ls Zs).2.2)
step_A_sound
    (k : ℕ) (Ls : List (ℕ × ℕ)) (Zs : List ℕ) (s' : SegState) (hv : ValidSeg (.mA, k, Ls, Zs)) (h : stepA k Ls Zs = some s') : ValidSeg s' ∧ ((evalCfg (.mA, k, Ls, Zs)) [target_tm]⊢⁺ evalCfg s')
step_A_halts
    (k : ℕ) (Ls : List (ℕ × ℕ)) (Zs : List ℕ) (hv : ValidSeg (.mA, k, Ls, Zs)) (h : stepA k Ls Zs = none) : ∃ cfg', ((evalCfg (.mA, k, Ls, Zs)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
step_F_turn
    (Ls : List (ℕ × ℕ)) (z : ℕ) (Zs' : List ℕ) : ((encLs Ls) <{{5}} (encZs (z :: Zs'))) [target_tm]⊢⁺ evalCfg (.mA, (popLs Ls).1, (popLs Ls).2, z :: Zs')
step_F_one
    (k : ℕ) (Ls : List (ℕ × ℕ)) (z : ℕ) (Zs' : List ℕ) : ((prependOnes (k + 1) (encLs Ls)) <{{5}} (encZs (z :: Zs'))) [target_tm]⊢⁺ ((prependOnes k (encLs Ls)) <{{5}} (encZs ((z + 1) :: Zs')))
reach_F_sweep
    (k : ℕ) (Ls : List (ℕ × ℕ)) (z : ℕ) (Zs' : List ℕ) : ((prependOnes k (encLs Ls)) <{{5}} (encZs (z :: Zs'))) [target_tm]⊢⁺ evalCfg (.mA, (popLs Ls).1, (popLs Ls).2, (z + k) :: Zs')
step_F_sound
    (k : ℕ) (Ls : List (ℕ × ℕ)) (Zs : List ℕ) (s' : SegState) (hv : ValidSeg (.mF, k, Ls, Zs)) (h : stepF k Ls Zs = some s') : ValidSeg s' ∧ ((evalCfg (.mF, k, Ls, Zs)) [target_tm]⊢⁺ evalCfg s')
step_F_halts
    (k : ℕ) (Ls : List (ℕ × ℕ)) (Zs : List ℕ) (hv : ValidSeg (.mF, k, Ls, Zs)) (h : stepF k Ls Zs = none) : ∃ cfg', ((evalCfg (.mF, k, Ls, Zs)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
segmented_step_sound
    (s s' : SegState) (hv : ValidSeg s) (h : stepMacro s = some s') : ValidSeg s' ∧ ((evalCfg s) [target_tm]⊢⁺ evalCfg s')
segmented_system_closed
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `A> 0 1 1 0` | 5 | 1 of 3 cells wrong, 4,111,002 times; always the cell 1 to the right | `step_A_halts` |
| `A> 0 0 1 1 0` | 8 | 1 of 4 cells wrong, 4,255,625 times; always the cell 2 to the right | `step_A_halts` |
| `A> 1 1 1 1 0` | 6 | 1 of 4 cells wrong, 4,136,191 times | `step_A_halts` |
| `A> 0 1 1 1 1 0` | 7 | 1 of 5 cells wrong, 8,270,624 times; always the cell 2 to the right | `step_A_halts` |
| `A> 1 0 0 1 1 0` | 7 | 1 of 5 cells wrong, 4,174,399 times | `step_A_halts` |
| `A> 0 0 1 1 1 1 0` | 10 | 1 of 6 cells wrong, 2,507 times; always the cell 3 to the right | `step_A_halts` |
| `A> 0 1 0 0 1 1 0` | 8 | 1 of 6 cells wrong, 63,397 times; always the cell 3 to the right | `step_A_halts` |
| `A> 1 0 0 0 1 1 0` | 10 | 1 of 6 cells wrong, 20,242 times | `step_A_halts` |

25 longer shapes from the same statements are left out.

- Not shown to be complete: there may be other ways to halt.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.

## Wiki and community tracker

- Tracker class: Bouncer + Chaotic Edge.
- Newer tracker: A bouncer edge whose counters look Collatz-like, with no exact repeat.
- Tracker: simulated to: 3.9e16 steps

## Used here

- DeepMind's step map ran here for 3,822,714,880 macro steps (300 seconds, 7 December), no halt (`holdouts/dm_stepmaps_deep.json`).
- DeepMind's map ran here for 54,525,951 macro steps (5 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^2,781 steps (trusted).
