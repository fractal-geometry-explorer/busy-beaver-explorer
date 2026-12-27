# What others know about 1RB0LA_0RC---_1RD0LE_0LC0RE_1RF0RB_1LA1RD

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LA_0RCHHH_1RD0LE_0LC0RE_1RF0RB_1LA1RD.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LA_0RCHHH_1RD0LE_0LC0RE_1RF0RB_1LA1RD.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^44.0 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
step_B_some
    (pfx : List (Fin 2)) (mC : SegMode) (L : List (ℕ × Sep3)) (hm : ∀ R', evalSegCfg mC L R' = (applyView (.id (0 :: pfx)) (encLeft L)) {{2}}> encRight R') (R : List (ℕ × ℕ)) (m' : SegMode) (L' : List (ℕ × Sep3)) (R' : List (ℕ × ℕ)) (h : stepB mC L R = some (m', L', R')) : ((applyView (.id pfx) (encLeft L)) {{1}}> encRight R) [target_tm]⊢⁺ evalSegCfg m' L' R'
step_AL_nil
    (R : List (ℕ × ℕ)) : (evalSegCfg .mAL [] R) [target_tm]⊢⁺ ((applyView (.id []) (encLeft [(0, .s0)])) {{1}}> encRight R)
step_AL_0_s0
    (L : List (ℕ × Sep3)) (R : List (ℕ × ℕ)) : (evalSegCfg .mAL ((0, .s0) :: L) R) [target_tm]⊢⁺ ((applyView (.id []) (encLeft (bumpL L))) {{1}}> encRight (push0R R))
step_AL_0_s1
    (L : List (ℕ × Sep3)) (R : List (ℕ × ℕ)) : (evalSegCfg .mAL ((0, .s1) :: L) R) [target_tm]⊢⁺ ((applyView (.id []) (encLeft ((0, .s0) :: L))) {{1}}> encRight (push0R R))
step_AL_0_s2
    (L : List (ℕ × Sep3)) (R : List (ℕ × ℕ)) : (evalSegCfg .mAL ((0, .s2) :: L) R) [target_tm]⊢⁺ ((applyView (.id []) (encLeft (push100L L))) {{1}}> encRight (push0R R))
step_AL_succ
    (d : ℕ) (b : Sep3) (L : List (ℕ × Sep3)) (R : List (ℕ × ℕ)) : (evalSegCfg .mAL ((d + 1, b) :: L) R) [target_tm]⊢⁺ evalSegCfg .mAL ((d, b) :: L) (push0R R)
step_AL_sweep_s0
    (d : ℕ) (L : List (ℕ × Sep3)) (R : List (ℕ × ℕ)) : (evalSegCfg .mAL ((d, .s0) :: L) R) [target_tm]⊢⁺ ((applyView (.id []) (encLeft (bumpL L))) {{1}}> encRight (push0RN (d + 1) R))
step_AL_sweep_s1
    (d : ℕ) (L : List (ℕ × Sep3)) (R : List (ℕ × ℕ)) : (evalSegCfg .mAL ((d, .s1) :: L) R) [target_tm]⊢⁺ ((applyView (.id []) (encLeft ((0, .s0) :: L))) {{1}}> encRight (push0RN (d + 1) R))
step_AL_sweep_s2
    (d : ℕ) (L : List (ℕ × Sep3)) (R : List (ℕ × ℕ)) : (evalSegCfg .mAL ((d, .s2) :: L) R) [target_tm]⊢⁺ ((applyView (.id []) (encLeft (push100L L))) {{1}}> encRight (push0RN (d + 1) R))
step_CCommon_some
    (tL : zB) (L₁ L₂ : List (ℕ × Sep3)) (h1 : (1 >> tL) = encLeft L₁) (h10 : (1 >> 0 >> tL) = encLeft L₂) (R : List (ℕ × ℕ)) (m' : SegMode) (L' : List (ℕ × Sep3)) (R' : List (ℕ × ℕ)) (h : stepCCommon L₁ L₂ R = some (m', L', R')) : ((0 >> tL) {{2}}> encRight R) [target_tm]⊢⁺ evalSegCfg m' L' R'
step_CCommon_halts
    (tL : zB) (o : ℕ) (R : List (ℕ × ℕ)) : ∃ cfg', (((0 >> tL) {{2}}> encRight ((1, o + 2) :: R)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
step_FR10_0_1
    (L : List (ℕ × Sep3)) (R : List (ℕ × ℕ)) : (evalSegCfg .mFR10 L ((0, 1) :: R)) [target_tm]⊢⁺ evalSegCfg .mFR10 ((1, .s0) :: L) R
sweep_mFR10_01
    (Rt : List (ℕ × ℕ)) : ∀ (L : List (ℕ × Sep3)), (evalSegCfg .mFR10 L ((0, 1) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mFR10 (peel01 Rt ((1, .s0) :: L)).1 (peel01 Rt ((1, .s0) :: L)).2
step_FR10_0_2
    (L : List (ℕ × Sep3)) (R : List (ℕ × ℕ)) : (evalSegCfg .mFR10 L ((0, 2) :: R)) [target_tm]⊢⁺ ((applyView (.id [00]) (encLeft ((1, .s0) :: L))) {{1}}> encRight (push0R R))
step_FR10_0_succ3_halts
    (L : List (ℕ × Sep3)) (o : ℕ) (R : List (ℕ × ℕ)) : ∃ cfg', ((evalSegCfg .mFR10 L ((0, o + 3) :: R)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
segmented_step_sound
    (m : SegMode) (L : List (ℕ × Sep3)) (R : List (ℕ × ℕ)) (m' : SegMode) (L' : List (ℕ × Sep3)) (R' : List (ℕ × ℕ)) (h : stepMacro m L R = some (m', L', R')) : (evalSegCfg m L R) [target_tm]⊢⁺ evalSegCfg m' L' R'
segmented_system_closed
    (s : SegState) (hV : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `C> 0 1 1 1` | 3 | 1 of 3 cells wrong, 9,608,017 times | `step_CCommon_halts` |
| `F> 1 1 1 1` | 3 | 1 of 3 cells wrong, 2,391,885 times | `step_FR10_0_succ3_halts` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 16890](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L16890): proved to halt together with `1RB0RD_1LC1RF_1RD0LC_0RE---_1RF0LA_0LE0RA`
- [verify/Eqv_v2.v, line 25450](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L25450): proved to halt together with `1RB0LC_0LA0RC_1RD0RF_1LE1RB_1RF0LE_0RA---`

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Tracker: simulated to: 8.6e12 steps

## Used here

- DeepMind's step map ran here for 10,688,462,848 macro steps (900 seconds, 7 December), no halt (`holdouts/dm_stepmaps_deep.json`).
- DeepMind's map ran here for 54,525,951 macro steps (5 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^4,809 steps (trusted).
