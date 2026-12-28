# What others know about 1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RCHHH_1RF0LC.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RCHHH_1RF0LC.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^87,868 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 6 longer or further statements are only in the file.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalSegCfg .mCL ((0, false) :: []) (0 :: [])
stepOut_trans
    {c1 c2 : Cfg (Fin 2) (Fin 6)} (h1 : c1 [target_tm]⊢⁺ c2) (h2 : ∃ cfg', (c2 [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)) : ∃ cfg', (c1 [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
step_mCL_1
    (evalSegCfg .mCL [] []) [target_tm]⊢⁺ evalSegCfg .mAR ((0, false) :: []) []
step_mCL_2
    (rt2 : List ℕ) : (evalSegCfg .mCL [] (0 :: rt2)) [target_tm]⊢⁺ evalSegCfg .mAR ((0, false) :: []) (0 :: rt2)
step_mCL_3
    (r2 : ℕ) (rt2 : List ℕ) : (evalSegCfg .mCL [] ((r2 + 1) :: rt2)) [target_tm]⊢⁺ evalSegCfg .mAR ((0, false) :: []) ((r2 + 1) :: rt2)
step_mCL_4
    (lt1 : List (ℕ × Bool)) (R : List ℕ) : (evalSegCfg .mCL ((0, false) :: lt1) R) [target_tm]⊢⁺ evalSegCfg .mAR lt1 (1 :: R)
step_mCL_5
    (lt1 : List (ℕ × Bool)) (R : List ℕ) : (evalSegCfg .mCL ((0, true) :: lt1) R) [target_tm]⊢⁺ evalSegCfg .mA0R lt1 (1 :: R)
step_mCL_6
    (lt1 : List (ℕ × Bool)) (R : List ℕ) : (evalSegCfg .mCL ((1, false) :: lt1) R) [target_tm]⊢⁺ evalSegCfg .mA0R lt1 (0 :: (0 :: R))
step_mCL_7
    (l2 : ℕ) (lt1 : List (ℕ × Bool)) (R : List ℕ) : (evalSegCfg .mCL (((l2 + 2), false) :: lt1) R) [target_tm]⊢⁺ evalSegCfg .mAR ((l2, false) :: lt1) (0 :: (0 :: R))
step_mCL_8
    (lt1 : List (ℕ × Bool)) (R : List ℕ) : (evalSegCfg .mCL ((1, true) :: lt1) R) [target_tm]⊢⁺ evalSegCfg .mA00R lt1 (0 :: (0 :: R))
step_mCL_9
    (l2 : ℕ) (lt1 : List (ℕ × Bool)) (R : List ℕ) : (evalSegCfg .mCL (((l2 + 2), true) :: lt1) R) [target_tm]⊢⁺ evalSegCfg .mAR ((l2, true) :: lt1) (0 :: (0 :: R))
step_mC0L_10
    (L : List (ℕ × Bool)) : (evalSegCfg .mC0L L []) [target_tm]⊢⁺ evalSegCfg .mAR (bump1L L) []
step_mC0L_11
    (L : List (ℕ × Bool)) (rt1 : List ℕ) : (evalSegCfg .mC0L L (0 :: rt1)) [target_tm]⊢⁺ evalSegCfg .mAR (bump1L L) (0 :: rt1)
step_mC0L_12
    (L : List (ℕ × Bool)) (r1 : ℕ) (rt1 : List ℕ) : (evalSegCfg .mC0L L ((r1 + 1) :: rt1)) [target_tm]⊢⁺ evalSegCfg .mAR (bump1L L) ((r1 + 1) :: rt1)
step_mAR_13
    (L : List (ℕ × Bool)) : (evalSegCfg .mAR L []) [target_tm]⊢⁺ evalSegCfg .mCL (bump1L L) (0 :: [])
step_mAR_14
    (rt1 : List ℕ) : (evalSegCfg .mAR [] (0 :: rt1)) [target_tm]⊢⁺ evalSegCfg .mFR [] (1 :: rt1)
step_mAR_15
    (lt2 : List (ℕ × Bool)) (rt1 : List ℕ) : (evalSegCfg .mAR ((0, false) :: lt2) (0 :: rt1)) [target_tm]⊢⁺ evalSegCfg .mF0R lt2 (0 :: (0 :: rt1))
step_mAR_16
    (lt2 : List (ℕ × Bool)) (rt1 : List ℕ) : (evalSegCfg .mAR ((0, true) :: lt2) (0 :: rt1)) [target_tm]⊢⁺ evalSegCfg .mAR ((0, false) :: lt2) (1 :: rt1)
step_mAR_17
    (l2 : ℕ) (lt2 : List (ℕ × Bool)) (rt1 : List ℕ) : (evalSegCfg .mAR (((l2 + 1), false) :: lt2) (0 :: rt1)) [target_tm]⊢⁺ evalSegCfg .mFR ((l2, false) :: lt2) (0 :: (0 :: rt1))
step_mAR_18
    (l2 : ℕ) (lt2 : List (ℕ × Bool)) (rt1 : List ℕ) : (evalSegCfg .mAR (((l2 + 1), true) :: lt2) (0 :: rt1)) [target_tm]⊢⁺ evalSegCfg .mFR ((l2, true) :: lt2) (0 :: (0 :: rt1))
step_mAR_19
    (L : List (ℕ × Bool)) : (evalSegCfg .mAR L (1 :: [])) [target_tm]⊢⁺ evalSegCfg .mA0R (bump1L (bump1L L)) []
step_mAR_20
    (L : List (ℕ × Bool)) : (evalSegCfg .mAR L (1 :: (0 :: []))) [target_tm]⊢⁺ evalSegCfg .mAR ((0, true) :: (bump1L (bump1L L))) []
step_mAR_21_halt
    (L : List (ℕ × Bool)) (rt4 : List ℕ) : ∃ cfg_h, ((evalSegCfg .mAR L (1 :: (0 :: (0 :: rt4)))) [target_tm]⊢⁺ cfg_h) ∧ (step target_tm cfg_h).isNone
step_mAR_22
    (L : List (ℕ × Bool)) (rt4 : List ℕ) : (evalSegCfg .mAR L (1 :: (0 :: (1 :: rt4)))) [target_tm]⊢⁺ evalSegCfg .mCL ((0, true) :: (bump1L (bump1L L))) rt4
step_mAR_23
    (L : List (ℕ × Bool)) (rt4 : List ℕ) : (evalSegCfg .mAR L (1 :: (0 :: (2 :: rt4)))) [target_tm]⊢⁺ evalSegCfg .mAR ((0, true) :: (bump1L (bump1L L))) (0 :: rt4)
step_mAR_24
    (L : List (ℕ × Bool)) (r6 : ℕ) (rt4 : List ℕ) : (evalSegCfg .mAR L (1 :: (0 :: ((r6 + 3) :: rt4)))) [target_tm]⊢⁺ evalSegCfg .mAR ((0, true) :: (bump1L (bump1L L))) ((r6 + 1) :: rt4)
step_mAR_25
    (L : List (ℕ × Bool)) (rt3 : List ℕ) : (evalSegCfg .mAR L (1 :: (1 :: rt3))) [target_tm]⊢⁺ evalSegCfg .mA0R (bump1L (bump1L L)) (0 :: rt3)
step_mAR_26
    (L : List (ℕ × Bool)) (r4 : ℕ) (rt3 : List ℕ) : (evalSegCfg .mAR L (1 :: ((r4 + 2) :: rt3))) [target_tm]⊢⁺ evalSegCfg .mA0R (bump1L (bump1L L)) ((r4 + 1) :: rt3)
step_mAR_27
    (L : List (ℕ × Bool)) (r2 : ℕ) (rt1 : List ℕ) : (evalSegCfg .mAR L ((r2 + 2) :: rt1)) [target_tm]⊢⁺ evalSegCfg .mCL (bump1L L) (0 :: (r2 :: rt1))
step_mA0R_28
    (L : List (ℕ × Bool)) : (evalSegCfg .mA0R L []) [target_tm]⊢⁺ evalSegCfg .mCL ((0, false) :: L) (0 :: [])
step_mA0R_29
    (L : List (ℕ × Bool)) (rt1 : List ℕ) : (evalSegCfg .mA0R L (0 :: rt1)) [target_tm]⊢⁺ evalSegCfg .mFR L (1 :: rt1)
step_mA0R_30
    (L : List (ℕ × Bool)) : (evalSegCfg .mA0R L (1 :: [])) [target_tm]⊢⁺ evalSegCfg .mA0R ((1, false) :: L) []
step_mA0R_31
    (L : List (ℕ × Bool)) : (evalSegCfg .mA0R L (1 :: (0 :: []))) [target_tm]⊢⁺ evalSegCfg .mAR ((0, true) :: ((1, false) :: L)) []
step_mA0R_32_halt
    (L : List (ℕ × Bool)) (rt4 : List ℕ) : ∃ cfg_h, ((evalSegCfg .mA0R L (1 :: (0 :: (0 :: rt4)))) [target_tm]⊢⁺ cfg_h) ∧ (step target_tm cfg_h).isNone
step_mA0R_33
    (L : List (ℕ × Bool)) (rt4 : List ℕ) : (evalSegCfg .mA0R L (1 :: (0 :: (1 :: rt4)))) [target_tm]⊢⁺ evalSegCfg .mCL ((0, true) :: ((1, false) :: L)) rt4
step_mA0R_34
    (L : List (ℕ × Bool)) (rt4 : List ℕ) : (evalSegCfg .mA0R L (1 :: (0 :: (2 :: rt4)))) [target_tm]⊢⁺ evalSegCfg .mAR ((0, true) :: ((1, false) :: L)) (0 :: rt4)
step_mA0R_35
    (L : List (ℕ × Bool)) (r6 : ℕ) (rt4 : List ℕ) : (evalSegCfg .mA0R L (1 :: (0 :: ((r6 + 3) :: rt4)))) [target_tm]⊢⁺ evalSegCfg .mAR ((0, true) :: ((1, false) :: L)) ((r6 + 1) :: rt4)
step_mA0R_36
    (L : List (ℕ × Bool)) (rt3 : List ℕ) : (evalSegCfg .mA0R L (1 :: (1 :: rt3))) [target_tm]⊢⁺ evalSegCfg .mA0R ((1, false) :: L) (0 :: rt3)
step_mA0R_37
    (L : List (ℕ × Bool)) (r4 : ℕ) (rt3 : List ℕ) : (evalSegCfg .mA0R L (1 :: ((r4 + 2) :: rt3))) [target_tm]⊢⁺ evalSegCfg .mA0R ((1, false) :: L) ((r4 + 1) :: rt3)
step_mA0R_38
    (L : List (ℕ × Bool)) (r2 : ℕ) (rt1 : List ℕ) : (evalSegCfg .mA0R L ((r2 + 2) :: rt1)) [target_tm]⊢⁺ evalSegCfg .mCL ((0, false) :: L) (0 :: (r2 :: rt1))
step_mA00R_39
    (L : List (ℕ × Bool)) : (evalSegCfg .mA00R L []) [target_tm]⊢⁺ evalSegCfg .mCL ((0, true) :: L) (0 :: [])
step_mA00R_40
    (L : List (ℕ × Bool)) (rt1 : List ℕ) : (evalSegCfg .mA00R L (0 :: rt1)) [target_tm]⊢⁺ evalSegCfg .mF0R L (1 :: rt1)
step_mA00R_41
    (L : List (ℕ × Bool)) : (evalSegCfg .mA00R L (1 :: [])) [target_tm]⊢⁺ evalSegCfg .mA0R ((1, true) :: L) []
step_mA00R_42
    (L : List (ℕ × Bool)) : (evalSegCfg .mA00R L (1 :: (0 :: []))) [target_tm]⊢⁺ evalSegCfg .mAR ((0, true) :: ((1, true) :: L)) []
step_mA00R_43_halt
    (L : List (ℕ × Bool)) (rt4 : List ℕ) : ∃ cfg_h, ((evalSegCfg .mA00R L (1 :: (0 :: (0 :: rt4)))) [target_tm]⊢⁺ cfg_h) ∧ (step target_tm cfg_h).isNone
step_mA00R_44
    (L : List (ℕ × Bool)) (rt4 : List ℕ) : (evalSegCfg .mA00R L (1 :: (0 :: (1 :: rt4)))) [target_tm]⊢⁺ evalSegCfg .mCL ((0, true) :: ((1, true) :: L)) rt4
step_mA00R_45
    (L : List (ℕ × Bool)) (rt4 : List ℕ) : (evalSegCfg .mA00R L (1 :: (0 :: (2 :: rt4)))) [target_tm]⊢⁺ evalSegCfg .mAR ((0, true) :: ((1, true) :: L)) (0 :: rt4)
step_mA00R_46
    (L : List (ℕ × Bool)) (r6 : ℕ) (rt4 : List ℕ) : (evalSegCfg .mA00R L (1 :: (0 :: ((r6 + 3) :: rt4)))) [target_tm]⊢⁺ evalSegCfg .mAR ((0, true) :: ((1, true) :: L)) ((r6 + 1) :: rt4)
step_mA00R_47
    (L : List (ℕ × Bool)) (rt3 : List ℕ) : (evalSegCfg .mA00R L (1 :: (1 :: rt3))) [target_tm]⊢⁺ evalSegCfg .mA0R ((1, true) :: L) (0 :: rt3)
step_mA00R_48
    (L : List (ℕ × Bool)) (r4 : ℕ) (rt3 : List ℕ) : (evalSegCfg .mA00R L (1 :: ((r4 + 2) :: rt3))) [target_tm]⊢⁺ evalSegCfg .mA0R ((1, true) :: L) ((r4 + 1) :: rt3)
step_mA00R_49
    (L : List (ℕ × Bool)) (r2 : ℕ) (rt1 : List ℕ) : (evalSegCfg .mA00R L ((r2 + 2) :: rt1)) [target_tm]⊢⁺ evalSegCfg .mCL ((0, true) :: L) (0 :: (r2 :: rt1))
step_mFR_succ_loop
    (z : ℕ) (L : List (ℕ × Bool)) (Rt : List ℕ) : (evalSegCfg .mFR L ((z + 1) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mFR (bump1L L) (z :: Rt)
step_mFR_50
    (L : List (ℕ × Bool)) : (evalSegCfg .mFR L []) [target_tm]⊢⁺ evalSegCfg .mFR (bump1L L) []
step_mFR_51
    (Rt : List ℕ) : (evalSegCfg .mFR [] (0 :: Rt)) [target_tm]⊢⁺ evalSegCfg .mCL [] (push0R Rt)
step_mFR_52
    (lt2 : List (ℕ × Bool)) (Rt : List ℕ) : (evalSegCfg .mFR ((0, false) :: lt2) (0 :: Rt)) [target_tm]⊢⁺ evalSegCfg .mCL ((0, false) :: lt2) (push0R Rt)
step_mFR_53
    (lt2 : List (ℕ × Bool)) (Rt : List ℕ) : (evalSegCfg .mFR ((0, true) :: lt2) (0 :: Rt)) [target_tm]⊢⁺ evalSegCfg .mCL ((0, true) :: lt2) (push0R Rt)
step_mFR_54
    (l2 : ℕ) (lt2 : List (ℕ × Bool)) (Rt : List ℕ) : (evalSegCfg .mFR (((l2 + 1), false) :: lt2) (0 :: Rt)) [target_tm]⊢⁺ evalSegCfg .mCL (((l2 + 1), false) :: lt2) (push0R Rt)
step_mFR_55
    (l2 : ℕ) (lt2 : List (ℕ × Bool)) (Rt : List ℕ) : (evalSegCfg .mFR (((l2 + 1), true) :: lt2) (0 :: Rt)) [target_tm]⊢⁺ evalSegCfg .mCL (((l2 + 1), true) :: lt2) (push0R Rt)
step_mF0R_56
    (L : List (ℕ × Bool)) : (evalSegCfg .mF0R L []) [target_tm]⊢⁺ evalSegCfg .mFR ((0, false) :: L) []
step_mF0R_57
    (L : List (ℕ × Bool)) (rt1 : List ℕ) : (evalSegCfg .mF0R L (0 :: rt1)) [target_tm]⊢⁺ evalSegCfg .mC0L L (push0R rt1)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `A> 0 1 1 1` | 3 | 1 of 3 cells wrong, 33,330,647 times | `step_mAR_21_halt`, `step_mA0R_32_halt` and others |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Other repositories

- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m105](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m105) (5 files name this machine)
- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m73](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m73) (13 files name this machine)

## Wiki and community tracker

- Tracker class: Bell-like.
- Newer tracker: A 3/2 Bell. Every known halt needs a case that real transitions avoid.
- Tracker: simulated to: 2.2e79 steps

## Used here

- DeepMind's map ran here for 24,117,247 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^100,000,000 steps (native).
- We have our own proved map: `lean/Reduction.lean` (state (wall word, N), halts when iff assumes the map never gets stuck).
