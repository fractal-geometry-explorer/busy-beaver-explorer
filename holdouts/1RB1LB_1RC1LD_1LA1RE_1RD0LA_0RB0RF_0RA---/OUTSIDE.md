# What others know about 1RB1LB_1RC1LD_1LA1RE_1RD0LA_0RB0RF_0RA---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LB_1RC1LD_1LA1RE_1RD0LA_0RB0RF_0RAHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1LB_1RC1LD_1LA1RE_1RD0LA_0RB0RF_0RAHHH.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^105,153 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 6 longer or further statements are only in the file.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalSegCfg .mBR ((0, false) :: []) []
stepOut_trans
    {c1 c2 : Cfg (Fin 2) (Fin 6)} (h1 : c1 [target_tm]⊢⁺ c2) (h2 : ∃ cfg', (c2 [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)) : ∃ cfg', (c1 [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
step_mBR_1
    (L : List (ℕ × Bool)) : (evalSegCfg .mBR L []) [target_tm]⊢⁺ evalSegCfg .mAL (bump1L L) (0 :: [])
step_mBR_2
    (rt1 : List ℕ) : (evalSegCfg .mBR [] (0 :: rt1)) [target_tm]⊢⁺ evalSegCfg .mDR [] (1 :: rt1)
step_mBR_3
    (lt2 : List (ℕ × Bool)) (rt1 : List ℕ) : (evalSegCfg .mBR ((0, false) :: lt2) (0 :: rt1)) [target_tm]⊢⁺ evalSegCfg .mD0R lt2 (0 :: (0 :: rt1))
step_mBR_4
    (lt2 : List (ℕ × Bool)) (rt1 : List ℕ) : (evalSegCfg .mBR ((0, true) :: lt2) (0 :: rt1)) [target_tm]⊢⁺ evalSegCfg .mBR ((0, false) :: lt2) (1 :: rt1)
step_mBR_5
    (l2 : ℕ) (lt2 : List (ℕ × Bool)) (rt1 : List ℕ) : (evalSegCfg .mBR (((l2 + 1), false) :: lt2) (0 :: rt1)) [target_tm]⊢⁺ evalSegCfg .mDR ((l2, false) :: lt2) (0 :: (0 :: rt1))
step_mBR_6
    (l2 : ℕ) (lt2 : List (ℕ × Bool)) (rt1 : List ℕ) : (evalSegCfg .mBR (((l2 + 1), true) :: lt2) (0 :: rt1)) [target_tm]⊢⁺ evalSegCfg .mDR ((l2, true) :: lt2) (0 :: (0 :: rt1))
step_mBR_7
    (L : List (ℕ × Bool)) : (evalSegCfg .mBR L (1 :: [])) [target_tm]⊢⁺ evalSegCfg .mB0R (bump1L (bump1L L)) []
step_mBR_8
    (L : List (ℕ × Bool)) : (evalSegCfg .mBR L (1 :: (0 :: []))) [target_tm]⊢⁺ evalSegCfg .mBR ((0, true) :: (bump1L (bump1L L))) []
step_mBR_9_halt
    (L : List (ℕ × Bool)) (rt4 : List ℕ) : ∃ cfg_h, ((evalSegCfg .mBR L (1 :: (0 :: (0 :: rt4)))) [target_tm]⊢⁺ cfg_h) ∧ (step target_tm cfg_h).isNone
step_mBR_10
    (L : List (ℕ × Bool)) (rt4 : List ℕ) : (evalSegCfg .mBR L (1 :: (0 :: (1 :: rt4)))) [target_tm]⊢⁺ evalSegCfg .mAL ((0, true) :: (bump1L (bump1L L))) rt4
step_mBR_11
    (L : List (ℕ × Bool)) (rt4 : List ℕ) : (evalSegCfg .mBR L (1 :: (0 :: (2 :: rt4)))) [target_tm]⊢⁺ evalSegCfg .mBR ((0, true) :: (bump1L (bump1L L))) (0 :: rt4)
step_mBR_12
    (L : List (ℕ × Bool)) (r6 : ℕ) (rt4 : List ℕ) : (evalSegCfg .mBR L (1 :: (0 :: ((r6 + 3) :: rt4)))) [target_tm]⊢⁺ evalSegCfg .mBR ((0, true) :: (bump1L (bump1L L))) ((r6 + 1) :: rt4)
step_mBR_13
    (L : List (ℕ × Bool)) (rt3 : List ℕ) : (evalSegCfg .mBR L (1 :: (1 :: rt3))) [target_tm]⊢⁺ evalSegCfg .mB0R (bump1L (bump1L L)) (0 :: rt3)
step_mBR_14
    (L : List (ℕ × Bool)) (r4 : ℕ) (rt3 : List ℕ) : (evalSegCfg .mBR L (1 :: ((r4 + 2) :: rt3))) [target_tm]⊢⁺ evalSegCfg .mB0R (bump1L (bump1L L)) ((r4 + 1) :: rt3)
step_mBR_15
    (L : List (ℕ × Bool)) (r2 : ℕ) (rt1 : List ℕ) : (evalSegCfg .mBR L ((r2 + 2) :: rt1)) [target_tm]⊢⁺ evalSegCfg .mAL (bump1L L) (0 :: (r2 :: rt1))
step_mB0R_16
    (L : List (ℕ × Bool)) : (evalSegCfg .mB0R L []) [target_tm]⊢⁺ evalSegCfg .mAL ((0, false) :: L) (0 :: [])
step_mB0R_17
    (L : List (ℕ × Bool)) (rt1 : List ℕ) : (evalSegCfg .mB0R L (0 :: rt1)) [target_tm]⊢⁺ evalSegCfg .mDR L (1 :: rt1)
step_mB0R_18
    (L : List (ℕ × Bool)) : (evalSegCfg .mB0R L (1 :: [])) [target_tm]⊢⁺ evalSegCfg .mB0R ((1, false) :: L) []
step_mB0R_19
    (L : List (ℕ × Bool)) : (evalSegCfg .mB0R L (1 :: (0 :: []))) [target_tm]⊢⁺ evalSegCfg .mBR ((0, true) :: ((1, false) :: L)) []
step_mB0R_20_halt
    (L : List (ℕ × Bool)) (rt4 : List ℕ) : ∃ cfg_h, ((evalSegCfg .mB0R L (1 :: (0 :: (0 :: rt4)))) [target_tm]⊢⁺ cfg_h) ∧ (step target_tm cfg_h).isNone
step_mB0R_21
    (L : List (ℕ × Bool)) (rt4 : List ℕ) : (evalSegCfg .mB0R L (1 :: (0 :: (1 :: rt4)))) [target_tm]⊢⁺ evalSegCfg .mAL ((0, true) :: ((1, false) :: L)) rt4
step_mB0R_22
    (L : List (ℕ × Bool)) (rt4 : List ℕ) : (evalSegCfg .mB0R L (1 :: (0 :: (2 :: rt4)))) [target_tm]⊢⁺ evalSegCfg .mBR ((0, true) :: ((1, false) :: L)) (0 :: rt4)
step_mB0R_23
    (L : List (ℕ × Bool)) (r6 : ℕ) (rt4 : List ℕ) : (evalSegCfg .mB0R L (1 :: (0 :: ((r6 + 3) :: rt4)))) [target_tm]⊢⁺ evalSegCfg .mBR ((0, true) :: ((1, false) :: L)) ((r6 + 1) :: rt4)
step_mB0R_24
    (L : List (ℕ × Bool)) (rt3 : List ℕ) : (evalSegCfg .mB0R L (1 :: (1 :: rt3))) [target_tm]⊢⁺ evalSegCfg .mB0R ((1, false) :: L) (0 :: rt3)
step_mB0R_25
    (L : List (ℕ × Bool)) (r4 : ℕ) (rt3 : List ℕ) : (evalSegCfg .mB0R L (1 :: ((r4 + 2) :: rt3))) [target_tm]⊢⁺ evalSegCfg .mB0R ((1, false) :: L) ((r4 + 1) :: rt3)
step_mB0R_26
    (L : List (ℕ × Bool)) (r2 : ℕ) (rt1 : List ℕ) : (evalSegCfg .mB0R L ((r2 + 2) :: rt1)) [target_tm]⊢⁺ evalSegCfg .mAL ((0, false) :: L) (0 :: (r2 :: rt1))
step_mB00R_27
    (L : List (ℕ × Bool)) : (evalSegCfg .mB00R L []) [target_tm]⊢⁺ evalSegCfg .mAL ((0, true) :: L) (0 :: [])
step_mB00R_28
    (L : List (ℕ × Bool)) (rt1 : List ℕ) : (evalSegCfg .mB00R L (0 :: rt1)) [target_tm]⊢⁺ evalSegCfg .mD0R L (1 :: rt1)
step_mB00R_29
    (L : List (ℕ × Bool)) : (evalSegCfg .mB00R L (1 :: [])) [target_tm]⊢⁺ evalSegCfg .mB0R ((1, true) :: L) []
step_mB00R_30
    (L : List (ℕ × Bool)) : (evalSegCfg .mB00R L (1 :: (0 :: []))) [target_tm]⊢⁺ evalSegCfg .mBR ((0, true) :: ((1, true) :: L)) []
step_mB00R_31_halt
    (L : List (ℕ × Bool)) (rt4 : List ℕ) : ∃ cfg_h, ((evalSegCfg .mB00R L (1 :: (0 :: (0 :: rt4)))) [target_tm]⊢⁺ cfg_h) ∧ (step target_tm cfg_h).isNone
step_mB00R_32
    (L : List (ℕ × Bool)) (rt4 : List ℕ) : (evalSegCfg .mB00R L (1 :: (0 :: (1 :: rt4)))) [target_tm]⊢⁺ evalSegCfg .mAL ((0, true) :: ((1, true) :: L)) rt4
step_mB00R_33
    (L : List (ℕ × Bool)) (rt4 : List ℕ) : (evalSegCfg .mB00R L (1 :: (0 :: (2 :: rt4)))) [target_tm]⊢⁺ evalSegCfg .mBR ((0, true) :: ((1, true) :: L)) (0 :: rt4)
step_mB00R_34
    (L : List (ℕ × Bool)) (r6 : ℕ) (rt4 : List ℕ) : (evalSegCfg .mB00R L (1 :: (0 :: ((r6 + 3) :: rt4)))) [target_tm]⊢⁺ evalSegCfg .mBR ((0, true) :: ((1, true) :: L)) ((r6 + 1) :: rt4)
step_mB00R_35
    (L : List (ℕ × Bool)) (rt3 : List ℕ) : (evalSegCfg .mB00R L (1 :: (1 :: rt3))) [target_tm]⊢⁺ evalSegCfg .mB0R ((1, true) :: L) (0 :: rt3)
step_mB00R_36
    (L : List (ℕ × Bool)) (r4 : ℕ) (rt3 : List ℕ) : (evalSegCfg .mB00R L (1 :: ((r4 + 2) :: rt3))) [target_tm]⊢⁺ evalSegCfg .mB0R ((1, true) :: L) ((r4 + 1) :: rt3)
step_mB00R_37
    (L : List (ℕ × Bool)) (r2 : ℕ) (rt1 : List ℕ) : (evalSegCfg .mB00R L ((r2 + 2) :: rt1)) [target_tm]⊢⁺ evalSegCfg .mAL ((0, true) :: L) (0 :: (r2 :: rt1))
step_mDR_succ_loop
    (z : ℕ) (L : List (ℕ × Bool)) (Rt : List ℕ) : (evalSegCfg .mDR L ((z + 1) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mDR (bump1L L) (z :: Rt)
step_mDR_38
    (L : List (ℕ × Bool)) : (evalSegCfg .mDR L []) [target_tm]⊢⁺ evalSegCfg .mDR (bump1L L) []
step_mDR_39
    (Rt : List ℕ) : (evalSegCfg .mDR [] (0 :: Rt)) [target_tm]⊢⁺ evalSegCfg .mAL [] (push0R Rt)
step_mDR_40
    (lt2 : List (ℕ × Bool)) (Rt : List ℕ) : (evalSegCfg .mDR ((0, false) :: lt2) (0 :: Rt)) [target_tm]⊢⁺ evalSegCfg .mAL ((0, false) :: lt2) (push0R Rt)
step_mDR_41
    (lt2 : List (ℕ × Bool)) (Rt : List ℕ) : (evalSegCfg .mDR ((0, true) :: lt2) (0 :: Rt)) [target_tm]⊢⁺ evalSegCfg .mAL ((0, true) :: lt2) (push0R Rt)
step_mDR_42
    (l2 : ℕ) (lt2 : List (ℕ × Bool)) (Rt : List ℕ) : (evalSegCfg .mDR (((l2 + 1), false) :: lt2) (0 :: Rt)) [target_tm]⊢⁺ evalSegCfg .mAL (((l2 + 1), false) :: lt2) (push0R Rt)
step_mDR_43
    (l2 : ℕ) (lt2 : List (ℕ × Bool)) (Rt : List ℕ) : (evalSegCfg .mDR (((l2 + 1), true) :: lt2) (0 :: Rt)) [target_tm]⊢⁺ evalSegCfg .mAL (((l2 + 1), true) :: lt2) (push0R Rt)
step_mD0R_44
    (L : List (ℕ × Bool)) : (evalSegCfg .mD0R L []) [target_tm]⊢⁺ evalSegCfg .mDR ((0, false) :: L) []
step_mD0R_45
    (L : List (ℕ × Bool)) (rt1 : List ℕ) : (evalSegCfg .mD0R L (0 :: rt1)) [target_tm]⊢⁺ evalSegCfg .mA0L L (push0R rt1)
step_mD0R_46
    (L : List (ℕ × Bool)) (rt1 : List ℕ) : (evalSegCfg .mD0R L (1 :: rt1)) [target_tm]⊢⁺ evalSegCfg .mDR ((0, false) :: L) (0 :: rt1)
step_mD0R_47
    (L : List (ℕ × Bool)) (r2 : ℕ) (rt1 : List ℕ) : (evalSegCfg .mD0R L ((r2 + 2) :: rt1)) [target_tm]⊢⁺ evalSegCfg .mDR ((0, false) :: L) ((r2 + 1) :: rt1)
step_mAL_48
    (evalSegCfg .mAL [] []) [target_tm]⊢⁺ evalSegCfg .mBR ((0, false) :: []) []
step_mAL_49
    (rt2 : List ℕ) : (evalSegCfg .mAL [] (0 :: rt2)) [target_tm]⊢⁺ evalSegCfg .mBR ((0, false) :: []) (0 :: rt2)
step_mAL_50
    (r2 : ℕ) (rt2 : List ℕ) : (evalSegCfg .mAL [] ((r2 + 1) :: rt2)) [target_tm]⊢⁺ evalSegCfg .mBR ((0, false) :: []) ((r2 + 1) :: rt2)
step_mAL_51
    (lt1 : List (ℕ × Bool)) (R : List ℕ) : (evalSegCfg .mAL ((0, false) :: lt1) R) [target_tm]⊢⁺ evalSegCfg .mBR lt1 (1 :: R)
step_mAL_52
    (lt1 : List (ℕ × Bool)) (R : List ℕ) : (evalSegCfg .mAL ((0, true) :: lt1) R) [target_tm]⊢⁺ evalSegCfg .mB0R lt1 (1 :: R)
step_mAL_53
    (lt1 : List (ℕ × Bool)) (R : List ℕ) : (evalSegCfg .mAL ((1, false) :: lt1) R) [target_tm]⊢⁺ evalSegCfg .mB0R lt1 (0 :: (0 :: R))
step_mAL_54
    (l2 : ℕ) (lt1 : List (ℕ × Bool)) (R : List ℕ) : (evalSegCfg .mAL (((l2 + 2), false) :: lt1) R) [target_tm]⊢⁺ evalSegCfg .mBR ((l2, false) :: lt1) (0 :: (0 :: R))
step_mAL_55
    (lt1 : List (ℕ × Bool)) (R : List ℕ) : (evalSegCfg .mAL ((1, true) :: lt1) R) [target_tm]⊢⁺ evalSegCfg .mB00R lt1 (0 :: (0 :: R))
step_mAL_56
    (l2 : ℕ) (lt1 : List (ℕ × Bool)) (R : List ℕ) : (evalSegCfg .mAL (((l2 + 2), true) :: lt1) R) [target_tm]⊢⁺ evalSegCfg .mBR ((l2, true) :: lt1) (0 :: (0 :: R))
step_mA0L_57
    (L : List (ℕ × Bool)) : (evalSegCfg .mA0L L []) [target_tm]⊢⁺ evalSegCfg .mBR (bump1L L) []
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `B> 0 1 1 1` | 3 | 1 of 3 cells wrong, 33,328,961 times | `step_mBR_9_halt`, `step_mB0R_20_halt` and others |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Other repositories

- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m97](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m97) (2 files name this machine)

## Wiki and community tracker

- Tracker class: Bell-like.
- Newer tracker: A 3/2 Bell. Every known halt needs a case that real transitions avoid.
- Tracker: simulated to: 2.3e79 steps

## Used here

- DeepMind's map ran here for 18,874,367 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^100,000,000 steps (native).
