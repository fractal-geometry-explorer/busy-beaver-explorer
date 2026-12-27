# What others know about 1RB0RE_0LC1LE_0RD1LD_1RA1LF_1LC0RA_0LB---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RE_0LC1LE_0RD1LD_1RA1LF_1LC0RA_0LBHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0RE_0LC1LE_0RD1LD_1RA1LF_1LC0RA_0LBHHH.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^58,729 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 101 longer or further statements are only in the file.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalSegCfg .mCL (0 :: []) []
stepOut_trans
    {c1 c2 : Cfg (Fin 2) (Fin 6)} (h1 : c1 [target_tm]⊢⁺ c2) (h2 : ∃ cfg', (c2 [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)) : ∃ cfg', (c1 [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
step_mCL_1
    (evalSegCfg .mCL [] []) [target_tm]⊢⁺ evalSegCfg .mCL (0 :: (0 :: [])) []
step_mCL_2
    (rt2 : List (ℕ × Sep3)) : (evalSegCfg .mCL [] ((0, .s0) :: rt2)) [target_tm]⊢⁺ evalSegCfg .mCL00 [] ((0, .s0) :: rt2)
step_mCL_3
    (rt2 : List (ℕ × Sep3)) : (evalSegCfg .mCL [] ((0, .s1) :: rt2)) [target_tm]⊢⁺ evalSegCfg .mCL00 [] ((0, .s1) :: rt2)
step_mCL_4
    (rt2 : List (ℕ × Sep3)) : (evalSegCfg .mCL [] ((0, .s2) :: rt2)) [target_tm]⊢⁺ evalSegCfg .mCL00 [] ((0, .s2) :: rt2)
step_mCL_5
    (r2 : ℕ) (rt2 : List (ℕ × Sep3)) : (evalSegCfg .mCL [] (((r2 + 1), .s0) :: rt2)) [target_tm]⊢⁺ evalSegCfg .mCL00 [] (((r2 + 1), .s0) :: rt2)
step_mCL_6
    (r2 : ℕ) (rt2 : List (ℕ × Sep3)) : (evalSegCfg .mCL [] (((r2 + 1), .s1) :: rt2)) [target_tm]⊢⁺ evalSegCfg .mCL00 [] (((r2 + 1), .s1) :: rt2)
step_mCL_7
    (r2 : ℕ) (rt2 : List (ℕ × Sep3)) : (evalSegCfg .mCL [] (((r2 + 1), .s2) :: rt2)) [target_tm]⊢⁺ evalSegCfg .mCL00 [] (((r2 + 1), .s2) :: rt2)
step_mCL_8
    (evalSegCfg .mCL (0 :: []) []) [target_tm]⊢⁺ evalSegCfg .mEL (2 :: []) []
step_mCL_9
    (rt3 : List (ℕ × Sep3)) : (evalSegCfg .mCL (0 :: []) ((0, .s0) :: rt3)) [target_tm]⊢⁺ evalSegCfg .mEL0 (0 :: (1 :: [])) rt3
step_mCL_10
    (rt3 : List (ℕ × Sep3)) : (evalSegCfg .mCL (0 :: []) ((0, .s1) :: rt3)) [target_tm]⊢⁺ evalSegCfg .mEL00 (0 :: (1 :: [])) rt3
step_mCL_11
    (rt3 : List (ℕ × Sep3)) : (evalSegCfg .mCL (0 :: []) ((0, .s2) :: rt3)) [target_tm]⊢⁺ evalSegCfg .mCL00 (0 :: (2 :: [])) rt3
step_mCL_12
    (r3 : ℕ) (rt3 : List (ℕ × Sep3)) : (evalSegCfg .mCL (0 :: []) (((r3 + 1), .s0) :: rt3)) [target_tm]⊢⁺ evalSegCfg .mEL (0 :: (1 :: [])) ((r3, .s0) :: rt3)
step_mCL_13
    (r3 : ℕ) (rt3 : List (ℕ × Sep3)) : (evalSegCfg .mCL (0 :: []) (((r3 + 1), .s1) :: rt3)) [target_tm]⊢⁺ evalSegCfg .mEL (0 :: (1 :: [])) ((r3, .s1) :: rt3)
step_mCL_14
    (r3 : ℕ) (rt3 : List (ℕ × Sep3)) : (evalSegCfg .mCL (0 :: []) (((r3 + 1), .s2) :: rt3)) [target_tm]⊢⁺ evalSegCfg .mEL (0 :: (1 :: [])) ((r3, .s2) :: rt3)
step_mCL_15
    (R : List (ℕ × Sep3)) : (evalSegCfg .mCL (0 :: (0 :: [])) R) [target_tm]⊢⁺ evalSegCfg .mCL00 [] (bump1R (bump1R R))
step_mCL_16_halt
    (lt3 : List ℕ) (R : List (ℕ × Sep3)) : ∃ cfg_h, ((evalSegCfg .mCL (0 :: (0 :: (0 :: lt3))) R) [target_tm]⊢⁺ cfg_h) ∧ (step target_tm cfg_h).isNone
step_mCL_17
    (R : List (ℕ × Sep3)) : (evalSegCfg .mCL (0 :: (0 :: (1 :: []))) R) [target_tm]⊢⁺ evalSegCfg .mEL [] ((0, .s0) :: (bump1R (bump1R R)))
step_mCL_18
    (lt5 : List ℕ) (R : List (ℕ × Sep3)) : (evalSegCfg .mCL (0 :: (0 :: (1 :: (0 :: lt5)))) R) [target_tm]⊢⁺ evalSegCfg .mEL (0 :: lt5) ((0, .s0) :: (bump1R (bump1R R)))
step_mCL_19
    (l5 : ℕ) (lt5 : List ℕ) (R : List (ℕ × Sep3)) : (evalSegCfg .mCL (0 :: (0 :: (1 :: ((l5 + 1) :: lt5)))) R) [target_tm]⊢⁺ evalSegCfg .mEL ((l5 + 1) :: lt5) ((0, .s0) :: (bump1R (bump1R R)))
step_mCL_20
    (lt3 : List ℕ) (R : List (ℕ × Sep3)) : (evalSegCfg .mCL (0 :: (0 :: (2 :: lt3))) R) [target_tm]⊢⁺ evalSegCfg .mCL00 (0 :: lt3) (bump1R (bump1R R))
step_mCL_21
    (l5 : ℕ) (lt3 : List ℕ) (R : List (ℕ × Sep3)) : (evalSegCfg .mCL (0 :: (0 :: ((l5 + 3) :: lt3))) R) [target_tm]⊢⁺ evalSegCfg .mCL00 ((l5 + 1) :: lt3) (bump1R (bump1R R))
step_mCL_22
    (l2 : ℕ) (lt2 : List ℕ) : (evalSegCfg .mCL (0 :: ((l2 + 1) :: lt2)) []) [target_tm]⊢⁺ evalSegCfg .mEL (2 :: (l2 :: lt2)) []
step_mCL_23
    (l2 : ℕ) (lt2 : List ℕ) (rt3 : List (ℕ × Sep3)) : (evalSegCfg .mCL (0 :: ((l2 + 1) :: lt2)) ((0, .s0) :: rt3)) [target_tm]⊢⁺ evalSegCfg .mEL0 (0 :: (1 :: (l2 :: lt2))) rt3
step_mCL_24
    (l2 : ℕ) (lt2 : List ℕ) (rt3 : List (ℕ × Sep3)) : (evalSegCfg .mCL (0 :: ((l2 + 1) :: lt2)) ((0, .s1) :: rt3)) [target_tm]⊢⁺ evalSegCfg .mEL00 (0 :: (1 :: (l2 :: lt2))) rt3
step_mCL_25
    (l2 : ℕ) (lt2 : List ℕ) (rt3 : List (ℕ × Sep3)) : (evalSegCfg .mCL (0 :: ((l2 + 1) :: lt2)) ((0, .s2) :: rt3)) [target_tm]⊢⁺ evalSegCfg .mCL00 (0 :: (2 :: (l2 :: lt2))) rt3
step_mCL_26
    (l2 : ℕ) (lt2 : List ℕ) (r3 : ℕ) (rt3 : List (ℕ × Sep3)) : (evalSegCfg .mCL (0 :: ((l2 + 1) :: lt2)) (((r3 + 1), .s0) :: rt3)) [target_tm]⊢⁺ evalSegCfg .mEL (0 :: (1 :: (l2 :: lt2))) ((r3, .s0) :: rt3)
step_mCL_27
    (l2 : ℕ) (lt2 : List ℕ) (r3 : ℕ) (rt3 : List (ℕ × Sep3)) : (evalSegCfg .mCL (0 :: ((l2 + 1) :: lt2)) (((r3 + 1), .s1) :: rt3)) [target_tm]⊢⁺ evalSegCfg .mEL (0 :: (1 :: (l2 :: lt2))) ((r3, .s1) :: rt3)
step_mCL_28
    (l2 : ℕ) (lt2 : List ℕ) (r3 : ℕ) (rt3 : List (ℕ × Sep3)) : (evalSegCfg .mCL (0 :: ((l2 + 1) :: lt2)) (((r3 + 1), .s2) :: rt3)) [target_tm]⊢⁺ evalSegCfg .mEL (0 :: (1 :: (l2 :: lt2))) ((r3, .s2) :: rt3)
step_mCL_29
    (l1 : ℕ) (lt1 : List ℕ) : (evalSegCfg .mCL ((l1 + 1) :: lt1) []) [target_tm]⊢⁺ evalSegCfg .mCL (0 :: (0 :: ((l1 + 1) :: lt1))) []
step_mCL_30
    (rt2 : List (ℕ × Sep3)) : (evalSegCfg .mCL (1 :: []) ((0, .s0) :: rt2)) [target_tm]⊢⁺ evalSegCfg .mEL [] ((0, .s0) :: ((0, .s0) :: rt2))
step_mCL_31
    (lt4 : List ℕ) (rt2 : List (ℕ × Sep3)) : (evalSegCfg .mCL (1 :: (0 :: lt4)) ((0, .s0) :: rt2)) [target_tm]⊢⁺ evalSegCfg .mEL (0 :: lt4) ((0, .s0) :: ((0, .s0) :: rt2))
step_mCL_32
    (l4 : ℕ) (lt4 : List ℕ) (rt2 : List (ℕ × Sep3)) : (evalSegCfg .mCL (1 :: ((l4 + 1) :: lt4)) ((0, .s0) :: rt2)) [target_tm]⊢⁺ evalSegCfg .mEL ((l4 + 1) :: lt4) ((0, .s0) :: ((0, .s0) :: rt2))
step_mCL_33
    (lt1 : List ℕ) (rt2 : List (ℕ × Sep3)) : (evalSegCfg .mCL (2 :: lt1) ((0, .s0) :: rt2)) [target_tm]⊢⁺ evalSegCfg .mCL00 (0 :: lt1) ((0, .s0) :: rt2)
step_mCL_34
    (l4 : ℕ) (lt1 : List ℕ) (rt2 : List (ℕ × Sep3)) : (evalSegCfg .mCL ((l4 + 3) :: lt1) ((0, .s0) :: rt2)) [target_tm]⊢⁺ evalSegCfg .mCL00 ((l4 + 1) :: lt1) ((0, .s0) :: rt2)
step_mCL_35
    (rt2 : List (ℕ × Sep3)) : (evalSegCfg .mCL (1 :: []) ((0, .s1) :: rt2)) [target_tm]⊢⁺ evalSegCfg .mEL [] ((0, .s0) :: ((0, .s1) :: rt2))
step_mCL_36
    (lt4 : List ℕ) (rt2 : List (ℕ × Sep3)) : (evalSegCfg .mCL (1 :: (0 :: lt4)) ((0, .s1) :: rt2)) [target_tm]⊢⁺ evalSegCfg .mEL (0 :: lt4) ((0, .s0) :: ((0, .s1) :: rt2))
step_mCL_37
    (l4 : ℕ) (lt4 : List ℕ) (rt2 : List (ℕ × Sep3)) : (evalSegCfg .mCL (1 :: ((l4 + 1) :: lt4)) ((0, .s1) :: rt2)) [target_tm]⊢⁺ evalSegCfg .mEL ((l4 + 1) :: lt4) ((0, .s0) :: ((0, .s1) :: rt2))
step_mCL_38
    (lt1 : List ℕ) (rt2 : List (ℕ × Sep3)) : (evalSegCfg .mCL (2 :: lt1) ((0, .s1) :: rt2)) [target_tm]⊢⁺ evalSegCfg .mCL00 (0 :: lt1) ((0, .s1) :: rt2)
step_mCL_39
    (l4 : ℕ) (lt1 : List ℕ) (rt2 : List (ℕ × Sep3)) : (evalSegCfg .mCL ((l4 + 3) :: lt1) ((0, .s1) :: rt2)) [target_tm]⊢⁺ evalSegCfg .mCL00 ((l4 + 1) :: lt1) ((0, .s1) :: rt2)
step_mCL_40
    (rt2 : List (ℕ × Sep3)) : (evalSegCfg .mCL (1 :: []) ((0, .s2) :: rt2)) [target_tm]⊢⁺ evalSegCfg .mEL [] ((0, .s0) :: ((0, .s2) :: rt2))
step_mCL_41
    (lt4 : List ℕ) (rt2 : List (ℕ × Sep3)) : (evalSegCfg .mCL (1 :: (0 :: lt4)) ((0, .s2) :: rt2)) [target_tm]⊢⁺ evalSegCfg .mEL (0 :: lt4) ((0, .s0) :: ((0, .s2) :: rt2))
step_mCL_42
    (l4 : ℕ) (lt4 : List ℕ) (rt2 : List (ℕ × Sep3)) : (evalSegCfg .mCL (1 :: ((l4 + 1) :: lt4)) ((0, .s2) :: rt2)) [target_tm]⊢⁺ evalSegCfg .mEL ((l4 + 1) :: lt4) ((0, .s0) :: ((0, .s2) :: rt2))
step_mCL_43
    (lt1 : List ℕ) (rt2 : List (ℕ × Sep3)) : (evalSegCfg .mCL (2 :: lt1) ((0, .s2) :: rt2)) [target_tm]⊢⁺ evalSegCfg .mCL00 (0 :: lt1) ((0, .s2) :: rt2)
step_mCL_44
    (l4 : ℕ) (lt1 : List ℕ) (rt2 : List (ℕ × Sep3)) : (evalSegCfg .mCL ((l4 + 3) :: lt1) ((0, .s2) :: rt2)) [target_tm]⊢⁺ evalSegCfg .mCL00 ((l4 + 1) :: lt1) ((0, .s2) :: rt2)
step_mCL_45
    (r2 : ℕ) (rt2 : List (ℕ × Sep3)) : (evalSegCfg .mCL (1 :: []) (((r2 + 1), .s0) :: rt2)) [target_tm]⊢⁺ evalSegCfg .mEL [] ((0, .s0) :: (((r2 + 1), .s0) :: rt2))
step_mCL_46
    (lt4 : List ℕ) (r2 : ℕ) (rt2 : List (ℕ × Sep3)) : (evalSegCfg .mCL (1 :: (0 :: lt4)) (((r2 + 1), .s0) :: rt2)) [target_tm]⊢⁺ evalSegCfg .mEL (0 :: lt4) ((0, .s0) :: (((r2 + 1), .s0) :: rt2))
step_mCL_47
    (l4 : ℕ) (lt4 : List ℕ) (r2 : ℕ) (rt2 : List (ℕ × Sep3)) : (evalSegCfg .mCL (1 :: ((l4 + 1) :: lt4)) (((r2 + 1), .s0) :: rt2)) [target_tm]⊢⁺ evalSegCfg .mEL ((l4 + 1) :: lt4) ((0, .s0) :: (((r2 + 1), .s0) :: rt2))
step_mCL_48
    (lt1 : List ℕ) (r2 : ℕ) (rt2 : List (ℕ × Sep3)) : (evalSegCfg .mCL (2 :: lt1) (((r2 + 1), .s0) :: rt2)) [target_tm]⊢⁺ evalSegCfg .mCL00 (0 :: lt1) (((r2 + 1), .s0) :: rt2)
step_mCL_49
    (l4 : ℕ) (lt1 : List ℕ) (r2 : ℕ) (rt2 : List (ℕ × Sep3)) : (evalSegCfg .mCL ((l4 + 3) :: lt1) (((r2 + 1), .s0) :: rt2)) [target_tm]⊢⁺ evalSegCfg .mCL00 ((l4 + 1) :: lt1) (((r2 + 1), .s0) :: rt2)
step_mCL_50
    (r2 : ℕ) (rt2 : List (ℕ × Sep3)) : (evalSegCfg .mCL (1 :: []) (((r2 + 1), .s1) :: rt2)) [target_tm]⊢⁺ evalSegCfg .mEL [] ((0, .s0) :: (((r2 + 1), .s1) :: rt2))
step_mCL_51
    (lt4 : List ℕ) (r2 : ℕ) (rt2 : List (ℕ × Sep3)) : (evalSegCfg .mCL (1 :: (0 :: lt4)) (((r2 + 1), .s1) :: rt2)) [target_tm]⊢⁺ evalSegCfg .mEL (0 :: lt4) ((0, .s0) :: (((r2 + 1), .s1) :: rt2))
step_mCL_52
    (l4 : ℕ) (lt4 : List ℕ) (r2 : ℕ) (rt2 : List (ℕ × Sep3)) : (evalSegCfg .mCL (1 :: ((l4 + 1) :: lt4)) (((r2 + 1), .s1) :: rt2)) [target_tm]⊢⁺ evalSegCfg .mEL ((l4 + 1) :: lt4) ((0, .s0) :: (((r2 + 1), .s1) :: rt2))
step_mCL_53
    (lt1 : List ℕ) (r2 : ℕ) (rt2 : List (ℕ × Sep3)) : (evalSegCfg .mCL (2 :: lt1) (((r2 + 1), .s1) :: rt2)) [target_tm]⊢⁺ evalSegCfg .mCL00 (0 :: lt1) (((r2 + 1), .s1) :: rt2)
step_mCL_54
    (l4 : ℕ) (lt1 : List ℕ) (r2 : ℕ) (rt2 : List (ℕ × Sep3)) : (evalSegCfg .mCL ((l4 + 3) :: lt1) (((r2 + 1), .s1) :: rt2)) [target_tm]⊢⁺ evalSegCfg .mCL00 ((l4 + 1) :: lt1) (((r2 + 1), .s1) :: rt2)
step_mCL_55
    (r2 : ℕ) (rt2 : List (ℕ × Sep3)) : (evalSegCfg .mCL (1 :: []) (((r2 + 1), .s2) :: rt2)) [target_tm]⊢⁺ evalSegCfg .mEL [] ((0, .s0) :: (((r2 + 1), .s2) :: rt2))
step_mCL_56
    (lt4 : List ℕ) (r2 : ℕ) (rt2 : List (ℕ × Sep3)) : (evalSegCfg .mCL (1 :: (0 :: lt4)) (((r2 + 1), .s2) :: rt2)) [target_tm]⊢⁺ evalSegCfg .mEL (0 :: lt4) ((0, .s0) :: (((r2 + 1), .s2) :: rt2))
step_mCL_57
    (l4 : ℕ) (lt4 : List ℕ) (r2 : ℕ) (rt2 : List (ℕ × Sep3)) : (evalSegCfg .mCL (1 :: ((l4 + 1) :: lt4)) (((r2 + 1), .s2) :: rt2)) [target_tm]⊢⁺ evalSegCfg .mEL ((l4 + 1) :: lt4) ((0, .s0) :: (((r2 + 1), .s2) :: rt2))
step_mCL_58
    (lt1 : List ℕ) (r2 : ℕ) (rt2 : List (ℕ × Sep3)) : (evalSegCfg .mCL (2 :: lt1) (((r2 + 1), .s2) :: rt2)) [target_tm]⊢⁺ evalSegCfg .mCL00 (0 :: lt1) (((r2 + 1), .s2) :: rt2)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `1 1 C> 1` | 2 | 1 of 2 cells wrong, 11 times | `step_mCL_16_halt`, `step_mCL0_72_halt` and others |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/CPS_LRU_v3.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/CPS_LRU_v3.v): the same table started in another state.

## Other repositories

- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m82](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m82) (2 files name this machine)

## Wiki and community tracker

- Tracker class: Bell-like.
- Newer tracker: Labelled Bell-like, but no clear Bell events up to 3e8 steps. No rule found at 1e9.
- Tracker: simulated to: 2.7e79 steps

## Used here

- DeepMind's map ran here for 12,058,623 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^2,334,000,000 steps (trusted).
