# What others know about 1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RBHHH_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^2,485 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalSegCfg .mCR [] (0 :: (0 :: []))
stepOut_trans
    {c1 c2 : Cfg (Fin 2) (Fin 6)} (h1 : c1 [target_tm]⊢⁺ c2) (h2 : ∃ cfg', (c2 [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)) : ∃ cfg', (c1 [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
step_mCR_succ2_loop
    (z : ℕ) (L : List (ℕ × Bool)) (Rt : List ℕ) : (evalSegCfg .mCR L ((z + 2) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mCR ((0, false) :: L) (z :: Rt)
step_mCR_1
    (L : List (ℕ × Bool)) : (evalSegCfg .mCR L []) [target_tm]⊢⁺ evalSegCfg .mCR ((0, false) :: L) []
step_mCR_2
    (Rt : List ℕ) : (evalSegCfg .mCR [] (0 :: Rt)) [target_tm]⊢⁺ evalSegCfg .mDL [] (push0R Rt)
step_mCR_3
    (lt2 : List (ℕ × Bool)) (Rt : List ℕ) : (evalSegCfg .mCR ((0, false) :: lt2) (0 :: Rt)) [target_tm]⊢⁺ evalSegCfg .mDL ((0, false) :: lt2) (push0R Rt)
step_mCR_4
    (lt2 : List (ℕ × Bool)) (Rt : List ℕ) : (evalSegCfg .mCR ((0, true) :: lt2) (0 :: Rt)) [target_tm]⊢⁺ evalSegCfg .mDL ((0, true) :: lt2) (push0R Rt)
step_mCR_5
    (l2 : ℕ) (lt2 : List (ℕ × Bool)) (Rt : List ℕ) : (evalSegCfg .mCR (((l2 + 1), false) :: lt2) (0 :: Rt)) [target_tm]⊢⁺ evalSegCfg .mDL (((l2 + 1), false) :: lt2) (push0R Rt)
step_mCR_6
    (l2 : ℕ) (lt2 : List (ℕ × Bool)) (Rt : List ℕ) : (evalSegCfg .mCR (((l2 + 1), true) :: lt2) (0 :: Rt)) [target_tm]⊢⁺ evalSegCfg .mDL (((l2 + 1), true) :: lt2) (push0R Rt)
step_mCR_7
    (L : List (ℕ × Bool)) : (evalSegCfg .mCR L (1 :: [])) [target_tm]⊢⁺ evalSegCfg .mDL ((1, false) :: L) []
step_mCR_8
    (L : List (ℕ × Bool)) (rt3 : List ℕ) : (evalSegCfg .mCR L (1 :: (0 :: rt3))) [target_tm]⊢⁺ evalSegCfg .mDL ((0, true) :: L) rt3
step_mCR_9
    (L : List (ℕ × Bool)) (r3 : ℕ) (rt3 : List ℕ) : (evalSegCfg .mCR L (1 :: ((r3 + 1) :: rt3))) [target_tm]⊢⁺ evalSegCfg .mDL ((1, false) :: L) (r3 :: rt3)
step_mDL_10
    (R : List ℕ) : (evalSegCfg .mDL [] R) [target_tm]⊢⁺ evalSegCfg .mEL [] (push0R R)
step_mDL_11
    (lt1 : List (ℕ × Bool)) : (evalSegCfg .mDL ((0, false) :: lt1) []) [target_tm]⊢⁺ evalSegCfg .mCR (push0L (push0L lt1)) (0 :: (0 :: []))
step_mDL_12_halt
    (lt1 : List (ℕ × Bool)) (rt2 : List ℕ) : ∃ cfg_h, ((evalSegCfg .mDL ((0, false) :: lt1) (0 :: rt2)) [target_tm]⊢⁺ cfg_h) ∧ (step target_tm cfg_h).isNone
step_mDL_13
    (lt1 : List (ℕ × Bool)) (rt2 : List ℕ) : (evalSegCfg .mDL ((0, false) :: lt1) (1 :: rt2)) [target_tm]⊢⁺ evalSegCfg .mDL ((0, false) :: (push0L lt1)) (push0R rt2)
step_mDL_14
    (lt1 : List (ℕ × Bool)) (r3 : ℕ) (rt2 : List ℕ) : (evalSegCfg .mDL ((0, false) :: lt1) ((r3 + 2) :: rt2)) [target_tm]⊢⁺ evalSegCfg .mCR (push0L (push0L lt1)) (0 :: (0 :: (r3 :: rt2)))
step_mDL_15
    (lt1 : List (ℕ × Bool)) : (evalSegCfg .mDL ((0, true) :: lt1) []) [target_tm]⊢⁺ evalSegCfg .mCR ((1, false) :: lt1) (0 :: (0 :: []))
step_mDL_16_halt
    (lt1 : List (ℕ × Bool)) (rt2 : List ℕ) : ∃ cfg_h, ((evalSegCfg .mDL ((0, true) :: lt1) (0 :: rt2)) [target_tm]⊢⁺ cfg_h) ∧ (step target_tm cfg_h).isNone
step_mDL_17
    (lt1 : List (ℕ × Bool)) (rt2 : List ℕ) : (evalSegCfg .mDL ((0, true) :: lt1) (1 :: rt2)) [target_tm]⊢⁺ evalSegCfg .mDL ((0, false) :: ((0, false) :: lt1)) (push0R rt2)
step_mDL_18
    (lt1 : List (ℕ × Bool)) (r3 : ℕ) (rt2 : List ℕ) : (evalSegCfg .mDL ((0, true) :: lt1) ((r3 + 2) :: rt2)) [target_tm]⊢⁺ evalSegCfg .mCR ((1, false) :: lt1) (0 :: (0 :: (r3 :: rt2)))
step_mDL_19
    (lt1 : List (ℕ × Bool)) (R : List ℕ) : (evalSegCfg .mDL ((1, false) :: lt1) R) [target_tm]⊢⁺ evalSegCfg .mEL ((0, false) :: lt1) (push0R R)
step_mDL_20
    (l2 : ℕ) (lt1 : List (ℕ × Bool)) (R : List ℕ) : (evalSegCfg .mDL (((l2 + 2), false) :: lt1) R) [target_tm]⊢⁺ evalSegCfg .mEL (((l2 + 1), false) :: lt1) (push0R R)
step_mDL_21
    (lt1 : List (ℕ × Bool)) (R : List ℕ) : (evalSegCfg .mDL ((1, true) :: lt1) R) [target_tm]⊢⁺ evalSegCfg .mEL ((0, true) :: lt1) (push0R R)
step_mDL_22
    (l2 : ℕ) (lt1 : List (ℕ × Bool)) (R : List ℕ) : (evalSegCfg .mDL (((l2 + 2), true) :: lt1) R) [target_tm]⊢⁺ evalSegCfg .mEL (((l2 + 1), true) :: lt1) (push0R R)
step_mEL_23
    (R : List ℕ) : (evalSegCfg .mEL [] R) [target_tm]⊢⁺ evalSegCfg .mCR [] (push0R (push0R R))
step_mEL_24
    (lt1 : List (ℕ × Bool)) : (evalSegCfg .mEL ((0, false) :: lt1) []) [target_tm]⊢⁺ evalSegCfg .mCR ((0, false) :: lt1) (0 :: (0 :: []))
step_mEL_25_halt
    (lt1 : List (ℕ × Bool)) (rt2 : List ℕ) : ∃ cfg_h, ((evalSegCfg .mEL ((0, false) :: lt1) (0 :: rt2)) [target_tm]⊢⁺ cfg_h) ∧ (step target_tm cfg_h).isNone
step_mEL_26
    (lt1 : List (ℕ × Bool)) (rt2 : List ℕ) : (evalSegCfg .mEL ((0, false) :: lt1) (1 :: rt2)) [target_tm]⊢⁺ evalSegCfg .mDL ((0, true) :: lt1) (push0R rt2)
step_mEL_27
    (lt1 : List (ℕ × Bool)) (r3 : ℕ) (rt2 : List ℕ) : (evalSegCfg .mEL ((0, false) :: lt1) ((r3 + 2) :: rt2)) [target_tm]⊢⁺ evalSegCfg .mCR ((0, false) :: lt1) (0 :: (0 :: (r3 :: rt2)))
step_mEL_28
    (lt1 : List (ℕ × Bool)) : (evalSegCfg .mEL ((0, true) :: lt1) []) [target_tm]⊢⁺ evalSegCfg .mCR ((0, true) :: lt1) (0 :: (0 :: []))
step_mEL_29_halt
    (lt1 : List (ℕ × Bool)) (rt2 : List ℕ) : ∃ cfg_h, ((evalSegCfg .mEL ((0, true) :: lt1) (0 :: rt2)) [target_tm]⊢⁺ cfg_h) ∧ (step target_tm cfg_h).isNone
step_mEL_30
    (lt1 : List (ℕ × Bool)) : (evalSegCfg .mEL ((0, true) :: lt1) (1 :: [])) [target_tm]⊢⁺ evalSegCfg .mCR ((1, true) :: lt1) (0 :: (0 :: []))
step_mEL_31
    (lt1 : List (ℕ × Bool)) (rt4 : List ℕ) : (evalSegCfg .mEL ((0, true) :: lt1) (1 :: (0 :: rt4))) [target_tm]⊢⁺ evalSegCfg .mDL ((0, false) :: ((0, true) :: lt1)) (push0R rt4)
step_mEL_32
    (lt1 : List (ℕ × Bool)) (r4 : ℕ) (rt4 : List ℕ) : (evalSegCfg .mEL ((0, true) :: lt1) (1 :: ((r4 + 1) :: rt4))) [target_tm]⊢⁺ evalSegCfg .mCR ((1, true) :: lt1) (0 :: (0 :: (r4 :: rt4)))
step_mEL_33
    (lt1 : List (ℕ × Bool)) (r3 : ℕ) (rt2 : List ℕ) : (evalSegCfg .mEL ((0, true) :: lt1) ((r3 + 2) :: rt2)) [target_tm]⊢⁺ evalSegCfg .mCR ((0, true) :: lt1) (0 :: (0 :: (r3 :: rt2)))
step_mEL_34
    (lt1 : List (ℕ × Bool)) (R : List ℕ) : (evalSegCfg .mEL ((1, false) :: lt1) R) [target_tm]⊢⁺ evalSegCfg .mCR (push0L lt1) (0 :: (push0R R))
step_mEL_35
    (l2 : ℕ) (lt1 : List (ℕ × Bool)) (R : List ℕ) : (evalSegCfg .mEL (((l2 + 2), false) :: lt1) R) [target_tm]⊢⁺ evalSegCfg .mCR ((l2, false) :: lt1) (push0R (push0R R))
step_mEL_36
    (lt1 : List (ℕ × Bool)) (R : List ℕ) : (evalSegCfg .mEL ((1, true) :: lt1) R) [target_tm]⊢⁺ evalSegCfg .mCR ((0, false) :: lt1) (0 :: (push0R R))
step_mEL_37
    (l2 : ℕ) (lt1 : List (ℕ × Bool)) (R : List ℕ) : (evalSegCfg .mEL (((l2 + 2), true) :: lt1) R) [target_tm]⊢⁺ evalSegCfg .mCR ((l2, true) :: lt1) (push0R (push0R R))
step_mDL_0_false_one_drain
    (lt1 : List (ℕ × Bool)) (rt2 : List ℕ) : ∃ cfg', ((evalSegCfg .mDL ((0, false) :: lt1) (1 :: rt2)) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_step_sound
    (m : SegMode) (L : List (ℕ × Bool)) (R : List ℕ) : ∃ cfg', ((evalSegCfg m L R) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
step_mCR_cons_pair
    (z : ℕ) (Rt : List ℕ) : (∀ L : List (ℕ × Bool), ∃ cfg', ((evalSegCfg .mCR L (z :: Rt)) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)) ∧ (∀ L : List (ℕ × Bool), ∃ cfg', ((evalSegCfg .mCR L ((z + 1) :: Rt)) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone))
segmented_system_closed
    (s : SegState) (_ : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `D> 1 1` | 1 | 1 of 1 cells wrong, 37,494,167 times | `step_mDL_12_halt`, `step_mDL_16_halt` |
| `E> 1 1` | 1 | 1 of 1 cells wrong, 7,511,648 times | `step_mEL_25_halt`, `step_mEL_29_halt` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "Z_k with k odd and n = 12k + 9": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 8080](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L8080): proved to halt together with `1LB0LD_0RC0LD_1RB1RD_0LE0RF_0LB1RF_1RA---`
- [verify/Eqv_v3.v, line 4725](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L4725): proved to halt together with `1RB---_1LB0LC_0LD0RA_0LE1RA_0RF0LC_1RE1RC`

## Other repositories

- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m18](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m18) (2 files name this machine)

## Wiki and community tracker

- Tracker class: Bell-like.
- Newer tracker: Labelled Bell-like, but no clear Bell events up to 3e8 steps. No rule found at 1e9.
- Tracker: simulated to: 1.0e80 steps

## Used here

- DeepMind's map ran here for 26,214,399 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^149,000,000 steps (native).
- We have our own proved map: `lean/` (state (tail tag, k, n), halts when map sound; Lean proves only "orbit never stops ⇒ no halt").
