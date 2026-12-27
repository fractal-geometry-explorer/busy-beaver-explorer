# What others know about 1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LF---_1LA0LE

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LFHHH_1LA0LE.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LFHHH_1LA0LE.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^11.4 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> ## 6. Full System Closure (`init_reaches_segmented_system`, `segmented_step_sound`)

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
tm_init
    (init []) [target_tm]⊢⁺ evalCfg (.mB1, [], [])
init_reaches_segmented_system
    ∃ s₀, ValidSeg s₀ ∧ ((init []) [target_tm]⊢⁺ evalCfg s₀)
tm_mB0_nil
    (L : List LFrame) : (evalCfg (.mB0, L, [])) [target_tm]⊢⁺ evalCfg (.mDL, incL L, [])
tm_mB0_r0_nil
    (L : List LFrame) : (evalCfg (.mB0, L, [0])) [target_tm]⊢⁺ evalCfg (.mDL, incL (incL L), [])
tm_mB0_rsucc
    (L : List LFrame) (r0 : ℕ) (R1 : List ℕ) : (evalCfg (.mB0, L, (r0 + 1) :: R1)) [target_tm]⊢⁺ evalCfg (.mDR, incL L, r0 :: R1)
tm_mB1_nil
    (L : List LFrame) : (evalCfg (.mB1, L, [])) [target_tm]⊢⁺ evalCfg (.mDL, .f1 0 :: L, [])
tm_mB1_rsucc
    (L : List LFrame) (r0 : ℕ) (R1 : List ℕ) : (evalCfg (.mB1, L, (r0 + 1) :: R1)) [target_tm]⊢⁺ evalCfg (.mDR, .f1 0 :: L, r0 :: R1)
tm_mB2_rsucc
    (L : List LFrame) (r0 : ℕ) (R1 : List ℕ) : (evalCfg (.mB2, L, (r0 + 1) :: R1)) [target_tm]⊢⁺ evalCfg (.mDR, .f2 0 :: L, r0 :: R1)
tm_mDR_rsucc
    (f : LFrame) (L1 : List LFrame) (r0 : ℕ) (R1 : List ℕ) : (evalCfg (.mDR, f :: L1, (r0 + 1) :: R1)) [target_tm]⊢⁺ evalCfg (.mB0, incL1 f :: L1, r0 :: R1)
tm_mDR_r0_nil
    (f : LFrame) (L1 : List LFrame) : (evalCfg (.mDR, f :: L1, [0])) [target_tm]⊢⁺ evalCfg (.mB0, incL1 f :: L1, [])
tm_mDR_f20_r0_0
    (L1 : List LFrame) (R2 : List ℕ) : (evalCfg (.mDR, .f2 0 :: L1, 0 :: 0 :: R2)) [target_tm]⊢⁺ evalCfg (.mB0, .f2 0 :: L1, 1 :: WordRunStack.bumpO R2)
tm_mDR_f20_r0_2
    (L1 : List LFrame) (R2 : List ℕ) : (evalCfg (.mDR, .f2 0 :: L1, 0 :: 2 :: R2)) [target_tm]⊢⁺ evalCfg (.mB0, .f2 0 :: L1, 1 :: 0 :: WordRunStack.bumpO R2)
tm_mDL_inc2
    (f : LFrame) (L1 : List LFrame) (R : List ℕ) : (evalCfg (.mDL, incL1 (incL1 f) :: L1, R)) [target_tm]⊢⁺ evalCfg (.mDL, f :: L1, 0 :: R)
tm_mDL_f20_halt
    (L1 : List LFrame) (R : List ℕ) : ∃ cfg', ((evalCfg (.mDL, .f2 0 :: L1, R)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
tm_mDL_f11
    (L1 : List LFrame) (R : List ℕ) : (evalCfg (.mDL, .f1 1 :: L1, R)) [target_tm]⊢⁺ evalCfg (.mDR, L1, 0 :: 0 :: R)
tm_mDL_f21
    (L1 : List LFrame) (R : List ℕ) : (evalCfg (.mDL, .f2 1 :: L1, R)) [target_tm]⊢⁺ evalCfg (.mB0, .f1 0 :: L1, 1 :: R)
tm_mDL_f10_nil
    (R : List ℕ) : (evalCfg (.mDL, [.f1 0], R)) [target_tm]⊢⁺ evalCfg (.mB1, [], 3 :: R)
tm_mDL_f10_f10
    (L2 : List LFrame) (R : List ℕ) : (evalCfg (.mDL, .f1 0 :: .f1 0 :: L2, R)) [target_tm]⊢⁺ evalCfg (.mEL, L2, 2 :: R)
tm_mDL_f10_f20_halt
    (L2 : List LFrame) (R : List ℕ) : ∃ cfg', ((evalCfg (.mDL, .f1 0 :: .f2 0 :: L2, R)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
tm_mDL_f10_f11
    (L2 : List LFrame) (R : List ℕ) : (evalCfg (.mDL, .f1 0 :: .f1 1 :: L2, R)) [target_tm]⊢⁺ evalCfg (.mB0, .f1 0 :: L2, 2 :: R)
tm_mDL_f10_f21
    (L2 : List LFrame) (R : List ℕ) : (evalCfg (.mDL, .f1 0 :: .f2 1 :: L2, R)) [target_tm]⊢⁺ evalCfg (.mB0, .f2 0 :: L2, 2 :: R)
tm_mDL_f10_f12
    (L2 : List LFrame) (R : List ℕ) : (evalCfg (.mDL, .f1 0 :: .f1 2 :: L2, R)) [target_tm]⊢⁺ evalCfg (.mB2, L2, 3 :: R)
tm_mDL_f10_f1ge3
    (d : ℕ) (L2 : List LFrame) (R : List ℕ) : (evalCfg (.mDL, .f1 0 :: .f1 (d + 3) :: L2, R)) [target_tm]⊢⁺ evalCfg (.mB1, .f1 d :: L2, 3 :: R)
tm_mEL_nil
    (R : List ℕ) : (evalCfg (.mEL, [], R)) [target_tm]⊢⁺ evalCfg (.mB1, [], 1 :: R)
tm_mEL_f10_one
    (L1 : List LFrame) (R : List ℕ) : (evalCfg (.mEL, .f1 0 :: L1, R)) [target_tm]⊢⁺ evalCfg (.mEL, L1, 0 :: R)
mEL_sweep_f1Zero
    (u : List Unit) (sfx : List LFrame) (R : List ℕ) : (evalCfg (.mEL, .f1 0 :: (f1ZeroList u ++ sfx), R)) [target_tm]⊢⁺ evalCfg (.mEL, sfx, zeroRList u (0 :: R))
tm_mEL_f20_halt
    (L1 : List LFrame) (R : List ℕ) : ∃ cfg', ((evalCfg (.mEL, .f2 0 :: L1, R)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
tm_mEL_f11
    (L1 : List LFrame) (R : List ℕ) : (evalCfg (.mEL, .f1 1 :: L1, R)) [target_tm]⊢⁺ evalCfg (.mB0, .f1 0 :: L1, 0 :: R)
tm_mEL_f21
    (L1 : List LFrame) (R : List ℕ) : (evalCfg (.mEL, .f2 1 :: L1, R)) [target_tm]⊢⁺ evalCfg (.mB0, .f2 0 :: L1, 0 :: R)
tm_mEL_f12
    (L1 : List LFrame) (R : List ℕ) : (evalCfg (.mEL, .f1 2 :: L1, R)) [target_tm]⊢⁺ evalCfg (.mB2, L1, 1 :: R)
tm_mEL_f1ge3
    (d : ℕ) (L1 : List LFrame) (R : List ℕ) : (evalCfg (.mEL, .f1 (d + 3) :: L1, R)) [target_tm]⊢⁺ evalCfg (.mB1, .f1 d :: L1, 1 :: R)
segmented_step_sound
    (s : SegState) (h : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
tm_mB0_r0_cons
    (L : List LFrame) (r1 : ℕ) (R2 : List ℕ) : (evalCfg (.mB0, L, 0 :: r1 :: R2)) [target_tm]⊢⁺ evalCfg (.mDL, L, (r1 + 1) :: R2)
tm_mDR_f10_r0_cons
    (L1 : List LFrame) (r1 : ℕ) (R2 : List ℕ) : (evalCfg (.mDR, .f1 0 :: L1, 0 :: r1 :: R2)) [target_tm]⊢⁺ evalCfg (.mB2, L1, (r1 + 2) :: R2)
tm_mDR_inc_r0_cons
    (f : LFrame) (L1 : List LFrame) (r1 : ℕ) (R2 : List ℕ) : (evalCfg (.mDR, incL1 f :: L1, 0 :: r1 :: R2)) [target_tm]⊢⁺ evalCfg (.mB1, f :: L1, (r1 + 2) :: R2)
segmented_system_closed
    (s : SegState) (h : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

- No tape obtained from: `tm_mDL_f20_halt`, `tm_mDL_f10_f20_halt`, `tm_mEL_f20_halt`. Read them in their file.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Cubic Mess.
- Newer tracker: Twin tables in the Cubic Mess class.
- Tracker: simulated to: 2.4e20 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^22.8 steps (trusted).
