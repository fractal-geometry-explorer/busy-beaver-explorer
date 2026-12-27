# What others know about 1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RF_1LC0RA_1LD1LB_0LEHHH_1LA0LA_1RE1LD.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0RF_1LC0RA_1LD1LB_0LEHHH_1LA0LA_1RE1LD.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^18.9 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 4 longer or further statements are only in the file.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalSegCfg .mCL (0 :: []) ((0, .s0) :: [])
stepOut_trans
    {c1 c2 : Cfg (Fin 2) (Fin 6)} (h1 : c1 [target_tm]⊢⁺ c2) (h2 : ∃ cfg', (c2 [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)) : ∃ cfg', (c1 [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
step_mCL_1
    (R : List (ℕ × Sep3)) : (evalSegCfg .mCL [] R) [target_tm]⊢⁺ evalSegCfg .mEL0 [] (bump1R R)
step_mCL_2
    (R : List (ℕ × Sep3)) : (evalSegCfg .mCL (0 :: []) R) [target_tm]⊢⁺ evalSegCfg .mCL [] (bump1R (bump1R R))
step_mCL_3
    (lt2 : List ℕ) (R : List (ℕ × Sep3)) : (evalSegCfg .mCL (0 :: (0 :: lt2)) R) [target_tm]⊢⁺ evalSegCfg .mAR (push0L lt2) (bump1R R)
step_mCL_4
    (lt2 : List ℕ) (R : List (ℕ × Sep3)) : (evalSegCfg .mCL (0 :: (1 :: lt2)) R) [target_tm]⊢⁺ evalSegCfg .mCL (0 :: lt2) (bump1R (bump1R R))
step_mCL_5
    (l3 : ℕ) (lt2 : List ℕ) (R : List (ℕ × Sep3)) : (evalSegCfg .mCL (0 :: ((l3 + 2) :: lt2)) R) [target_tm]⊢⁺ evalSegCfg .mCL ((l3 + 1) :: lt2) (bump1R (bump1R R))
step_mCL_6_halt
    (lt1 : List ℕ) (R : List (ℕ × Sep3)) : ∃ cfg_h, ((evalSegCfg .mCL (1 :: lt1) R) [target_tm]⊢⁺ cfg_h) ∧ (step target_tm cfg_h).isNone
step_mCL_7
    (lt1 : List ℕ) (R : List (ℕ × Sep3)) : (evalSegCfg .mCL (2 :: lt1) R) [target_tm]⊢⁺ evalSegCfg .mEL0 (0 :: lt1) (bump1R R)
step_mCL_8
    (l3 : ℕ) (lt1 : List ℕ) (R : List (ℕ × Sep3)) : (evalSegCfg .mCL ((l3 + 3) :: lt1) R) [target_tm]⊢⁺ evalSegCfg .mEL0 ((l3 + 1) :: lt1) (bump1R R)
step_mEL_9
    (R : List (ℕ × Sep3)) : (evalSegCfg .mEL [] R) [target_tm]⊢⁺ evalSegCfg .mAR0 [] (bump1R R)
step_mEL_10
    (R : List (ℕ × Sep3)) : (evalSegCfg .mEL (0 :: []) R) [target_tm]⊢⁺ evalSegCfg .mAR00 [] R
step_mEL_11
    (lt2 : List ℕ) (R : List (ℕ × Sep3)) : (evalSegCfg .mEL (0 :: (0 :: lt2)) R) [target_tm]⊢⁺ evalSegCfg .mAR lt2 ((0, .s0) :: R)
step_mEL_12
    (l2 : ℕ) (lt2 : List ℕ) (R : List (ℕ × Sep3)) : (evalSegCfg .mEL (0 :: ((l2 + 1) :: lt2)) R) [target_tm]⊢⁺ evalSegCfg .mAR00 (l2 :: lt2) R
step_mEL_13
    (lt1 : List ℕ) (R : List (ℕ × Sep3)) : (evalSegCfg .mEL (1 :: lt1) R) [target_tm]⊢⁺ evalSegCfg .mAR lt1 (bump1R (bump1R R))
step_mEL_14
    (l2 : ℕ) (lt1 : List ℕ) (R : List (ℕ × Sep3)) : (evalSegCfg .mEL ((l2 + 2) :: lt1) R) [target_tm]⊢⁺ evalSegCfg .mAR0 (l2 :: lt1) (bump1R R)
step_mEL0_15
    (R : List (ℕ × Sep3)) : (evalSegCfg .mEL0 [] R) [target_tm]⊢⁺ evalSegCfg .mAR0 [] ((0, .s0) :: R)
step_mEL0_16
    (R : List (ℕ × Sep3)) : (evalSegCfg .mEL0 (0 :: []) R) [target_tm]⊢⁺ evalSegCfg .mCL (0 :: []) ((0, .s0) :: R)
step_mEL0_17
    (lt2 : List ℕ) (R : List (ℕ × Sep3)) : (evalSegCfg .mEL0 (0 :: (0 :: lt2)) R) [target_tm]⊢⁺ evalSegCfg .mAR lt2 ((0, .s1) :: R)
step_mEL0_18
    (l2 : ℕ) (lt2 : List ℕ) (R : List (ℕ × Sep3)) : (evalSegCfg .mEL0 (0 :: ((l2 + 1) :: lt2)) R) [target_tm]⊢⁺ evalSegCfg .mCL (0 :: (l2 :: lt2)) ((0, .s0) :: R)
step_mEL0_19
    (lt1 : List ℕ) (R : List (ℕ × Sep3)) : (evalSegCfg .mEL0 (1 :: lt1) R) [target_tm]⊢⁺ evalSegCfg .mAR lt1 ((1, .s0) :: R)
step_mEL0_20
    (l2 : ℕ) (lt1 : List ℕ) (R : List (ℕ × Sep3)) : (evalSegCfg .mEL0 ((l2 + 2) :: lt1) R) [target_tm]⊢⁺ evalSegCfg .mAR0 (l2 :: lt1) ((0, .s0) :: R)
step_mAR_21
    (L : List ℕ) : (evalSegCfg .mAR L []) [target_tm]⊢⁺ evalSegCfg .mCL (0 :: L) ((0, .s0) :: [])
step_mAR_22
    (L : List ℕ) : (evalSegCfg .mAR L ((0, .s0) :: [])) [target_tm]⊢⁺ evalSegCfg .mEL (1 :: (push0L L)) []
step_mAR_23
    (L : List ℕ) (rt2 : List (ℕ × Sep3)) : (evalSegCfg .mAR L ((0, .s0) :: ((0, .s0) :: rt2))) [target_tm]⊢⁺ evalSegCfg .mEL0 (0 :: (0 :: (push0L L))) rt2
step_mAR_24
    (L : List ℕ) (rt2 : List (ℕ × Sep3)) : (evalSegCfg .mAR L ((0, .s0) :: ((0, .s1) :: rt2))) [target_tm]⊢⁺ evalSegCfg .mAR (push0L L) ((0, .s2) :: rt2)
step_mAR_25
    (L : List ℕ) (rt2 : List (ℕ × Sep3)) : (evalSegCfg .mAR L ((0, .s0) :: ((0, .s2) :: rt2))) [target_tm]⊢⁺ evalSegCfg .mAR (push0L (push0L L)) ((1, .s1) :: rt2)
step_mAR_26
    (L : List ℕ) (r2 : ℕ) (rt2 : List (ℕ × Sep3)) : (evalSegCfg .mAR L ((0, .s0) :: (((r2 + 1), .s0) :: rt2))) [target_tm]⊢⁺ evalSegCfg .mEL (0 :: (0 :: (push0L L))) ((r2, .s0) :: rt2)
step_mAR_27
    (L : List ℕ) (r2 : ℕ) (rt2 : List (ℕ × Sep3)) : (evalSegCfg .mAR L ((0, .s0) :: (((r2 + 1), .s1) :: rt2))) [target_tm]⊢⁺ evalSegCfg .mEL (0 :: (0 :: (push0L L))) ((r2, .s1) :: rt2)
step_mAR_28
    (L : List ℕ) (r2 : ℕ) (rt2 : List (ℕ × Sep3)) : (evalSegCfg .mAR L ((0, .s0) :: (((r2 + 1), .s2) :: rt2))) [target_tm]⊢⁺ evalSegCfg .mEL (0 :: (0 :: (push0L L))) ((r2, .s2) :: rt2)
step_mAR_29
    (L : List ℕ) (rt1 : List (ℕ × Sep3)) : (evalSegCfg .mAR L ((0, .s1) :: rt1)) [target_tm]⊢⁺ evalSegCfg .mEL (1 :: (push0L L)) rt1
step_mAR_30
    (L : List ℕ) (rt1 : List (ℕ × Sep3)) : (evalSegCfg .mAR L ((0, .s2) :: rt1)) [target_tm]⊢⁺ evalSegCfg .mEL0 (1 :: (push0L L)) rt1
step_mAR_31
    (rt1 : List (ℕ × Sep3)) : (evalSegCfg .mAR [] ((1, .s0) :: rt1)) [target_tm]⊢⁺ evalSegCfg .mEL0 [] ((0, .s0) :: rt1)
step_mAR_32
    (lt3 : List ℕ) (rt1 : List (ℕ × Sep3)) : (evalSegCfg .mAR (0 :: lt3) ((1, .s0) :: rt1)) [target_tm]⊢⁺ evalSegCfg .mEL0 (0 :: lt3) ((0, .s0) :: rt1)
step_mAR_33
    (l3 : ℕ) (lt3 : List ℕ) (rt1 : List (ℕ × Sep3)) : (evalSegCfg .mAR ((l3 + 1) :: lt3) ((1, .s0) :: rt1)) [target_tm]⊢⁺ evalSegCfg .mEL0 ((l3 + 1) :: lt3) ((0, .s0) :: rt1)
step_mAR_34
    (r2 : ℕ) (rt1 : List (ℕ × Sep3)) : (evalSegCfg .mAR [] (((r2 + 2), .s0) :: rt1)) [target_tm]⊢⁺ evalSegCfg .mEL0 [] (((r2 + 1), .s0) :: rt1)
step_mAR_35
    (lt3 : List ℕ) (r2 : ℕ) (rt1 : List (ℕ × Sep3)) : (evalSegCfg .mAR (0 :: lt3) (((r2 + 2), .s0) :: rt1)) [target_tm]⊢⁺ evalSegCfg .mEL0 (0 :: lt3) (((r2 + 1), .s0) :: rt1)
step_mAR_36
    (l3 : ℕ) (lt3 : List ℕ) (r2 : ℕ) (rt1 : List (ℕ × Sep3)) : (evalSegCfg .mAR ((l3 + 1) :: lt3) (((r2 + 2), .s0) :: rt1)) [target_tm]⊢⁺ evalSegCfg .mEL0 ((l3 + 1) :: lt3) (((r2 + 1), .s0) :: rt1)
step_mAR_37
    (rt1 : List (ℕ × Sep3)) : (evalSegCfg .mAR [] ((1, .s1) :: rt1)) [target_tm]⊢⁺ evalSegCfg .mEL0 [] ((0, .s1) :: rt1)
step_mAR_38
    (lt3 : List ℕ) (rt1 : List (ℕ × Sep3)) : (evalSegCfg .mAR (0 :: lt3) ((1, .s1) :: rt1)) [target_tm]⊢⁺ evalSegCfg .mEL0 (0 :: lt3) ((0, .s1) :: rt1)
step_mAR_39
    (l3 : ℕ) (lt3 : List ℕ) (rt1 : List (ℕ × Sep3)) : (evalSegCfg .mAR ((l3 + 1) :: lt3) ((1, .s1) :: rt1)) [target_tm]⊢⁺ evalSegCfg .mEL0 ((l3 + 1) :: lt3) ((0, .s1) :: rt1)
step_mAR_40
    (r2 : ℕ) (rt1 : List (ℕ × Sep3)) : (evalSegCfg .mAR [] (((r2 + 2), .s1) :: rt1)) [target_tm]⊢⁺ evalSegCfg .mEL0 [] (((r2 + 1), .s1) :: rt1)
step_mAR_41
    (lt3 : List ℕ) (r2 : ℕ) (rt1 : List (ℕ × Sep3)) : (evalSegCfg .mAR (0 :: lt3) (((r2 + 2), .s1) :: rt1)) [target_tm]⊢⁺ evalSegCfg .mEL0 (0 :: lt3) (((r2 + 1), .s1) :: rt1)
step_mAR_42
    (l3 : ℕ) (lt3 : List ℕ) (r2 : ℕ) (rt1 : List (ℕ × Sep3)) : (evalSegCfg .mAR ((l3 + 1) :: lt3) (((r2 + 2), .s1) :: rt1)) [target_tm]⊢⁺ evalSegCfg .mEL0 ((l3 + 1) :: lt3) (((r2 + 1), .s1) :: rt1)
step_mAR_43
    (rt1 : List (ℕ × Sep3)) : (evalSegCfg .mAR [] ((1, .s2) :: rt1)) [target_tm]⊢⁺ evalSegCfg .mEL0 [] ((0, .s2) :: rt1)
step_mAR_44
    (lt3 : List ℕ) (rt1 : List (ℕ × Sep3)) : (evalSegCfg .mAR (0 :: lt3) ((1, .s2) :: rt1)) [target_tm]⊢⁺ evalSegCfg .mEL0 (0 :: lt3) ((0, .s2) :: rt1)
step_mAR_45
    (l3 : ℕ) (lt3 : List ℕ) (rt1 : List (ℕ × Sep3)) : (evalSegCfg .mAR ((l3 + 1) :: lt3) ((1, .s2) :: rt1)) [target_tm]⊢⁺ evalSegCfg .mEL0 ((l3 + 1) :: lt3) ((0, .s2) :: rt1)
step_mAR_46
    (r2 : ℕ) (rt1 : List (ℕ × Sep3)) : (evalSegCfg .mAR [] (((r2 + 2), .s2) :: rt1)) [target_tm]⊢⁺ evalSegCfg .mEL0 [] (((r2 + 1), .s2) :: rt1)
step_mAR_47
    (lt3 : List ℕ) (r2 : ℕ) (rt1 : List (ℕ × Sep3)) : (evalSegCfg .mAR (0 :: lt3) (((r2 + 2), .s2) :: rt1)) [target_tm]⊢⁺ evalSegCfg .mEL0 (0 :: lt3) (((r2 + 1), .s2) :: rt1)
step_mAR_48
    (l3 : ℕ) (lt3 : List ℕ) (r2 : ℕ) (rt1 : List (ℕ × Sep3)) : (evalSegCfg .mAR ((l3 + 1) :: lt3) (((r2 + 2), .s2) :: rt1)) [target_tm]⊢⁺ evalSegCfg .mEL0 ((l3 + 1) :: lt3) (((r2 + 1), .s2) :: rt1)
step_mAR0_loop
    (L : List ℕ) (Rt : List (ℕ × Sep3)) : (evalSegCfg .mAR0 L ((0, .s0) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mAR0 (1 :: L) Rt
step_mAR0_49
    (L : List ℕ) : (evalSegCfg .mAR0 L []) [target_tm]⊢⁺ evalSegCfg .mCL (0 :: L) ((0, .s0) :: [])
step_mAR0_50
    (L : List ℕ) (Rt : List (ℕ × Sep3)) : (evalSegCfg .mAR0 L ((0, .s1) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mAR00 (1 :: L) Rt
step_mAR0_51
    (L : List ℕ) (Rt : List (ℕ × Sep3)) : (evalSegCfg .mAR0 L ((0, .s2) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mCL (0 :: (1 :: L)) ((0, .s0) :: Rt)
step_mAR0_52
    (L : List ℕ) (Rt : List (ℕ × Sep3)) : (evalSegCfg .mAR0 L ((1, .s0) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mAR (1 :: L) ((0, .s0) :: Rt)
step_mAR0_53
    (L : List ℕ) (r2 : ℕ) (Rt : List (ℕ × Sep3)) : (evalSegCfg .mAR0 L (((r2 + 2), .s0) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mAR (1 :: L) (((r2 + 1), .s0) :: Rt)
step_mAR0_54
    (L : List ℕ) (Rt : List (ℕ × Sep3)) : (evalSegCfg .mAR0 L ((1, .s1) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mAR (1 :: L) ((0, .s1) :: Rt)
step_mAR0_55
    (L : List ℕ) (r2 : ℕ) (Rt : List (ℕ × Sep3)) : (evalSegCfg .mAR0 L (((r2 + 2), .s1) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mAR (1 :: L) (((r2 + 1), .s1) :: Rt)
step_mAR0_56
    (L : List ℕ) (Rt : List (ℕ × Sep3)) : (evalSegCfg .mAR0 L ((1, .s2) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mAR (1 :: L) ((0, .s2) :: Rt)
step_mAR0_57
    (L : List ℕ) (r2 : ℕ) (Rt : List (ℕ × Sep3)) : (evalSegCfg .mAR0 L (((r2 + 2), .s2) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mAR (1 :: L) (((r2 + 1), .s2) :: Rt)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `1 C> 0` | 1 | 1 of 1 cells wrong, 66 times | `step_mCL_6_halt` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "No block of zeros gets a halting size": end of a case we reduce to. The shape is only the last step before the halt. Our proof has one direction: no halt unless the orbit reaches the named case. The shape is the tape at the end of such a case. That it halts was never in doubt; what is open is whether the orbit gets there.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.

## Other repositories

- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m42](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m42) (3 files name this machine)

## Wiki and community tracker

- Tracker class: Quadratic Mess.
- Newer tracker: Close to a known machine with 3 entries changed. Built tapes halt at specific values tied to the machine's own orbit.
- Tracker: simulated to: 1.9e36 steps

## Used here

- DeepMind's map ran here for 27,262,975 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^20,000 steps (native).
