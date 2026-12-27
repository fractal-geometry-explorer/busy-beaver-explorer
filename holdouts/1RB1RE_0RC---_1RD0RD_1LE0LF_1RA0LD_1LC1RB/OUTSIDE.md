# What others know about 1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- busycoq pull request 127 proves a reduction: an abstract machine on run-length configurations (28 macro rules, otherwise one ordinary step), started from its INIT, reaches its halting case (`verify/M_1RB1RE_0RCHHH_1RD0RD_1LE0LF_1RA0LD_1LC1RB.v`).

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RE_0RCHHH_1RD0RD_1LE0LF_1RA0LD_1LC1RB.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RE_0RCHHH_1RD0RD_1LE0LF_1RA0LD_1LC1RB.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^19.1 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 4 longer or further statements are only in the file.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalSegCfg .mB0L ((0, .s0) :: []) (1 :: [])
stepOut_trans
    {c1 c2 : Cfg (Fin 2) (Fin 6)} (h1 : c1 [target_tm]⊢⁺ c2) (h2 : ∃ cfg', (c2 [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)) : ∃ cfg', (c1 [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
step_mB0L_loop
    (Lt : List (ℕ × Sep3)) (R : List ℕ) : (evalSegCfg .mB0L ((0, .s0) :: Lt) R) [target_tm]⊢⁺ evalSegCfg .mB0L Lt (1 :: R)
step_mB0L_1
    (R : List ℕ) : (evalSegCfg .mB0L [] R) [target_tm]⊢⁺ evalSegCfg .mDR ((0, .s0) :: []) (0 :: R)
step_mB0L_2
    (Lt : List (ℕ × Sep3)) (R : List ℕ) : (evalSegCfg .mB0L ((0, .s1) :: Lt) R) [target_tm]⊢⁺ evalSegCfg .mB00L Lt (1 :: R)
step_mB0L_3
    (Lt : List (ℕ × Sep3)) (R : List ℕ) : (evalSegCfg .mB0L ((0, .s2) :: Lt) R) [target_tm]⊢⁺ evalSegCfg .mDR ((0, .s0) :: Lt) (0 :: (1 :: R))
step_mB0L_4
    (Lt : List (ℕ × Sep3)) (R : List ℕ) : (evalSegCfg .mB0L ((1, .s0) :: Lt) R) [target_tm]⊢⁺ evalSegCfg .mBL ((0, .s0) :: Lt) (1 :: R)
step_mB0L_5
    (l2 : ℕ) (Lt : List (ℕ × Sep3)) (R : List ℕ) : (evalSegCfg .mB0L (((l2 + 2), .s0) :: Lt) R) [target_tm]⊢⁺ evalSegCfg .mBL (((l2 + 1), .s0) :: Lt) (1 :: R)
step_mB0L_6
    (Lt : List (ℕ × Sep3)) (R : List ℕ) : (evalSegCfg .mB0L ((1, .s1) :: Lt) R) [target_tm]⊢⁺ evalSegCfg .mBL ((0, .s1) :: Lt) (1 :: R)
step_mB0L_7
    (l2 : ℕ) (Lt : List (ℕ × Sep3)) (R : List ℕ) : (evalSegCfg .mB0L (((l2 + 2), .s1) :: Lt) R) [target_tm]⊢⁺ evalSegCfg .mBL (((l2 + 1), .s1) :: Lt) (1 :: R)
step_mB0L_8
    (Lt : List (ℕ × Sep3)) (R : List ℕ) : (evalSegCfg .mB0L ((1, .s2) :: Lt) R) [target_tm]⊢⁺ evalSegCfg .mBL ((0, .s2) :: Lt) (1 :: R)
step_mB0L_9
    (l2 : ℕ) (Lt : List (ℕ × Sep3)) (R : List ℕ) : (evalSegCfg .mB0L (((l2 + 2), .s2) :: Lt) R) [target_tm]⊢⁺ evalSegCfg .mBL (((l2 + 1), .s2) :: Lt) (1 :: R)
step_mB00L_10
    (L : List (ℕ × Sep3)) (R : List ℕ) : (evalSegCfg .mB00L L R) [target_tm]⊢⁺ evalSegCfg .mDR (bump1L L) (0 :: R)
step_mBL_11
    (R : List ℕ) : (evalSegCfg .mBL [] R) [target_tm]⊢⁺ evalSegCfg .mDR ((0, .s0) :: []) (0 :: R)
step_mBL_12
    (R : List ℕ) : (evalSegCfg .mBL ((0, .s0) :: []) R) [target_tm]⊢⁺ evalSegCfg .mAR [] (1 :: (push0R R))
step_mBL_13
    (lt2 : List (ℕ × Sep3)) (R : List ℕ) : (evalSegCfg .mBL ((0, .s0) :: ((0, .s0) :: lt2)) R) [target_tm]⊢⁺ evalSegCfg .mA0R lt2 (0 :: (0 :: (push0R R)))
step_mBL_14
    (lt2 : List (ℕ × Sep3)) (R : List ℕ) : (evalSegCfg .mBL ((0, .s0) :: ((0, .s1) :: lt2)) R) [target_tm]⊢⁺ evalSegCfg .mBL ((0, .s2) :: lt2) (push0R R)
step_mBL_15
    (lt2 : List (ℕ × Sep3)) (R : List ℕ) : (evalSegCfg .mBL ((0, .s0) :: ((0, .s2) :: lt2)) R) [target_tm]⊢⁺ evalSegCfg .mBL ((1, .s1) :: lt2) (push0R (push0R R))
step_mBL_16
    (l2 : ℕ) (lt2 : List (ℕ × Sep3)) (R : List ℕ) : (evalSegCfg .mBL ((0, .s0) :: (((l2 + 1), .s0) :: lt2)) R) [target_tm]⊢⁺ evalSegCfg .mAR ((l2, .s0) :: lt2) (0 :: (0 :: (push0R R)))
step_mBL_17
    (l2 : ℕ) (lt2 : List (ℕ × Sep3)) (R : List ℕ) : (evalSegCfg .mBL ((0, .s0) :: (((l2 + 1), .s1) :: lt2)) R) [target_tm]⊢⁺ evalSegCfg .mAR ((l2, .s1) :: lt2) (0 :: (0 :: (push0R R)))
step_mBL_18
    (l2 : ℕ) (lt2 : List (ℕ × Sep3)) (R : List ℕ) : (evalSegCfg .mBL ((0, .s0) :: (((l2 + 1), .s2) :: lt2)) R) [target_tm]⊢⁺ evalSegCfg .mAR ((l2, .s2) :: lt2) (0 :: (0 :: (push0R R)))
step_mBL_19
    (lt1 : List (ℕ × Sep3)) (R : List ℕ) : (evalSegCfg .mBL ((0, .s1) :: lt1) R) [target_tm]⊢⁺ evalSegCfg .mAR lt1 (1 :: (push0R R))
step_mBL_20
    (lt1 : List (ℕ × Sep3)) (R : List ℕ) : (evalSegCfg .mBL ((0, .s2) :: lt1) R) [target_tm]⊢⁺ evalSegCfg .mA0R lt1 (1 :: (push0R R))
step_mBL_21
    (lt1 : List (ℕ × Sep3)) : (evalSegCfg .mBL ((1, .s0) :: lt1) []) [target_tm]⊢⁺ evalSegCfg .mA0R ((0, .s0) :: lt1) []
step_mBL_22
    (lt1 : List (ℕ × Sep3)) (rt3 : List ℕ) : (evalSegCfg .mBL ((1, .s0) :: lt1) (0 :: rt3)) [target_tm]⊢⁺ evalSegCfg .mA0R ((0, .s0) :: lt1) (0 :: rt3)
step_mBL_23
    (lt1 : List (ℕ × Sep3)) (r3 : ℕ) (rt3 : List ℕ) : (evalSegCfg .mBL ((1, .s0) :: lt1) ((r3 + 1) :: rt3)) [target_tm]⊢⁺ evalSegCfg .mA0R ((0, .s0) :: lt1) ((r3 + 1) :: rt3)
step_mBL_24
    (l2 : ℕ) (lt1 : List (ℕ × Sep3)) : (evalSegCfg .mBL (((l2 + 2), .s0) :: lt1) []) [target_tm]⊢⁺ evalSegCfg .mA0R (((l2 + 1), .s0) :: lt1) []
step_mBL_25
    (l2 : ℕ) (lt1 : List (ℕ × Sep3)) (rt3 : List ℕ) : (evalSegCfg .mBL (((l2 + 2), .s0) :: lt1) (0 :: rt3)) [target_tm]⊢⁺ evalSegCfg .mA0R (((l2 + 1), .s0) :: lt1) (0 :: rt3)
step_mBL_26
    (l2 : ℕ) (lt1 : List (ℕ × Sep3)) (r3 : ℕ) (rt3 : List ℕ) : (evalSegCfg .mBL (((l2 + 2), .s0) :: lt1) ((r3 + 1) :: rt3)) [target_tm]⊢⁺ evalSegCfg .mA0R (((l2 + 1), .s0) :: lt1) ((r3 + 1) :: rt3)
step_mBL_27
    (lt1 : List (ℕ × Sep3)) : (evalSegCfg .mBL ((1, .s1) :: lt1) []) [target_tm]⊢⁺ evalSegCfg .mA0R ((0, .s1) :: lt1) []
step_mBL_28
    (lt1 : List (ℕ × Sep3)) (rt3 : List ℕ) : (evalSegCfg .mBL ((1, .s1) :: lt1) (0 :: rt3)) [target_tm]⊢⁺ evalSegCfg .mA0R ((0, .s1) :: lt1) (0 :: rt3)
step_mBL_29
    (lt1 : List (ℕ × Sep3)) (r3 : ℕ) (rt3 : List ℕ) : (evalSegCfg .mBL ((1, .s1) :: lt1) ((r3 + 1) :: rt3)) [target_tm]⊢⁺ evalSegCfg .mA0R ((0, .s1) :: lt1) ((r3 + 1) :: rt3)
step_mBL_30
    (l2 : ℕ) (lt1 : List (ℕ × Sep3)) : (evalSegCfg .mBL (((l2 + 2), .s1) :: lt1) []) [target_tm]⊢⁺ evalSegCfg .mA0R (((l2 + 1), .s1) :: lt1) []
step_mBL_31
    (l2 : ℕ) (lt1 : List (ℕ × Sep3)) (rt3 : List ℕ) : (evalSegCfg .mBL (((l2 + 2), .s1) :: lt1) (0 :: rt3)) [target_tm]⊢⁺ evalSegCfg .mA0R (((l2 + 1), .s1) :: lt1) (0 :: rt3)
step_mBL_32
    (l2 : ℕ) (lt1 : List (ℕ × Sep3)) (r3 : ℕ) (rt3 : List ℕ) : (evalSegCfg .mBL (((l2 + 2), .s1) :: lt1) ((r3 + 1) :: rt3)) [target_tm]⊢⁺ evalSegCfg .mA0R (((l2 + 1), .s1) :: lt1) ((r3 + 1) :: rt3)
step_mBL_33
    (lt1 : List (ℕ × Sep3)) : (evalSegCfg .mBL ((1, .s2) :: lt1) []) [target_tm]⊢⁺ evalSegCfg .mA0R ((0, .s2) :: lt1) []
step_mBL_34
    (lt1 : List (ℕ × Sep3)) (rt3 : List ℕ) : (evalSegCfg .mBL ((1, .s2) :: lt1) (0 :: rt3)) [target_tm]⊢⁺ evalSegCfg .mA0R ((0, .s2) :: lt1) (0 :: rt3)
step_mBL_35
    (lt1 : List (ℕ × Sep3)) (r3 : ℕ) (rt3 : List ℕ) : (evalSegCfg .mBL ((1, .s2) :: lt1) ((r3 + 1) :: rt3)) [target_tm]⊢⁺ evalSegCfg .mA0R ((0, .s2) :: lt1) ((r3 + 1) :: rt3)
step_mBL_36
    (l2 : ℕ) (lt1 : List (ℕ × Sep3)) : (evalSegCfg .mBL (((l2 + 2), .s2) :: lt1) []) [target_tm]⊢⁺ evalSegCfg .mA0R (((l2 + 1), .s2) :: lt1) []
step_mBL_37
    (l2 : ℕ) (lt1 : List (ℕ × Sep3)) (rt3 : List ℕ) : (evalSegCfg .mBL (((l2 + 2), .s2) :: lt1) (0 :: rt3)) [target_tm]⊢⁺ evalSegCfg .mA0R (((l2 + 1), .s2) :: lt1) (0 :: rt3)
step_mBL_38
    (l2 : ℕ) (lt1 : List (ℕ × Sep3)) (r3 : ℕ) (rt3 : List ℕ) : (evalSegCfg .mBL (((l2 + 2), .s2) :: lt1) ((r3 + 1) :: rt3)) [target_tm]⊢⁺ evalSegCfg .mA0R (((l2 + 1), .s2) :: lt1) ((r3 + 1) :: rt3)
step_mDR_39
    (L : List (ℕ × Sep3)) : (evalSegCfg .mDR L []) [target_tm]⊢⁺ evalSegCfg .mA0R (bump1L L) []
step_mDR_40
    (L : List (ℕ × Sep3)) : (evalSegCfg .mDR L (0 :: [])) [target_tm]⊢⁺ evalSegCfg .mDR (bump1L (bump1L L)) []
step_mDR_41
    (L : List (ℕ × Sep3)) (rt2 : List ℕ) : (evalSegCfg .mDR L (0 :: (0 :: rt2))) [target_tm]⊢⁺ evalSegCfg .mBL (bump1L L) (push0R rt2)
step_mDR_42
    (L : List (ℕ × Sep3)) (rt2 : List ℕ) : (evalSegCfg .mDR L (0 :: (1 :: rt2))) [target_tm]⊢⁺ evalSegCfg .mDR (bump1L (bump1L L)) (0 :: rt2)
step_mDR_43
    (L : List (ℕ × Sep3)) (r3 : ℕ) (rt2 : List ℕ) : (evalSegCfg .mDR L (0 :: ((r3 + 2) :: rt2))) [target_tm]⊢⁺ evalSegCfg .mDR (bump1L (bump1L L)) ((r3 + 1) :: rt2)
step_mDR_44_halt
    (L : List (ℕ × Sep3)) (rt1 : List ℕ) : ∃ cfg_h, ((evalSegCfg .mDR L (1 :: rt1)) [target_tm]⊢⁺ cfg_h) ∧ (step target_tm cfg_h).isNone
step_mDR_45
    (L : List (ℕ × Sep3)) (rt1 : List ℕ) : (evalSegCfg .mDR L (2 :: rt1)) [target_tm]⊢⁺ evalSegCfg .mA0R (bump1L L) (0 :: rt1)
step_mDR_46
    (L : List (ℕ × Sep3)) (r3 : ℕ) (rt1 : List ℕ) : (evalSegCfg .mDR L ((r3 + 3) :: rt1)) [target_tm]⊢⁺ evalSegCfg .mA0R (bump1L L) ((r3 + 1) :: rt1)
step_mAR_47
    (L : List (ℕ × Sep3)) : (evalSegCfg .mAR L []) [target_tm]⊢⁺ evalSegCfg .mB0L (bump1L L) []
step_mAR_48
    (L : List (ℕ × Sep3)) : (evalSegCfg .mAR L (0 :: [])) [target_tm]⊢⁺ evalSegCfg .mB00L L []
step_mAR_49
    (L : List (ℕ × Sep3)) (rt2 : List ℕ) : (evalSegCfg .mAR L (0 :: (0 :: rt2))) [target_tm]⊢⁺ evalSegCfg .mBL ((0, .s0) :: L) rt2
step_mAR_50
    (L : List (ℕ × Sep3)) (r2 : ℕ) (rt2 : List ℕ) : (evalSegCfg .mAR L (0 :: ((r2 + 1) :: rt2))) [target_tm]⊢⁺ evalSegCfg .mB00L L (r2 :: rt2)
step_mAR_51
    (L : List (ℕ × Sep3)) (rt1 : List ℕ) : (evalSegCfg .mAR L (1 :: rt1)) [target_tm]⊢⁺ evalSegCfg .mBL (bump1L (bump1L L)) rt1
step_mAR_52
    (L : List (ℕ × Sep3)) (r2 : ℕ) (rt1 : List ℕ) : (evalSegCfg .mAR L ((r2 + 2) :: rt1)) [target_tm]⊢⁺ evalSegCfg .mB0L (bump1L L) (r2 :: rt1)
step_mA0R_53
    (L : List (ℕ × Sep3)) : (evalSegCfg .mA0R L []) [target_tm]⊢⁺ evalSegCfg .mB0L ((0, .s0) :: L) []
step_mA0R_54
    (L : List (ℕ × Sep3)) : (evalSegCfg .mA0R L (0 :: [])) [target_tm]⊢⁺ evalSegCfg .mDR ((0, .s0) :: L) (0 :: [])
step_mA0R_55
    (L : List (ℕ × Sep3)) (rt2 : List ℕ) : (evalSegCfg .mA0R L (0 :: (0 :: rt2))) [target_tm]⊢⁺ evalSegCfg .mBL ((0, .s1) :: L) rt2
step_mA0R_56
    (L : List (ℕ × Sep3)) (r2 : ℕ) (rt2 : List ℕ) : (evalSegCfg .mA0R L (0 :: ((r2 + 1) :: rt2))) [target_tm]⊢⁺ evalSegCfg .mDR ((0, .s0) :: L) (0 :: (r2 :: rt2))
step_mA0R_57
    (L : List (ℕ × Sep3)) (rt1 : List ℕ) : (evalSegCfg .mA0R L (1 :: rt1)) [target_tm]⊢⁺ evalSegCfg .mBL ((1, .s0) :: L) rt1
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `A> 0 1` | 1 | 1 of 1 cells wrong, 35 times | `step_mDR_44_halt` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "No block of zeros gets a halting size": end of a case we reduce to. The shape is only the last step before the halt. Our proof has one direction: no halt unless the orbit reaches the named case. The shape is the tape at the end of such a case. That it halts was never in doubt; what is open is whether the orbit gets there.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 2160](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L2160): proved to halt together with `1LB1RD_1RC0RC_1LE0LA_0RB---_1RF0LC_1RD1RE`
- [verify/Eqv_v2.v, line 14270](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L14270): proved to halt together with `1RB0LE_1RC1RA_0RD---_1RE0RE_1LA0LF_1LD1RC`

## Wiki and community tracker

- Tracker class: Quadratic Mess.
- Newer tracker: Others have worked on it or discussed it. Close to a known machine with 3 entries changed. Built tapes halt at specific values tied to the machine's own orbit.
- Tracker: simulated to: 5.6e34 steps

## Used here

- DeepMind's map ran here for 19,922,943 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^20,000 steps (native).
