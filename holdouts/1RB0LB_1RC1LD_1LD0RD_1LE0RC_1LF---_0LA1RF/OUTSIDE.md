# What others know about 1RB0LB_1RC1LD_1LD0RD_1LE0RC_1LF---_0LA1RF

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LB_1RC1LD_1LD0RD_1LE0RC_1LFHHH_0LA1RF.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LB_1RC1LD_1LD0RD_1LE0RC_1LFHHH_0LA1RF.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^90.6 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
step_mAL_nil
    (R : List ℕ) : (evalSegCfg .mAL [] R) [anchor_tm]⊢⁺ evalSegCfg .mBR [.l0] R
step_mAL_0_nil
    (R : List ℕ) : (evalSegCfg .mAL [.l0] R) [anchor_tm]⊢⁺ evalSegCfg .mDR11 [] R
step_mAL_0_0
    (Ltt : List LTok) (R : List ℕ) : (evalSegCfg .mAL (.l0 :: .l0 :: Ltt) R) [anchor_tm]⊢⁺ evalSegCfg .mAL Ltt (push0R (push0R R))
step_mAL_0_1
    (Ltt : List LTok) (R : List ℕ) : (evalSegCfg .mAL (.l0 :: .l1 :: Ltt) R) [anchor_tm]⊢⁺ evalSegCfg .mDR11 (.l0 :: Ltt) R
step_mAL_0_2
    (Ltt : List LTok) (R : List ℕ) : (evalSegCfg .mAL (.l0 :: .l2 :: Ltt) R) [anchor_tm]⊢⁺ evalSegCfg .mDR11 (.l1 :: Ltt) R
step_mAL_1
    (Lt : List LTok) (R : List ℕ) : (evalSegCfg .mAL (.l1 :: Lt) R) [anchor_tm]⊢⁺ evalSegCfg .mBR (.l0 :: .l0 :: Lt) R
step_mAL_2
    (Lt : List LTok) (R : List ℕ) : (evalSegCfg .mAL (.l2 :: Lt) R) [anchor_tm]⊢⁺ evalSegCfg .mBR (.l0 :: .l1 :: Lt) R
step_mBR_nil
    (L : List LTok) : (evalSegCfg .mBR L []) [anchor_tm]⊢⁺ evalSegCfg .mDR11 L []
step_mBR_zero
    (L : List LTok) (Rt : List ℕ) : (evalSegCfg .mBR L (0 :: Rt)) [anchor_tm]⊢⁺ evalSegCfg .mAL L (push0R Rt)
step_mBR_one_halt
    (L : List LTok) (Rt : List ℕ) : ∃ cfg_h, ((evalSegCfg .mBR L (1 :: Rt)) [anchor_tm]⊢⁺ cfg_h) ∧ (step anchor_tm cfg_h).isNone
step_mBR_succ2
    (L : List LTok) (z : ℕ) (Rt : List ℕ) : (evalSegCfg .mBR L ((z + 2) :: Rt)) [anchor_tm]⊢⁺ evalSegCfg .mDR11 L (z :: Rt)
step_mDR11_nil
    (L : List LTok) : (evalSegCfg .mDR11 L []) [anchor_tm]⊢⁺ evalSegCfg .mAL (.l0 :: .l0 :: L) [00]
step_mDR11_zero
    (L : List LTok) (Rt : List ℕ) : (evalSegCfg .mDR11 L (0 :: Rt)) [anchor_tm]⊢⁺ evalSegCfg .mDL L (0 :: 0 :: 0 :: Rt)
step_mDR11_one_nil
    (L : List LTok) : (evalSegCfg .mDR11 L [1]) [anchor_tm]⊢⁺ evalSegCfg .mAL (.l2 :: .l0 :: L) [0]
step_mDR11_one_zero
    (L : List LTok) (Rtt : List ℕ) : (evalSegCfg .mDR11 L (1 :: 0 :: Rtt)) [anchor_tm]⊢⁺ evalSegCfg .mBR (.l0 :: .l2 :: .l0 :: L) Rtt
step_mDR11_one_succ
    (L : List LTok) (z : ℕ) (Rtt : List ℕ) : (evalSegCfg .mDR11 L (1 :: (z + 1) :: Rtt)) [anchor_tm]⊢⁺ evalSegCfg .mAL (.l2 :: .l0 :: L) (0 :: z :: Rtt)
step_mDR11_succ2
    (L : List LTok) (z : ℕ) (Rt : List ℕ) : (evalSegCfg .mDR11 L ((z + 2) :: Rt)) [anchor_tm]⊢⁺ evalSegCfg .mAL (.l0 :: .l0 :: L) (0 :: 0 :: z :: Rt)
step_mDL_nil
    (R : List ℕ) : (evalSegCfg .mDL [] (0 :: 0 :: 0 :: R)) [anchor_tm]⊢⁺ evalSegCfg .mBR [.l0] (0 :: R)
step_mDL_0
    (Lt : List LTok) (R : List ℕ) : (evalSegCfg .mDL (.l0 :: Lt) (0 :: 0 :: 0 :: R)) [anchor_tm]⊢⁺ evalSegCfg .mDL Lt (0 :: 0 :: 0 :: 0 :: R)
step_mDL_1
    (Lt : List LTok) (R : List ℕ) : (evalSegCfg .mDL (.l1 :: Lt) (0 :: 0 :: 0 :: R)) [anchor_tm]⊢⁺ evalSegCfg .mBR (.l0 :: .l2 :: Lt) (0 :: R)
step_mDL_2
    (Lt : List LTok) (R : List ℕ) : (evalSegCfg .mDL (.l2 :: Lt) (0 :: 0 :: 0 :: R)) [anchor_tm]⊢⁺ evalSegCfg .mDR11 (.l2 :: Lt) (push0R R)
stepOut_trans
    {c1 c2 : Cfg (Fin 2) (Fin 6)} (h1 : c1 [anchor_tm]⊢⁺ c2) (h2 : ∃ cfg', (c2 [anchor_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = anchor_evalCfg s') ∨ (step anchor_tm cfg').isNone)) : ∃ cfg', (c1 [anchor_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = anchor_evalCfg s') ∨ (step anchor_tm cfg').isNone)
step_mDL_drain
    (L : List LTok) (Rt : List ℕ) (hN : NoAdj (Rt ++ [1])) : ∃ cfg', ((anchor_evalCfg (.mDL, L, 0 :: 0 :: 0 :: Rt)) [anchor_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = anchor_evalCfg s') ∨ (step anchor_tm cfg').isNone)
anchor_segmented_step_sound
    (m : SegMode) (L : List LTok) (R : List ℕ) (hvalid : ValidSeg (m, L, R)) : ∃ cfg', ((anchor_evalCfg (m, L, R)) [anchor_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = anchor_evalCfg s') ∨ (step anchor_tm cfg').isNone)
enc_multiStep_conj_eq
    {M' M : Machine (Fin 2) (Fin 6)} {σ : Fin 6 → Fin 6} {f : Bool} (h : TableIso M' M σ f) (n : ℕ) (c : Cfg (Fin 2) (Fin 6)) : multiStep M' (conjCfg σ f c) n = (multiStep M c n).map (conjCfg σ f)
segmented_step_sound
    (s : SegState) (hs : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
anchor_segmented_system_closed
    (s : SegState) (hvalid : ValidSeg s) : ∃ cfg', ((anchor_evalCfg s) [anchor_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = anchor_evalCfg s') ∨ (step anchor_tm cfg').isNone)
segmented_system_closed
    (s : SegState) (hs : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `1 D> 0` | 1 | 1 of 1 cells wrong, 33,965,231 times | `step_mBR_one_halt` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 6940](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L6940): proved to halt together with `1RB1LC_1LC0RC_1LD0RB_1LE---_0LF1RE_1RA0LA`
- [verify/Eqv_v2.v, line 7410](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L7410): proved to halt together with `1LB0RF_1LC---_0LD1RC_1RE0LE_1RF1LA_1LA0RA`
- [verify/Eqv_v2.v, line 8280](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L8280): proved to halt together with `1LB---_0LC1RB_1RD0LD_1RE1LF_1LF0RF_1LA0RE`

## Wiki and community tracker

- Tracker class: Skelet 1-like Class 1.
- Tracker: simulated to: 1.0e20 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^19.7 steps (trusted).
- DeepMind states a deeper reach (10^90.6).
