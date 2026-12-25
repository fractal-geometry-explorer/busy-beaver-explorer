# What others know about 1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LB_1RC0LA_1RDHHH_0RE1LD_1LF0RF_1LA1RB.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LB_1RC0LA_1RDHHH_0RE1LD_1LF0RF_1LA1RB.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^102.5 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
step_mAL_nil
    (R : List ℕ) : (evalSegCfg .mAL [] R) [target_tm]⊢⁺ evalSegCfg .mBR [.l0] R
step_mAL_0_nil
    (R : List ℕ) : (evalSegCfg .mAL [.l0] R) [target_tm]⊢⁺ evalSegCfg .mDR11 [] R
step_mAL_0_0
    (Ltt : List LTok) (R : List ℕ) : (evalSegCfg .mAL (.l0 :: .l0 :: Ltt) R) [target_tm]⊢⁺ evalSegCfg .mAL Ltt (push0R (push0R R))
step_mAL_0_1
    (Ltt : List LTok) (R : List ℕ) : (evalSegCfg .mAL (.l0 :: .l1 :: Ltt) R) [target_tm]⊢⁺ evalSegCfg .mDR11 (.l0 :: Ltt) R
step_mAL_0_2
    (Ltt : List LTok) (R : List ℕ) : (evalSegCfg .mAL (.l0 :: .l2 :: Ltt) R) [target_tm]⊢⁺ evalSegCfg .mDR11 (.l1 :: Ltt) R
step_mAL_1
    (Lt : List LTok) (R : List ℕ) : (evalSegCfg .mAL (.l1 :: Lt) R) [target_tm]⊢⁺ evalSegCfg .mBR (.l0 :: .l0 :: Lt) R
step_mAL_2
    (Lt : List LTok) (R : List ℕ) : (evalSegCfg .mAL (.l2 :: Lt) R) [target_tm]⊢⁺ evalSegCfg .mBR (.l0 :: .l1 :: Lt) R
step_mBR_nil
    (L : List LTok) : (evalSegCfg .mBR L []) [target_tm]⊢⁺ evalSegCfg .mDR11 L []
step_mBR_zero
    (L : List LTok) (Rt : List ℕ) : (evalSegCfg .mBR L (0 :: Rt)) [target_tm]⊢⁺ evalSegCfg .mAL L (push0R Rt)
step_mBR_one_halt
    (L : List LTok) (Rt : List ℕ) : ∃ cfg_h, ((evalSegCfg .mBR L (1 :: Rt)) [target_tm]⊢⁺ cfg_h) ∧ (step target_tm cfg_h).isNone
step_mBR_succ2
    (L : List LTok) (z : ℕ) (Rt : List ℕ) : (evalSegCfg .mBR L ((z + 2) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mDR11 L (z :: Rt)
step_mDR11_nil
    (L : List LTok) : (evalSegCfg .mDR11 L []) [target_tm]⊢⁺ evalSegCfg .mAL (.l0 :: .l0 :: L) [00]
step_mDR11_zero
    (L : List LTok) (Rt : List ℕ) : (evalSegCfg .mDR11 L (0 :: Rt)) [target_tm]⊢⁺ evalSegCfg .mDL L (0 :: 0 :: 0 :: Rt)
step_mDR11_one_nil
    (L : List LTok) : (evalSegCfg .mDR11 L [1]) [target_tm]⊢⁺ evalSegCfg .mAL (.l2 :: .l0 :: L) [0]
step_mDR11_one_zero
    (L : List LTok) (Rtt : List ℕ) : (evalSegCfg .mDR11 L (1 :: 0 :: Rtt)) [target_tm]⊢⁺ evalSegCfg .mBR (.l0 :: .l2 :: .l0 :: L) Rtt
step_mDR11_one_succ
    (L : List LTok) (z : ℕ) (Rtt : List ℕ) : (evalSegCfg .mDR11 L (1 :: (z + 1) :: Rtt)) [target_tm]⊢⁺ evalSegCfg .mAL (.l2 :: .l0 :: L) (0 :: z :: Rtt)
step_mDR11_succ2
    (L : List LTok) (z : ℕ) (Rt : List ℕ) : (evalSegCfg .mDR11 L ((z + 2) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mAL (.l0 :: .l0 :: L) (0 :: 0 :: z :: Rt)
step_mDL_nil
    (R : List ℕ) : (evalSegCfg .mDL [] (0 :: 0 :: 0 :: R)) [target_tm]⊢⁺ evalSegCfg .mBR [.l0] (0 :: R)
step_mDL_0
    (Lt : List LTok) (R : List ℕ) : (evalSegCfg .mDL (.l0 :: Lt) (0 :: 0 :: 0 :: R)) [target_tm]⊢⁺ evalSegCfg .mDL Lt (0 :: 0 :: 0 :: 0 :: R)
step_mDL_1
    (Lt : List LTok) (R : List ℕ) : (evalSegCfg .mDL (.l1 :: Lt) (0 :: 0 :: 0 :: R)) [target_tm]⊢⁺ evalSegCfg .mBR (.l0 :: .l2 :: Lt) (0 :: R)
step_mDL_2
    (Lt : List LTok) (R : List ℕ) : (evalSegCfg .mDL (.l2 :: Lt) (0 :: 0 :: 0 :: R)) [target_tm]⊢⁺ evalSegCfg .mDR11 (.l2 :: Lt) (push0R R)
stepOut_trans
    {c1 c2 : Cfg (Fin 2) (Fin 6)} (h1 : c1 [target_tm]⊢⁺ c2) (h2 : ∃ cfg', (c2 [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)) : ∃ cfg', (c1 [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
step_mDL_drain
    (L : List LTok) (Rt : List ℕ) (hN : NoAdj (Rt ++ [1])) : ∃ cfg', ((evalCfg (.mDL, L, 0 :: 0 :: 0 :: Rt)) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_step_sound
    (m : SegMode) (L : List LTok) (R : List ℕ) (hvalid : ValidSeg (m, L, R)) : ∃ cfg', ((evalCfg (m, L, R)) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_system_closed
    (s : SegState) (hvalid : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `B> 0 1` | 1 | 1 of 1 cells wrong, 33,964,191 times | `step_mBR_one_halt` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.

## Other repositories

- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m116](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m116) (9 files name this machine)

## Wiki and community tracker

- Tracker class: Skelet 1-like Class 1.
- Tracker: simulated to: 1.0e20 steps

## Used here

- DeepMind's map ran here for 553,648,127 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^19.9 steps (trusted).
- DeepMind states a deeper reach (10^102.5).
