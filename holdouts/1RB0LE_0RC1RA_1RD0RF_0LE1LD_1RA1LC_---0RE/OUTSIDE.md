# What others know about 1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_HHH0RE.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_HHH0RE.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^158.5 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
sweep_D_ones
    (a : ℕ) (restL restR : zB) : ((1 >> (oRunAux a +> restL)) <{{3}} restR) [target_tm]⊢⁺ (restL <{{3}} (1 >> (oRunAux a +> restR)))
enter_sweep_D
    (a dR : ℕ) (restL restR : zB) : ((1 >> (oRunAux a +> restL)) {{3}}> (1 >> (oRunAux dR +> restR))) [target_tm]⊢⁺ (restL <{{3}} (1 >> (1 >> (oRunAux (a + dR) +> restR))))
step_mBR_nil
    (L : List LTok) : (evalSegCfg .mBR L []) [target_tm]⊢⁺ evalSegCfg .mCR L []
step_mBR_r00
    (L : List LTok) (Rt : List RTok) : (evalSegCfg .mBR L ((0, false) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mBR (bumpL (bumpL L)) Rt
step_mBR_r01
    (L : List LTok) (Rt : List RTok) : (evalSegCfg .mBR L ((0, true) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mCR (bumpL (bumpL L)) Rt
step_mBR_r10
    (a : ℕ) (z : Sep4) (Lt : List LTok) (Rt : List RTok) : (evalSegCfg .mBR ((a + 1, z) :: Lt) ((1, false) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mBR (consL 1 .s1 (consL a z Lt)) Rt
step_mBR_r11
    (a : ℕ) (z : Sep4) (Lt : List LTok) (Rt : List RTok) : (evalSegCfg .mBR ((a + 1, z) :: Lt) ((1, true) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mCR (consL 1 .s1 (consL a z Lt)) Rt
step_mBR_r20
    (a : ℕ) (z : Sep4) (Lt : List LTok) (Rt : List RTok) : (evalSegCfg .mBR ((a + 1, z) :: Lt) ((2, false) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mDR (consL 0 .s0 (consL a z Lt)) (consR 0 true Rt)
step_mBR_rge3
    (a : ℕ) (z : Sep4) (Lt : List LTok) (d : ℕ) (Rt : List RTok) : (evalSegCfg .mBR ((a + 1, z) :: Lt) ((d + 3, false) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mDR (consL 0 .s0 (consL a z Lt)) (consR 0 false (consR d false Rt))
step_mCR_nil
    (L : List LTok) : (evalSegCfg .mCR L []) [target_tm]⊢⁺ evalSegCfg .mDR (consL 0 .s0 L) []
step_mCR_r0_halts
    (L : List LTok) (b : Bool) (Rt : List RTok) : ∃ cfg_h, ((evalSegCfg .mCR L ((0, b) :: Rt)) [target_tm]⊢⁺ cfg_h) ∧ (step target_tm cfg_h).isNone
step_mCR_r10_nil
    (L : List LTok) : (evalSegCfg .mCR L [(1, false)]) [target_tm]⊢⁺ evalSegCfg .mBR (consL 1 .s2 L) []
step_mCR_r10_r00
    (L : List LTok) (Rt2 : List RTok) : (evalSegCfg .mCR L ((1, false) :: (0, false) :: Rt2)) [target_tm]⊢⁺ evalSegCfg .mDR (consL 0 .s1 L) (consR 0 true Rt2)
step_mCR_r10_r01
    (L : List LTok) (Rt2 : List RTok) : (evalSegCfg .mCR L ((1, false) :: (0, true) :: Rt2)) [target_tm]⊢⁺ evalSegCfg .mDR (consL 0 .s0 (consL 1 .s1 (bumpL L))) Rt2
step_mCR_r10_rge1
    (L : List LTok) (d1 : ℕ) (b1 : Bool) (Rt2 : List RTok) : (evalSegCfg .mCR L ((1, false) :: (d1 + 1, b1) :: Rt2)) [target_tm]⊢⁺ evalSegCfg .mDR (consL 0 .s1 L) (consR 0 false (consR d1 b1 Rt2))
step_mCR_r11
    (L : List LTok) (Rt : List RTok) : (evalSegCfg .mCR L ((1, true) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mBR (consL 1 .s2 L) Rt
step_mCR_rge2
    (L : List LTok) (d : ℕ) (Rt : List RTok) : (evalSegCfg .mCR L ((d + 2, false) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mDR (consL 0 .s1 L) (consR d false Rt)
step_mDR_rnil
    (Lt : List LTok) : (evalSegCfg .mDR ((0, .s0) :: Lt) []) [target_tm]⊢⁺ evalSegCfg .mDR (bumpL Lt) [(0, false)]
step_mDR_lnil
    (dR : ℕ) (bR : Bool) (Rt : List RTok) : (evalSegCfg .mDR [] ((dR, bR) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mBR [(1, .s0)] ((dR, bR) :: Rt)
step_mDR_s1
    (a : ℕ) (Lt : List LTok) (dR : ℕ) (bR : Bool) (Rt : List RTok) : (evalSegCfg .mDR ((a, .s1) :: Lt) ((dR, bR) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mBR (bumpL (bumpL Lt)) (consR (a + dR + 1) bR Rt)
step_mDR_s2
    (a : ℕ) (Lt : List LTok) (dR : ℕ) (bR : Bool) (Rt : List RTok) : (evalSegCfg .mDR ((a, .s2) :: Lt) ((dR, bR) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mBR (consL 1 .s0 Lt) (consR (a + dR + 1) bR Rt)
step_mDR_s3
    (a : ℕ) (Lt : List LTok) (dR : ℕ) (bR : Bool) (Rt : List RTok) : (evalSegCfg .mDR ((a, .s3) :: Lt) ((dR, bR) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mBR (consL 1 .s1 Lt) (consR (a + dR + 1) bR Rt)
step_mDR_s0_nil
    (a : ℕ) (dR : ℕ) (bR : Bool) (Rt : List RTok) : (evalSegCfg .mDR [(a, .s0)] ((dR, bR) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mBR [(1, .s0)] (consR (a + dR + 1) bR Rt)
step_mDR_s0_a0
    (a : ℕ) (z2 : Sep4) (Lt2 : List LTok) (dR : ℕ) (bR : Bool) (Rt : List RTok) : (evalSegCfg .mDR ((a, .s0) :: (0, z2) :: Lt2) ((dR, bR) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mDR (decSep z2 Lt2) (consR 0 false (consR (a + dR + 1) bR Rt))
step_mDR_s0_a1
    (a : ℕ) (z2 : Sep4) (hz2 : z2 ≠ .s3) (Lt2 : List LTok) (dR : ℕ) (bR : Bool) (Rt : List RTok) : (evalSegCfg .mDR ((a, .s0) :: (1, z2) :: Lt2) ((dR, bR) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mDR (consL 0 (incSep z2) Lt2) (consR 0 false (consR (a + dR) bR Rt))
step_mDR_s0_ge2
    (a a3 : ℕ) (z2 : Sep4) (Lt2 : List LTok) (dR : ℕ) (bR : Bool) (Rt : List RTok) : (evalSegCfg .mDR ((a, .s0) :: (a3 + 2, z2) :: Lt2) ((dR, bR) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mDR (consL 0 .s0 (consL a3 z2 Lt2)) (consR 0 false (consR (a + dR) bR Rt))
step_mBR_ind
    (L : List LTok) (R : List RTok) (hv : ValidSeg (.mBR, L, R)) : ∃ cfg', ((evalSegCfg .mBR L R) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_step_sound
    (m : SegMode) (L : List LTok) (R : List RTok) (hv : ValidSeg (m, L, R)) : ∃ cfg', ((evalSegCfg m L R) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_system_closed
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `C> 1 0` | 1 | 1 of 1 cells wrong, 24,991,829 times | `step_mCR_r0_halts` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Chaotic Bell Class 1.
- Newer tracker: Several tables share one chaotic Bell orbit. The interior is chaotic.
- Tracker: simulated to: 1.8e13 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^185.0 steps (trusted).
- Our own model ran deeper, a run that the ledger does not count: 10^553 cells of tape without a halt (`README.md`, computed; `tools/outside/our_depths.json`).
