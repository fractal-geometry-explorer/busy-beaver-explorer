# What others know about 1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1RF

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LC_1RC1RA_1RD0RF_0LEHHH_1LA1LE_0RA1RF.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LC_1RC1RA_1RD0RF_0LEHHH_1LA1LE_0RA1RF.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^2.1 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalSegCfg .mBR [(0, false)] []
step_mEL_nil
    (R : List (ℕ × ℕ)) : (evalSegCfg .mEL [] R) [target_tm]⊢⁺ evalSegCfg .mAL [] (bumpR R)
step_mEL_0_false
    (L : List (ℕ × Bool)) (R : List (ℕ × ℕ)) : (evalSegCfg .mEL ((0, false) :: L) R) [target_tm]⊢⁺ evalSegCfg .mAL L (bumpR (bumpR R))
step_mEL_0_true
    (L : List (ℕ × Bool)) (R : List (ℕ × ℕ)) : (evalSegCfg .mEL ((0, true) :: L) R) [target_tm]⊢⁺ evalSegCfg .mBR (bumpL L) (bumpR (bumpR R))
step_mEL_succ
    (d : ℕ) (b : Bool) (L : List (ℕ × Bool)) (R : List (ℕ × ℕ)) : (evalSegCfg .mEL ((d + 1, b) :: L) R) [target_tm]⊢⁺ evalSegCfg .mEL ((d, b) :: L) (bumpR R)
step_mAL_nil
    (R : List (ℕ × ℕ)) : (evalSegCfg .mAL [] R) [target_tm]⊢⁺ evalSegCfg .mBR [(0, false)] R
step_mAL_0_false_nil
    (L : List (ℕ × Bool)) : (evalSegCfg .mAL ((0, false) :: L) []) [target_tm]⊢⁺ evalSegCfg .mCR L []
step_mAL_0_true_nil
    (L : List (ℕ × Bool)) : (evalSegCfg .mAL ((0, true) :: L) []) [target_tm]⊢⁺ evalSegCfg .mEL ((0, false) :: L) []
step_mAL_1_nilR
    (b : Bool) (L : List (ℕ × Bool)) : (evalSegCfg .mAL ((1, b) :: L) []) [target_tm]⊢⁺ evalSegCfg .mBR ((0, b) :: L) [(3, 0)]
step_mAL_1_false_0
    (L : List (ℕ × Bool)) (zR : ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mAL ((1, false) :: L) ((0, zR) :: R)) [target_tm]⊢⁺ evalSegCfg .mBR (bumpL L) ((1, zR + 1) :: R)
step_mAL_1_false_succ
    (L : List (ℕ × Bool)) (aR zR : ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mAL ((1, false) :: L) ((aR + 1, zR) :: R)) [target_tm]⊢⁺ evalSegCfg .mBR (bumpL L) ((1, 0) :: (aR, zR) :: R)
step_mAL_1_true_0
    (L : List (ℕ × Bool)) (zR : ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mAL ((1, true) :: L) ((0, zR) :: R)) [target_tm]⊢⁺ evalSegCfg .mBR ((0, false) :: L) ((1, zR + 1) :: R)
step_mAL_1_true_succ
    (L : List (ℕ × Bool)) (aR zR : ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mAL ((1, true) :: L) ((aR + 1, zR) :: R)) [target_tm]⊢⁺ evalSegCfg .mBR ((0, false) :: L) ((1, 0) :: (aR, zR) :: R)
step_mAL_succ2
    (d : ℕ) (b : Bool) (L : List (ℕ × Bool)) (R : List (ℕ × ℕ)) : (evalSegCfg .mAL ((d + 2, b) :: L) R) [target_tm]⊢⁺ evalSegCfg .mCR ((d, b) :: L) ((0, 0) :: R)
step_mBR_nil
    (L : List (ℕ × Bool)) : (evalSegCfg .mBR L []) [target_tm]⊢⁺ evalSegCfg .mCR (bumpL L) []
step_mBR_0_nil
    (z : ℕ) (L : List (ℕ × Bool)) : (evalSegCfg .mBR L [(0, z)]) [target_tm]⊢⁺ evalSegCfg .mBR (bumpL (bumpL L)) []
step_mBR_1_nil
    (z : ℕ) (L : List (ℕ × Bool)) : (evalSegCfg .mBR L [(1, z)]) [target_tm]⊢⁺ evalSegCfg .mAL (bumpL (bumpL L)) []
step_mBR_succ2
    (a z : ℕ) (L : List (ℕ × Bool)) (R : List (ℕ × ℕ)) : (evalSegCfg .mBR L ((a + 2, z) :: R)) [target_tm]⊢⁺ evalSegCfg .mAL (bumpL (bumpL L)) ((a, z) :: R)
step_mCR_nil
    (L : List (ℕ × Bool)) : (evalSegCfg .mCR L []) [target_tm]⊢⁺ evalSegCfg .mEL (bumpL L) []
step_F_rWord
    (a z : ℕ) (s T : zB) : (s {{5}}> (rWord (a, z) +> T)) [target_tm]⊢⁺ ((1 >> oPrefix a s) {{5}}> (zRun z +> T))
step_E_oPrefix
    (a : ℕ) (s T : zB) : ((1 >> oPrefix a s) <{{4}} T) [target_tm]⊢⁺ (s <{{4}} (1 >> oPrefix a T))
step_mCR_sweep
    (a z : ℕ) (L : List (ℕ × Bool)) (Rt : List (ℕ × ℕ)) : (evalSegCfg .mCR L ((a, z) :: Rt)) [target_tm]⊢⁺ (midLeft a L {{0}}> zPrefix z (encRight Rt))
step_mCR_z0_0_nil
    (a z2 : ℕ) (L : List (ℕ × Bool)) : (evalSegCfg .mCR L ((a, 0) :: [(0, z2)])) [target_tm]⊢⁺ evalSegCfg .mAL (pushAfterCR a L) []
step_mCR_z0_succ
    (a a2 z2 : ℕ) (L : List (ℕ × Bool)) (Rt2 : List (ℕ × ℕ)) : (evalSegCfg .mCR L ((a, 0) :: (a2 + 1, z2) :: Rt2)) [target_tm]⊢⁺ evalSegCfg .mAL (pushAfterCR a L) ((a2, z2) :: Rt2)
stepOut_trans
    {c1 c2 : Cfg (Fin 2) (Fin 6)} (h1 : c1 [target_tm]⊢⁺ c2) (h2 : ∃ cfg', (c2 [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)) : ∃ cfg', (c1 [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
step_mAL_drain
    (L : List (ℕ × Bool)) (R : List (ℕ × ℕ)) : ∃ cfg', ((evalSegCfg .mAL L R) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_step_sound
    (m : SegMode) (L : List (ℕ × Bool)) (R : List (ℕ × ℕ)) : ∃ cfg', ((evalSegCfg m L R) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
step_mAL_0_false_cons
    (L : List (ℕ × Bool)) (aR zR : ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mAL ((0, false) :: L) ((aR, zR) :: R)) [target_tm]⊢⁺ evalSegCfg .mEL L ((0, 0) :: (aR, zR) :: R)
step_mAL_0_true_cons
    (L : List (ℕ × Bool)) (aR zR : ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mAL ((0, true) :: L) ((aR, zR) :: R)) [target_tm]⊢⁺ evalSegCfg .mAL L ((1, 0) :: (aR, zR) :: R)
step_mBR_0_0_cons
    (L : List (ℕ × Bool)) (a2 z2 : ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mBR L ((0, 0) :: (a2, z2) :: R)) [target_tm]⊢⁺ evalSegCfg .mBR (bumpL (bumpL L)) ((a2, z2) :: R)
step_mBR_0_1_cons
    (L : List (ℕ × Bool)) (a2 z2 : ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mBR L ((0, 1) :: (a2, z2) :: R)) [target_tm]⊢⁺ evalSegCfg .mCR (bumpL (bumpL (bumpL L))) ((a2, z2) :: R)
step_mBR_0_2_cons_halt
    (L : List (ℕ × Bool)) (a2 z2 : ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mBR L ((0, 2) :: (a2, z2) :: R)) [target_tm]⊢⁺ cfgHalt (bumpL (bumpL (bumpL (bumpL L)))) a2 z2 R
step_mBR_0_succ3_cons
    (z : ℕ) (L : List (ℕ × Bool)) (a2 z2 : ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mBR L ((0, z + 3) :: (a2, z2) :: R)) [target_tm]⊢⁺ evalSegCfg .mEL (bumpL (bumpL (bumpL L))) ((0, z) :: (a2, z2) :: R)
step_mBR_1_cons
    (z : ℕ) (L : List (ℕ × Bool)) (a2 z2 : ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mBR L ((1, z) :: (a2, z2) :: R)) [target_tm]⊢⁺ evalSegCfg .mCR L ((0, z + 1) :: (a2, z2) :: R)
step_mCR_cons_nil
    (a z : ℕ) (L : List (ℕ × Bool)) : (evalSegCfg .mCR L [(a, z)]) [target_tm]⊢⁺ evalSegCfg .mBR (pushAfterCR a L) []
step_mCR_z0_0_cons
    (a z2 : ℕ) (L : List (ℕ × Bool)) (p3 : ℕ × ℕ) (Rt3 : List (ℕ × ℕ)) : (evalSegCfg .mCR L ((a, 0) :: (0, z2) :: p3 :: Rt3)) [target_tm]⊢⁺ evalSegCfg .mAL L ((a + 1, z2 + 1) :: p3 :: Rt3)
step_mCR_z1_cons
    (a : ℕ) (L : List (ℕ × Bool)) (p2 : ℕ × ℕ) (Rt2 : List (ℕ × ℕ)) : (evalSegCfg .mCR L ((a, 1) :: p2 :: Rt2)) [target_tm]⊢⁺ evalSegCfg .mBR (pushAfterCR a L) (p2 :: Rt2)
step_mCR_z2_cons
    (a : ℕ) (L : List (ℕ × Bool)) (p2 : ℕ × ℕ) (Rt2 : List (ℕ × ℕ)) : (evalSegCfg .mCR L ((a, 2) :: p2 :: Rt2)) [target_tm]⊢⁺ evalSegCfg .mCR (bumpL (pushAfterCR a L)) (p2 :: Rt2)
step_mCR_z3_cons_halt
    (a : ℕ) (L : List (ℕ × Bool)) (a2 z2 : ℕ) (Rt2 : List (ℕ × ℕ)) : (evalSegCfg .mCR L ((a, 3) :: (a2, z2) :: Rt2)) [target_tm]⊢⁺ cfgHalt (bumpL (bumpL (pushAfterCR a L))) a2 z2 Rt2
step_mCR_z4_cons
    (a z : ℕ) (L : List (ℕ × Bool)) (p2 : ℕ × ℕ) (Rt2 : List (ℕ × ℕ)) : (evalSegCfg .mCR L ((a, z + 4) :: p2 :: Rt2)) [target_tm]⊢⁺ evalSegCfg .mEL (bumpL (pushAfterCR a L)) ((0, z) :: p2 :: Rt2)
segmented_system_closed
    (s : SegState) (_ : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

## Wiki and community tracker

- Wiki: holdout studied on Discord since December 2025, simulated to 2.3·10^14 steps.
- Wiki pages that name it (export of 17 November 2026): [1RB0LC 1RC1RA 1RD0RF 0LE--- 1LA1LE 0RA1RF](https://wiki.bbchallenge.org/wiki/1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1RF).
- Tracker class: Unknown.
- Tracker note: Partial analysis, simulated up to 2.3e14.
- Newer tracker: One table, four starts. Law proved in Rocq for all stacks. Fatal tapes exist that no condition on the right side excludes, so this reads as a needle (our inference, not proved).

## Used here

- DeepMind's map ran here for 25,165,823 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^20.1 steps (trusted).
