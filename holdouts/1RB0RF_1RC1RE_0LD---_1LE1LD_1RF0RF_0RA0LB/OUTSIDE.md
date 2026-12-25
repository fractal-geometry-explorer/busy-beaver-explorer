# What others know about 1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RF_1RC1RE_0LDHHH_1LE1LD_1RF0RF_0RA0LB.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0RF_1RC1RE_0LDHHH_1LE1LD_1RF0RF_0RA0LB.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape.
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
reachPlus_trans
    {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} (h₁ : c₁ [target_tm]⊢⁺ c₂) (h₂ : c₂ [target_tm]⊢⁺ c₃) : c₁ [target_tm]⊢⁺ c₃
step_dl_oRun_0
    (tl : zB) (d r : ℕ) (tr : zB) : ((oRun 0 +> tl) <{{3}} (rWord (d, r) +> tr)) [target_tm]⊢⁺ (tl <{{4}} (rWord (d + 2, r) +> tr))
step_dl_oRun_succ
    (a : ℕ) (tl : zB) (d r : ℕ) (tr : zB) : ((oRun (a + 1) +> tl) <{{3}} (rWord (d, r) +> tr)) [target_tm]⊢⁺ ((oRun a +> tl) <{{3}} (rWord (d + 1, r) +> tr))
step_dl_oRun
    (a : ℕ) (tl : zB) : ∀ (d r : ℕ) (tr : zB), ((oRun a +> tl) <{{3}} (rWord (d, r) +> tr)) [target_tm]⊢⁺ (tl <{{4}} (rWord (d + a + 2, r) +> tr))
step_mEL_nil
    (R : List (ℕ × ℕ)) : (evalSegCfg .mEL [] R) [target_tm]⊢⁺ evalSegCfg .mFR [(0, 0)] R
step_mEL_0_0
    (Lt R : List (ℕ × ℕ)) : (evalSegCfg .mEL ((0, 0) :: Lt) R) [target_tm]⊢⁺ evalSegCfg .mFR (addZero1L (addZero1L Lt)) R
step_mEL_0_succ
    (a : ℕ) (Lt R : List (ℕ × ℕ)) : (evalSegCfg .mEL ((0, a + 1) :: Lt) R) [target_tm]⊢⁺ evalSegCfg .mFR ((1, a) :: Lt) R
step_mEL_1
    (a : ℕ) (Lt R : List (ℕ × ℕ)) : (evalSegCfg .mEL ((1, a) :: Lt) R) [target_tm]⊢⁺ evalSegCfg .mFR ((0, a + 1) :: Lt) R
step_mEL_zsucc2
    (z a : ℕ) (Lt R : List (ℕ × ℕ)) : (evalSegCfg .mEL ((z + 2, a) :: Lt) R) [target_tm]⊢⁺ evalSegCfg .mFR ((0, 0) :: (z, a) :: Lt) R
step_mAR_nil
    (L : List (ℕ × ℕ)) : (evalSegCfg .mAR L []) [target_tm]⊢⁺ evalSegCfg .mBR (push1L L) []
step_mAR_0_0
    (L Rt : List (ℕ × ℕ)) : (evalSegCfg .mAR L ((0, 0) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mAR (addZero1L (addZero1L L)) Rt
step_mAR_0_1
    (L Rt : List (ℕ × ℕ)) : (evalSegCfg .mAR L ((0, 1) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mBR (push1L (addZero1L (addZero1L L))) Rt
step_mAR_0_2_halt
    (L : List (ℕ × ℕ)) (r1 : ℕ × ℕ) (Rt2 : List (ℕ × ℕ)) : (evalSegCfg .mAR L ((0, 2) :: r1 :: Rt2)) [target_tm]⊢⁺ cfgHalt ([1100] +> encLeft L) r1 Rt2
step_mAR_0_r3
    (r : ℕ) (L Rt : List (ℕ × ℕ)) : (evalSegCfg .mAR L ((0, r + 3) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mEL (addZero1L L) ((2, r) :: Rt)
step_mAR_succ
    (d r : ℕ) (L Rt : List (ℕ × ℕ)) : (evalSegCfg .mAR L ((d + 1, r) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mFR (addZero1L L) ((d, r) :: Rt)
step_mBR_nil_nil
    (evalSegCfg .mBR [] []) [target_tm]⊢⁺ evalSegCfg .mEL [] [(1, 0)]
step_mBR_zsucc_nil
    (z a : ℕ) (Lt : List (ℕ × ℕ)) : (evalSegCfg .mBR ((z + 1, a) :: Lt) []) [target_tm]⊢⁺ evalSegCfg .mEL ((z, a) :: Lt) [(1, 0)]
step_mBR_z0_nil
    (a : ℕ) (Lt : List (ℕ × ℕ)) : (evalSegCfg .mBR ((0, a) :: Lt) []) [target_tm]⊢⁺ evalSegCfg .mEL Lt [(a + 2, 0)]
step_mBR_0_0
    (L Rt : List (ℕ × ℕ)) : (evalSegCfg .mBR L ((0, 0) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mFR (push1L (push1L L)) Rt
step_mBR_0_1
    (L Rt : List (ℕ × ℕ)) : (evalSegCfg .mBR L ((0, 1) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mAR (addZero1L (push1L (push1L L))) Rt
step_mBR_0_2
    (L Rt : List (ℕ × ℕ)) : (evalSegCfg .mBR L ((0, 2) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mBR (push1L (addZero1L (push1L (push1L L)))) Rt
step_mBR_0_3_halt
    (L : List (ℕ × ℕ)) (r1 : ℕ × ℕ) (Rt2 : List (ℕ × ℕ)) : (evalSegCfg .mBR L ((0, 3) :: r1 :: Rt2)) [target_tm]⊢⁺ cfgHalt ([11011] +> encLeft L) r1 Rt2
step_mBR_0_r4
    (r : ℕ) (L Rt : List (ℕ × ℕ)) : (evalSegCfg .mBR L ((0, r + 4) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mEL (push1L (push1L L)) ((2, r) :: Rt)
step_mBR_1_0
    (L Rt : List (ℕ × ℕ)) : (evalSegCfg .mBR L ((1, 0) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mAR (addZero1L (addZero1L (push1L L))) Rt
step_mBR_1_1
    (L Rt : List (ℕ × ℕ)) : (evalSegCfg .mBR L ((1, 1) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mBR (push1L (addZero1L (addZero1L (push1L L)))) Rt
step_mBR_1_2_halt
    (L : List (ℕ × ℕ)) (r1 : ℕ × ℕ) (Rt2 : List (ℕ × ℕ)) : (evalSegCfg .mBR L ((1, 2) :: r1 :: Rt2)) [target_tm]⊢⁺ cfgHalt ([11001] +> encLeft L) r1 Rt2
step_mBR_1_r3
    (r : ℕ) (L Rt : List (ℕ × ℕ)) : (evalSegCfg .mBR L ((1, r + 3) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mEL (addZero1L (push1L L)) ((2, r) :: Rt)
step_mBR_succ2
    (d r : ℕ) (L Rt : List (ℕ × ℕ)) : (evalSegCfg .mBR L ((d + 2, r) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mFR (addZero1L (push1L L)) ((d, r) :: Rt)
step_mFR_nil_r
    (L : List (ℕ × ℕ)) : (evalSegCfg .mFR L []) [target_tm]⊢⁺ evalSegCfg .mAR (addZero1L L) []
step_mFR_z0_0_0
    (a : ℕ) (Lt Rt : List (ℕ × ℕ)) : (evalSegCfg .mFR ((0, a) :: Lt) ((0, 0) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mAR ((1, a + 1) :: Lt) Rt
step_mFR_z0_0_1
    (a : ℕ) (Lt Rt : List (ℕ × ℕ)) : (evalSegCfg .mFR ((0, a) :: Lt) ((0, 1) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mBR ((0, 0) :: (0, a + 1) :: Lt) Rt
step_mFR_z0_0_2_halt
    (a : ℕ) (Lt : List (ℕ × ℕ)) (r1 : ℕ × ℕ) (Rt2 : List (ℕ × ℕ)) : (evalSegCfg .mFR ((0, a) :: Lt) ((0, 2) :: r1 :: Rt2)) [target_tm]⊢⁺ cfgHalt ([1101] +> (oRun a +> encLeft Lt)) r1 Rt2
step_mFR_z0_0_r3
    (a r : ℕ) (Lt Rt : List (ℕ × ℕ)) : (evalSegCfg .mFR ((0, a) :: Lt) ((0, r + 3) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mEL ((0, a + 1) :: Lt) ((2, r) :: Rt)
step_mFR_z0_succ
    (a d r : ℕ) (Lt Rt : List (ℕ × ℕ)) : (evalSegCfg .mFR ((0, a) :: Lt) ((d + 1, r) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mFR ((0, a + 1) :: Lt) ((d, r) :: Rt)
step_mFR_nil_0_0_nil
    (evalSegCfg .mFR [] [(0, 0)]) [target_tm]⊢⁺ evalSegCfg .mEL [] [(1, 0)]
step_mFR_nil_succ
    (d r : ℕ) (Rt : List (ℕ × ℕ)) : (evalSegCfg .mFR [] ((d + 1, r) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mEL [] ((1, 0) :: (d, r) :: Rt)
step_mFR_z1_0_0_nil
    (a : ℕ) (Lt : List (ℕ × ℕ)) : (evalSegCfg .mFR ((1, a) :: Lt) [(0, 0)]) [target_tm]⊢⁺ evalSegCfg .mEL Lt [(a + 2, 0)]
step_mFR_z1_succ
    (a d r : ℕ) (Lt Rt : List (ℕ × ℕ)) : (evalSegCfg .mFR ((1, a) :: Lt) ((d + 1, r) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mEL Lt ((a + 2, 0) :: (d, r) :: Rt)
step_mFR_zsucc2_0_0_nil
    (z a : ℕ) (Lt : List (ℕ × ℕ)) : (evalSegCfg .mFR ((z + 2, a) :: Lt) [(0, 0)]) [target_tm]⊢⁺ evalSegCfg .mEL ((z, a) :: Lt) [(1, 0)]
step_mFR_zsucc2_succ
    (z a d r : ℕ) (Lt Rt : List (ℕ × ℕ)) : (evalSegCfg .mFR ((z + 2, a) :: Lt) ((d + 1, r) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mEL ((z, a) :: Lt) ((1, 0) :: (d, r) :: Rt)
step_mAR_sweep
    (R : List (ℕ × ℕ)) : ∀ (L : List (ℕ × ℕ)), modeOk .mAR (lTag L) (rTag R) = true → ValidL L → ValidR R → ∃ cfg', ((evalSegCfg .mAR L R) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_step_sound
    (m : SegMode) (k : ℕ) (Lt0 R : List (ℕ × ℕ)) (hV : ValidSeg (m, k, Lt0, R)) : ∃ cfg', ((evalCfg (m, k, Lt0, R)) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
step_mFR_nil_0_cons
    (r : ℕ) (r1 : ℕ × ℕ) (Rt2 : List (ℕ × ℕ)) : (evalSegCfg .mFR [] ((0, r) :: r1 :: Rt2)) [target_tm]⊢⁺ evalSegCfg .mEL [] ((1, r + 1) :: r1 :: Rt2)
step_mFR_z1_0_cons
    (a r : ℕ) (Lt : List (ℕ × ℕ)) (r1 : ℕ × ℕ) (Rt2 : List (ℕ × ℕ)) : (evalSegCfg .mFR ((1, a) :: Lt) ((0, r) :: r1 :: Rt2)) [target_tm]⊢⁺ evalSegCfg .mEL Lt ((a + 2, r + 1) :: r1 :: Rt2)
step_mFR_zsucc2_0_cons
    (z a r : ℕ) (Lt : List (ℕ × ℕ)) (r1 : ℕ × ℕ) (Rt2 : List (ℕ × ℕ)) : (evalSegCfg .mFR ((z + 2, a) :: Lt) ((0, r) :: r1 :: Rt2)) [target_tm]⊢⁺ evalSegCfg .mEL ((z, a) :: Lt) ((1, r + 1) :: r1 :: Rt2)
segmented_system_closed
    (s : SegState) (hV : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_Misc.v, line 4787](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_Misc.v#L4787): proved to halt together with `1RB1RD_0LC---_1LD1LC_1RE0RE_0RF0LA_1RA0RE`

## Wiki and community tracker

- Tracker class: Spaghetti.
- Newer tracker: Tangled, chaotic tape. No structure that helps a proof yet.
- Tracker: simulated to: 1.2e13 steps

## Used here

- DeepMind's map ran here for 155,189,247 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^10.3 steps (trusted).
