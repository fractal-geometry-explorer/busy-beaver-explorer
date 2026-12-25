# What others know about 1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RAHHH_0LB0LF.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RAHHH_0LB0LF.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^138.7 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
reachPlus_trans
    {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} (h₁ : c₁ [target_tm]⊢⁺ c₂) (h₂ : c₂ [target_tm]⊢⁺ c₃) : c₁ [target_tm]⊢⁺ c₃
step_dl_oRun_0
    (tl : zB) (d : ℕ) (b : Bool) (tr : zB) : ((rWord (d, b) +> tr) {{0}}> (oRun 0 +> tl)) [target_tm]⊢⁺ ((rWord (d + 2, b) +> tr) {{1}}> tl)
step_dl_oRun_succ
    (a : ℕ) (tl : zB) (d : ℕ) (b : Bool) (tr : zB) : ((rWord (d, b) +> tr) {{0}}> (oRun (a + 1) +> tl)) [target_tm]⊢⁺ ((rWord (d + 1, b) +> tr) {{0}}> (oRun a +> tl))
step_dl_oRun
    (a : ℕ) (tl : zB) : ∀ (d : ℕ) (b : Bool) (tr : zB), ((rWord (d, b) +> tr) {{0}}> (oRun a +> tl)) [target_tm]⊢⁺ ((rWord (d + a + 2, b) +> tr) {{1}}> tl)
step_fr_rTail_0_false
    (L : List (ℕ × ℕ)) (Rt : List (ℕ × Bool)) : ((rTail (0, false) +> encRight Rt) <{{5}} (encLeft L)) [target_tm]⊢⁺ evalSegCfg .mBL (addZero1L L) Rt
step_fr_rTail_0_true
    (L : List (ℕ × ℕ)) (Rt : List (ℕ × Bool)) : ((rTail (0, true) +> encRight Rt) <{{5}} (encLeft L)) [target_tm]⊢⁺ evalSegCfg .mCL (push1L (addZero1L L)) Rt
step_fr_rTail_succ
    (d : ℕ) (b : Bool) (L : List (ℕ × ℕ)) (Rt : List (ℕ × Bool)) : ((rTail (d + 1, b) +> encRight Rt) <{{5}} (encLeft L)) [target_tm]⊢⁺ ((rTail (d, b) +> encRight Rt) <{{5}} (encLeft (addZero1L L)))
step_fr_rTail
    (d : ℕ) (b : Bool) (Rt : List (ℕ × Bool)) : ∀ L : List (ℕ × ℕ), ((rTail (d, b) +> encRight Rt) <{{5}} (encLeft L)) [target_tm]⊢⁺ evalCfg (frTailAfter d b L Rt)
step_mCL_nil
    (L : List (ℕ × ℕ)) : (evalSegCfg .mCL L []) [target_tm]⊢⁺ evalSegCfg .mDL (push1L L) []
step_mCL_0_false
    (L : List (ℕ × ℕ)) (Rt : List (ℕ × Bool)) : (evalSegCfg .mCL L ((0, false) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mCL (push1L (push1L L)) Rt
step_mCL_0_true
    (L : List (ℕ × ℕ)) (Rt : List (ℕ × Bool)) : (evalSegCfg .mCL L ((0, true) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mDL (push1L (push1L (push1L L))) Rt
step_mCL_succ
    (d : ℕ) (b : Bool) (L : List (ℕ × ℕ)) (Rt : List (ℕ × Bool)) : (evalSegCfg .mCL L ((d + 1, b) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mBL (push1L L) ((d, b) :: Rt)
step_mDL_0_nil
    (a : ℕ) (Lt : List (ℕ × ℕ)) : (evalSegCfg .mDL ((0, a) :: Lt) []) [target_tm]⊢⁺ evalSegCfg .mBR Lt [(a + 2, false)]
step_mBR_nil
    (R : List (ℕ × Bool)) : (evalSegCfg .mBR [] R) [target_tm]⊢⁺ evalSegCfg .mCL [(0, 0)] R
step_mBR_zsucc
    (z a : ℕ) (Lt : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mBR ((z + 1, a) :: Lt) R) [target_tm]⊢⁺ evalSegCfg .mCL (push1L ((z, a) :: Lt)) R
step_mBR_0_0_nil
    (R : List (ℕ × Bool)) : (evalSegCfg .mBR [(0, 0)] R) [target_tm]⊢⁺ evalSegCfg .mBR [] ((1, false) :: R)
step_mBR_0_0_zsucc
    (z2 a2 : ℕ) (Lt2 : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mBR ((0, 0) :: (z2 + 1, a2) :: Lt2) R) [target_tm]⊢⁺ evalSegCfg .mBR ((z2, a2) :: Lt2) ((1, false) :: R)
step_mBR_0_0_0
    (a2 : ℕ) (Lt2 : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mBR ((0, 0) :: (0, a2) :: Lt2) R) [target_tm]⊢⁺ evalSegCfg .mBR Lt2 ((a2 + 2, false) :: R)
step_mBR_0_1
    (Lt : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mBR ((0, 1) :: Lt) R) [target_tm]⊢⁺ evalSegCfg .mBL (addZeroL 3 Lt) R
step_mBR_0_succ2
    (a : ℕ) (Lt : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mBR ((0, a + 2) :: Lt) R) [target_tm]⊢⁺ evalSegCfg .mBL ((2, a) :: Lt) R
step_mBL_nil
    (L : List (ℕ × ℕ)) : (evalSegCfg .mBL L []) [target_tm]⊢⁺ evalSegCfg .mCL (push1L L) []
step_mBL_z0_0_false
    (a : ℕ) (Lt : List (ℕ × ℕ)) (Rt : List (ℕ × Bool)) : (evalSegCfg .mBL ((0, a) :: Lt) ((0, false) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mCL (push1L (addZero1L (addZero1L (peel1L a Lt)))) Rt
step_mBL_z0_0_true
    (a : ℕ) (Lt : List (ℕ × ℕ)) (Rt : List (ℕ × Bool)) : (evalSegCfg .mBL ((0, a) :: Lt) ((0, true) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mDL (push1L (push1L (addZero1L (addZero1L (peel1L a Lt))))) Rt
step_mBL_z0_succ
    (a d : ℕ) (b : Bool) (Lt : List (ℕ × ℕ)) (Rt : List (ℕ × Bool)) : (evalSegCfg .mBL ((0, a) :: Lt) ((d + 1, b) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mBL (addZero1L (addZero1L (peel1L a Lt))) ((d, b) :: Rt)
step_mBL_nil_0_false_nil
    (evalSegCfg .mBL [] [(0, false)]) [target_tm]⊢⁺ evalSegCfg .mBR [] [(1, false)]
step_mBL_z1_0_false_nil
    (a : ℕ) (Lt : List (ℕ × ℕ)) : (evalSegCfg .mBL ((1, a) :: Lt) [(0, false)]) [target_tm]⊢⁺ evalSegCfg .mBR Lt [(a + 2, false)]
step_mBL_zsucc2_0_false_nil
    (z a : ℕ) (Lt : List (ℕ × ℕ)) : (evalSegCfg .mBL ((z + 2, a) :: Lt) [(0, false)]) [target_tm]⊢⁺ evalSegCfg .mBR ((z, a) :: Lt) [(1, false)]
step_mBL_nil_succ
    (d : ℕ) (b : Bool) (Rt : List (ℕ × Bool)) : (evalSegCfg .mBL [] ((d + 1, b) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mBR [] ((1, false) :: (d, b) :: Rt)
step_mBL_z1_succ
    (a d : ℕ) (b : Bool) (Lt : List (ℕ × ℕ)) (Rt : List (ℕ × Bool)) : (evalSegCfg .mBL ((1, a) :: Lt) ((d + 1, b) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mBR Lt ((a + 2, false) :: (d, b) :: Rt)
step_mBL_zsucc2_succ
    (z a d : ℕ) (b : Bool) (Lt : List (ℕ × ℕ)) (Rt : List (ℕ × Bool)) : (evalSegCfg .mBL ((z + 2, a) :: Lt) ((d + 1, b) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mBR ((z, a) :: Lt) ((1, false) :: (d, b) :: Rt)
step_mBL_nil_0_true_halt
    (r1 : ℕ × Bool) (Rt2 : List (ℕ × Bool)) : (evalSegCfg .mBL [] ((0, true) :: r1 :: Rt2)) [target_tm]⊢⁺ cfgHalt ([111001] +> default) r1 Rt2
step_mBL_zsucc3_0_true_halt
    (z a : ℕ) (Lt : List (ℕ × ℕ)) (r1 : ℕ × Bool) (Rt2 : List (ℕ × Bool)) : (evalSegCfg .mBL ((z + 3, a) :: Lt) ((0, true) :: r1 :: Rt2)) [target_tm]⊢⁺ cfgHalt ([111001] +> (lBlock (z, a) +> encLeft Lt)) r1 Rt2
step_el_pair11
    (tl tr : zB) : (([110] +> tr) {{1}}> (1 >> 1 >> tl)) [target_tm]⊢⁺ (([110] +> (1 >> 0 >> tr)) {{1}}> tl)
step_el_zero_to_ar
    (tl tr : zB) : (([110] +> tr) {{1}}> (0 >> tl)) [target_tm]⊢⁺ (tr <{{2}} ([1001] +> tl))
step_el_odd_to_ar
    (k : ℕ) (tl : zB) : ∀ tr : zB, (([110] +> tr) {{1}}> (oRun (2 * k + 1) +> tl)) [target_tm]⊢⁺ (rep10 (k + 1) tr <{{2}} ([1001] +> tl))
step_ar_rep10_0
    (tl : zB) (r1 : ℕ × Bool) (Rt2 : List (ℕ × Bool)) : (([00] +> encRight (r1 :: Rt2)) <{{2}} tl) [target_tm]⊢⁺ cfgHalt (1 >> 1 >> tl) r1 Rt2
step_ar_rep10_succ
    (tl tr : zB) : ((1 >> 0 >> tr) <{{2}} tl) [target_tm]⊢⁺ (tr <{{2}} (1 >> 1 >> tl))
step_ar_rep10_halt
    (n : ℕ) (r1 : ℕ × Bool) (Rt2 : List (ℕ × Bool)) : ∀ tl : zB, ∃ tl' : zB, (rep10 n ([00] +> encRight (r1 :: Rt2)) <{{2}} tl) [target_tm]⊢⁺ cfgHalt tl' r1 Rt2
step_mBL_z2_odd_halt
    (k : ℕ) (Lt : List (ℕ × ℕ)) (r1 : ℕ × Bool) (Rt2 : List (ℕ × Bool)) : ∃ tl' : zB, (evalSegCfg .mBL ((2, 2 * k + 1) :: Lt) ((0, true) :: r1 :: Rt2)) [target_tm]⊢⁺ cfgHalt tl' r1 Rt2
sweepCL_sound
    (R : List (ℕ × Bool)) : ∀ L : List (ℕ × ℕ), (evalSegCfg .mCL L R) [target_tm]⊢⁺ evalCfg (sweepCL R L)
segmented_step_sound
    (m : SegMode) (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) (hV : ValidSeg (m, L, R)) : ∃ cfg', ((evalSegCfg m L R) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
step_mDL_cons
    (d : ℕ) (b : Bool) (L : List (ℕ × ℕ)) (Rt : List (ℕ × Bool)) : (evalSegCfg .mDL L ((d, b) :: Rt)) [target_tm]⊢⁺ evalCfg (frTailAfter d b (addZero1L L) Rt)
step_mBL_nil_0_false_cons
    (r1 : ℕ × Bool) (Rt2 : List (ℕ × Bool)) : (evalSegCfg .mBL [] ((0, false) :: r1 :: Rt2)) [target_tm]⊢⁺ evalSegCfg .mBR [] ((1, true) :: r1 :: Rt2)
step_mBL_z1_0_false_cons
    (a : ℕ) (Lt : List (ℕ × ℕ)) (r1 : ℕ × Bool) (Rt2 : List (ℕ × Bool)) : (evalSegCfg .mBL ((1, a) :: Lt) ((0, false) :: r1 :: Rt2)) [target_tm]⊢⁺ evalSegCfg .mBR Lt ((a + 2, true) :: r1 :: Rt2)
step_mBL_zsucc2_0_false_cons
    (z a : ℕ) (Lt : List (ℕ × ℕ)) (r1 : ℕ × Bool) (Rt2 : List (ℕ × Bool)) : (evalSegCfg .mBL ((z + 2, a) :: Lt) ((0, false) :: r1 :: Rt2)) [target_tm]⊢⁺ evalSegCfg .mBR ((z, a) :: Lt) ((1, true) :: r1 :: Rt2)
segmented_system_closed
    (s : SegState) (hV : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

## Wiki and community tracker

- Tracker class: Chaotic Bell Class 1.
- Newer tracker: Several tables share one chaotic Bell orbit. The interior is chaotic.
- Tracker: simulated to: 2.4e13 steps

## Used here

- DeepMind's map ran here for 150,994,943 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^7,765 steps (trusted).
