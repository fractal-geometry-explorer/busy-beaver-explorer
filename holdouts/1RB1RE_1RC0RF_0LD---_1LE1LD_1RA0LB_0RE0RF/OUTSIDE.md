# What others know about 1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RE_1RC0RF_0LDHHH_1LE1LD_1RA0LB_0RE0RF.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RE_1RC0RF_0LDHHH_1LE1LD_1RA0LB_0RE0RF.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^120.0 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
reachPlus_trans
    {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} (h₁ : c₁ [target_tm]⊢⁺ c₂) (h₂ : c₂ [target_tm]⊢⁺ c₃) : c₁ [target_tm]⊢⁺ c₃
step_dl_oRun_0
    (tl : zB) (d : ℕ) (b : Bool) (tr : zB) : ((oRun 0 +> tl) <{{3}} (rWord (d, b) +> tr)) [target_tm]⊢⁺ (tl <{{4}} (rWord (d + 2, b) +> tr))
step_dl_oRun_succ
    (a : ℕ) (tl : zB) (d : ℕ) (b : Bool) (tr : zB) : ((oRun (a + 1) +> tl) <{{3}} (rWord (d, b) +> tr)) [target_tm]⊢⁺ ((oRun a +> tl) <{{3}} (rWord (d + 1, b) +> tr))
step_dl_oRun
    (a : ℕ) (tl : zB) : ∀ (d : ℕ) (b : Bool) (tr : zB), ((oRun a +> tl) <{{3}} (rWord (d, b) +> tr)) [target_tm]⊢⁺ (tl <{{4}} (rWord (d + a + 2, b) +> tr))
step_fr_rTail_0_false
    (L : List (ℕ × ℕ)) (Rt : List (ℕ × Bool)) : ((encLeft L) {{5}}> (rTail (0, false) +> encRight Rt)) [target_tm]⊢⁺ evalSegCfg .mER (addZero1L L) Rt
step_fr_rTail_0_true
    (L : List (ℕ × ℕ)) (Rt : List (ℕ × Bool)) : ((encLeft L) {{5}}> (rTail (0, true) +> encRight Rt)) [target_tm]⊢⁺ evalSegCfg .mAR (push1L (addZero1L L)) Rt
step_fr_rTail_succ
    (d : ℕ) (b : Bool) (L : List (ℕ × ℕ)) (Rt : List (ℕ × Bool)) : ((encLeft L) {{5}}> (rTail (d + 1, b) +> encRight Rt)) [target_tm]⊢⁺ ((encLeft (addZero1L L)) {{5}}> (rTail (d, b) +> encRight Rt))
step_fr_rTail
    (d : ℕ) (b : Bool) (Rt : List (ℕ × Bool)) : ∀ L : List (ℕ × ℕ), ((encLeft L) {{5}}> (rTail (d, b) +> encRight Rt)) [target_tm]⊢⁺ evalCfg (frTailAfter d b L Rt)
step_mAR_nil
    (L : List (ℕ × ℕ)) : (evalSegCfg .mAR L []) [target_tm]⊢⁺ evalSegCfg .mBR (push1L L) []
step_mAR_0_false
    (L : List (ℕ × ℕ)) (Rt : List (ℕ × Bool)) : (evalSegCfg .mAR L ((0, false) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mAR (push1L (push1L L)) Rt
step_mAR_0_true
    (L : List (ℕ × ℕ)) (Rt : List (ℕ × Bool)) : (evalSegCfg .mAR L ((0, true) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mBR (push1L (push1L (push1L L))) Rt
step_mAR_succ
    (d : ℕ) (b : Bool) (L : List (ℕ × ℕ)) (Rt : List (ℕ × Bool)) : (evalSegCfg .mAR L ((d + 1, b) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mER (push1L L) ((d, b) :: Rt)
step_mBR_0_nil
    (a : ℕ) (Lt : List (ℕ × ℕ)) : (evalSegCfg .mBR ((0, a) :: Lt) []) [target_tm]⊢⁺ evalSegCfg .mEL Lt [(a + 2, false)]
step_mEL_nil
    (R : List (ℕ × Bool)) : (evalSegCfg .mEL [] R) [target_tm]⊢⁺ evalSegCfg .mAR [(0, 0)] R
step_mEL_zsucc
    (z a : ℕ) (Lt : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mEL ((z + 1, a) :: Lt) R) [target_tm]⊢⁺ evalSegCfg .mAR (push1L ((z, a) :: Lt)) R
step_mEL_0_0_nil
    (R : List (ℕ × Bool)) : (evalSegCfg .mEL [(0, 0)] R) [target_tm]⊢⁺ evalSegCfg .mEL [] ((1, false) :: R)
step_mEL_0_0_zsucc
    (z2 a2 : ℕ) (Lt2 : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mEL ((0, 0) :: (z2 + 1, a2) :: Lt2) R) [target_tm]⊢⁺ evalSegCfg .mEL ((z2, a2) :: Lt2) ((1, false) :: R)
step_mEL_0_0_0
    (a2 : ℕ) (Lt2 : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mEL ((0, 0) :: (0, a2) :: Lt2) R) [target_tm]⊢⁺ evalSegCfg .mEL Lt2 ((a2 + 2, false) :: R)
step_mEL_0_1
    (Lt : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mEL ((0, 1) :: Lt) R) [target_tm]⊢⁺ evalSegCfg .mER (addZeroL 3 Lt) R
step_mEL_0_succ2
    (a : ℕ) (Lt : List (ℕ × ℕ)) (R : List (ℕ × Bool)) : (evalSegCfg .mEL ((0, a + 2) :: Lt) R) [target_tm]⊢⁺ evalSegCfg .mER ((2, a) :: Lt) R
step_mER_nil
    (L : List (ℕ × ℕ)) : (evalSegCfg .mER L []) [target_tm]⊢⁺ evalSegCfg .mAR (push1L L) []
step_mER_z0_0_false
    (a : ℕ) (Lt : List (ℕ × ℕ)) (Rt : List (ℕ × Bool)) : (evalSegCfg .mER ((0, a) :: Lt) ((0, false) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mAR (push1L (addZero1L (addZero1L (peel1L a Lt)))) Rt
step_mER_z0_0_true
    (a : ℕ) (Lt : List (ℕ × ℕ)) (Rt : List (ℕ × Bool)) : (evalSegCfg .mER ((0, a) :: Lt) ((0, true) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mBR (push1L (push1L (addZero1L (addZero1L (peel1L a Lt))))) Rt
step_mER_z0_succ
    (a d : ℕ) (b : Bool) (Lt : List (ℕ × ℕ)) (Rt : List (ℕ × Bool)) : (evalSegCfg .mER ((0, a) :: Lt) ((d + 1, b) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mER (addZero1L (addZero1L (peel1L a Lt))) ((d, b) :: Rt)
step_mER_nil_0_false_nil
    (evalSegCfg .mER [] [(0, false)]) [target_tm]⊢⁺ evalSegCfg .mEL [] [(1, false)]
step_mER_z1_0_false_nil
    (a : ℕ) (Lt : List (ℕ × ℕ)) : (evalSegCfg .mER ((1, a) :: Lt) [(0, false)]) [target_tm]⊢⁺ evalSegCfg .mEL Lt [(a + 2, false)]
step_mER_zsucc2_0_false_nil
    (z a : ℕ) (Lt : List (ℕ × ℕ)) : (evalSegCfg .mER ((z + 2, a) :: Lt) [(0, false)]) [target_tm]⊢⁺ evalSegCfg .mEL ((z, a) :: Lt) [(1, false)]
step_mER_nil_succ
    (d : ℕ) (b : Bool) (Rt : List (ℕ × Bool)) : (evalSegCfg .mER [] ((d + 1, b) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mEL [] ((1, false) :: (d, b) :: Rt)
step_mER_z1_succ
    (a d : ℕ) (b : Bool) (Lt : List (ℕ × ℕ)) (Rt : List (ℕ × Bool)) : (evalSegCfg .mER ((1, a) :: Lt) ((d + 1, b) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mEL Lt ((a + 2, false) :: (d, b) :: Rt)
step_mER_zsucc2_succ
    (z a d : ℕ) (b : Bool) (Lt : List (ℕ × ℕ)) (Rt : List (ℕ × Bool)) : (evalSegCfg .mER ((z + 2, a) :: Lt) ((d + 1, b) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mEL ((z, a) :: Lt) ((1, false) :: (d, b) :: Rt)
step_mER_nil_0_true_halt
    (r1 : ℕ × Bool) (Rt2 : List (ℕ × Bool)) : (evalSegCfg .mER [] ((0, true) :: r1 :: Rt2)) [target_tm]⊢⁺ cfgHalt ([111001] +> default) r1 Rt2
step_mER_zsucc3_0_true_halt
    (z a : ℕ) (Lt : List (ℕ × ℕ)) (r1 : ℕ × Bool) (Rt2 : List (ℕ × Bool)) : (evalSegCfg .mER ((z + 3, a) :: Lt) ((0, true) :: r1 :: Rt2)) [target_tm]⊢⁺ cfgHalt ([111001] +> (lBlock (z, a) +> encLeft Lt)) r1 Rt2
step_el_pair11
    (tl tr : zB) : ((1 >> 1 >> tl) <{{4}} ([110] +> tr)) [target_tm]⊢⁺ (tl <{{4}} ([110] +> (1 >> 0 >> tr)))
step_el_zero_to_ar
    (tl tr : zB) : ((0 >> tl) <{{4}} ([110] +> tr)) [target_tm]⊢⁺ (([1001] +> tl) {{0}}> tr)
step_el_odd_to_ar
    (k : ℕ) (tl : zB) : ∀ tr : zB, ((oRun (2 * k + 1) +> tl) <{{4}} ([110] +> tr)) [target_tm]⊢⁺ (([1001] +> tl) {{0}}> rep10 (k + 1) tr)
step_ar_rep10_0
    (tl : zB) (r1 : ℕ × Bool) (Rt2 : List (ℕ × Bool)) : (tl {{0}}> ([00] +> encRight (r1 :: Rt2))) [target_tm]⊢⁺ cfgHalt (1 >> 1 >> tl) r1 Rt2
step_ar_rep10_succ
    (tl tr : zB) : (tl {{0}}> (1 >> 0 >> tr)) [target_tm]⊢⁺ ((1 >> 1 >> tl) {{0}}> tr)
step_ar_rep10_halt
    (n : ℕ) (r1 : ℕ × Bool) (Rt2 : List (ℕ × Bool)) : ∀ tl : zB, ∃ tl' : zB, (tl {{0}}> rep10 n ([00] +> encRight (r1 :: Rt2))) [target_tm]⊢⁺ cfgHalt tl' r1 Rt2
step_mER_z2_odd_halt
    (k : ℕ) (Lt : List (ℕ × ℕ)) (r1 : ℕ × Bool) (Rt2 : List (ℕ × Bool)) : ∃ tl' : zB, (evalSegCfg .mER ((2, 2 * k + 1) :: Lt) ((0, true) :: r1 :: Rt2)) [target_tm]⊢⁺ cfgHalt tl' r1 Rt2
sweepAR_sound
    (R : List (ℕ × Bool)) : ∀ L : List (ℕ × ℕ), (evalSegCfg .mAR L R) [target_tm]⊢⁺ evalCfg (sweepAR R L)
segmented_step_sound
    (m : SegMode) (L : List (ℕ × ℕ)) (R : List (ℕ × Bool)) (hV : ValidSeg (m, L, R)) : ∃ cfg', ((evalSegCfg m L R) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
step_mBR_cons
    (d : ℕ) (b : Bool) (L : List (ℕ × ℕ)) (Rt : List (ℕ × Bool)) : (evalSegCfg .mBR L ((d, b) :: Rt)) [target_tm]⊢⁺ evalCfg (frTailAfter d b (addZero1L L) Rt)
step_mER_nil_0_false_cons
    (r1 : ℕ × Bool) (Rt2 : List (ℕ × Bool)) : (evalSegCfg .mER [] ((0, false) :: r1 :: Rt2)) [target_tm]⊢⁺ evalSegCfg .mEL [] ((1, true) :: r1 :: Rt2)
step_mER_z1_0_false_cons
    (a : ℕ) (Lt : List (ℕ × ℕ)) (r1 : ℕ × Bool) (Rt2 : List (ℕ × Bool)) : (evalSegCfg .mER ((1, a) :: Lt) ((0, false) :: r1 :: Rt2)) [target_tm]⊢⁺ evalSegCfg .mEL Lt ((a + 2, true) :: r1 :: Rt2)
step_mER_zsucc2_0_false_cons
    (z a : ℕ) (Lt : List (ℕ × ℕ)) (r1 : ℕ × Bool) (Rt2 : List (ℕ × Bool)) : (evalSegCfg .mER ((z + 2, a) :: Lt) ((0, false) :: r1 :: Rt2)) [target_tm]⊢⁺ evalSegCfg .mEL ((z, a) :: Lt) ((1, true) :: r1 :: Rt2)
segmented_system_closed
    (s : SegState) (hV : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

## Wiki and community tracker

- Tracker class: Chaotic Bell Class 1.
- Newer tracker: Several tables share one chaotic Bell orbit. The interior is chaotic.
- Tracker: simulated to: 1.6e13 steps

## Used here

- DeepMind's map ran here for 192,937,983 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^1,102 steps (native).
- Our own model ran deeper, a run that the ledger does not count: 10^1663 steps without a halt (`status.json`, computed; `tools/outside/our_depths.json`).
