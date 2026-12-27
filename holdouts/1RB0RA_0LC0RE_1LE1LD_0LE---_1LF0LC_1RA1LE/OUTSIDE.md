# What others know about 1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RA_0LC0RE_1LE1LD_0LEHHH_1LF0LC_1RA1LE.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0RA_0LC0RE_1LE1LD_0LEHHH_1LF0LC_1RA1LE.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^29.0 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `IsClosedSegmentedSystem` and `HasSegmentedReduction` proofs for
> `1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE` (`target`).

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalSegCfg .mCL [(0, false), (0, false)] [0]
step_mCL_nil_nil
    (evalSegCfg .mCL [] []) [target_tm]⊢⁺ evalSegCfg .mA0 [(0, false)] []
step_mCL_nil_0_halt
    (Rt : List ℕ) : (evalSegCfg .mCL [] (0 :: Rt)) [target_tm]⊢⁺ cfgHalt [(0, false)] Rt
step_mCL_nil_succ
    (z : ℕ) (Rt : List ℕ) : (evalSegCfg .mCL [] ((z + 1) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mA0 [(0, false)] (z :: Rt)
step_mCL_0_false_nil
    (R : List ℕ) : (evalSegCfg .mCL [(0, false)] R) [target_tm]⊢⁺ evalSegCfg .mA0 [(0, false)] R
step_mCL_0_false_0_false
    (L : List (ℕ × Bool)) (R : List ℕ) : (evalSegCfg .mCL ((0, false) :: (0, false) :: L) R) [target_tm]⊢⁺ evalSegCfg .mCL L (1 :: 0 :: push0R R)
step_mCL_0_false_0_true
    (L : List (ℕ × Bool)) (R : List ℕ) : (evalSegCfg .mCL ((0, false) :: (0, true) :: L) R) [target_tm]⊢⁺ evalSegCfg .mCL ((0, false) :: L) (0 :: 0 :: push0R R)
step_mCL_0_false_1_false
    (L : List (ℕ × Bool)) (R : List ℕ) : (evalSegCfg .mCL ((0, false) :: (1, false) :: L) R) [target_tm]⊢⁺ evalSegCfg .mAR ((0, false) :: (0, true) :: L) R
step_mCL_0_false_succ2_false
    (d : ℕ) (L : List (ℕ × Bool)) (R : List ℕ) : (evalSegCfg .mCL ((0, false) :: (d + 2, false) :: L) R) [target_tm]⊢⁺ evalSegCfg .mAR ((0, false) :: (0, false) :: (d, false) :: L) R
step_mCL_0_false_succ_true
    (k : ℕ) (L : List (ℕ × Bool)) (R : List ℕ) : (evalSegCfg .mCL ((0, false) :: (k + 1, true) :: L) R) [target_tm]⊢⁺ evalSegCfg .mAR ((0, false) :: (0, false) :: (k, true) :: L) R
step_mCL_0_true
    (L : List (ℕ × Bool)) (R : List ℕ) : (evalSegCfg .mCL ((0, true) :: L) R) [target_tm]⊢⁺ evalSegCfg .mA0 ((0, false) :: L) R
step_mCL_succ_false
    (d : ℕ) (L : List (ℕ × Bool)) (R : List ℕ) : (evalSegCfg .mCL ((d + 1, false) :: L) R) [target_tm]⊢⁺ evalSegCfg .mCL ((d, false) :: L) (push0R R)
step_mCL_succ_true
    (k : ℕ) (L : List (ℕ × Bool)) (R : List ℕ) : (evalSegCfg .mCL ((k + 1, true) :: L) R) [target_tm]⊢⁺ evalSegCfg .mCL ((k, true) :: L) (push0R (push0R R))
step_mCL_true_sweep
    (k : ℕ) (L : List (ℕ × Bool)) (R : List ℕ) : (evalSegCfg .mCL ((k, true) :: L) R) [target_tm]⊢⁺ evalSegCfg .mA0 ((0, false) :: L) (push00IterR k R)
step_mAR_nil
    (L : List (ℕ × Bool)) : (evalSegCfg .mAR L []) [target_tm]⊢⁺ evalSegCfg .mCL L [1]
step_mAR_0_nil
    (L : List (ℕ × Bool)) : (evalSegCfg .mAR L [0]) [target_tm]⊢⁺ evalSegCfg .mAR ((0, false) :: L) []
step_mAR_0_0_nil
    (L : List (ℕ × Bool)) : (evalSegCfg .mAR L [00]) [target_tm]⊢⁺ evalSegCfg .mA0 ((0, false) :: L) []
step_mAR_0_0_0_halt
    (L : List (ℕ × Bool)) (Rt : List ℕ) : (evalSegCfg .mAR L (0 :: 0 :: 0 :: Rt)) [target_tm]⊢⁺ cfgHalt ((0, false) :: L) Rt
step_mAR_0_0_succ
    (z : ℕ) (L : List (ℕ × Bool)) (Rt : List ℕ) : (evalSegCfg .mAR L (0 :: 0 :: (z + 1) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mA0 ((0, false) :: L) (z :: Rt)
step_mAR_0_succ
    (z : ℕ) (L : List (ℕ × Bool)) (Rt : List ℕ) : (evalSegCfg .mAR L (0 :: (z + 1) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mAR ((0, false) :: L) (z :: Rt)
step_mAR_succ2
    (z : ℕ) (L : List (ℕ × Bool)) (Rt : List ℕ) : (evalSegCfg .mAR L ((z + 2) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mCL L (1 :: z :: Rt)
step_mA0_nil
    (L : List (ℕ × Bool)) : (evalSegCfg .mA0 L []) [target_tm]⊢⁺ evalSegCfg .mCL ((0, false) :: L) [0]
step_mA0_0_nil
    (L : List (ℕ × Bool)) : (evalSegCfg .mA0 L [0]) [target_tm]⊢⁺ evalSegCfg .mAR ((0, true) :: L) []
step_mA0_0_0_nil
    (L : List (ℕ × Bool)) : (evalSegCfg .mA0 L [00]) [target_tm]⊢⁺ evalSegCfg .mA0 ((0, true) :: L) []
step_mA0_0_0_0_halt
    (L : List (ℕ × Bool)) (Rt : List ℕ) : (evalSegCfg .mA0 L (0 :: 0 :: 0 :: Rt)) [target_tm]⊢⁺ cfgHalt ((0, true) :: L) Rt
step_mA0_0_0_succ
    (z : ℕ) (L : List (ℕ × Bool)) (Rt : List ℕ) : (evalSegCfg .mA0 L (0 :: 0 :: (z + 1) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mA0 ((0, true) :: L) (z :: Rt)
step_mA0_0_succ
    (z : ℕ) (L : List (ℕ × Bool)) (Rt : List ℕ) : (evalSegCfg .mA0 L (0 :: (z + 1) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mAR ((0, true) :: L) (z :: Rt)
step_mA0_succ2
    (z : ℕ) (L : List (ℕ × Bool)) (Rt : List ℕ) : (evalSegCfg .mA0 L ((z + 2) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mCL ((0, false) :: L) (0 :: z :: Rt)
segmented_step_sound
    (m : SegMode) (L : List (ℕ × Bool)) (R : List ℕ) : ∃ cfg', ((evalSegCfg m L R) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
step_mAR_1_cons
    (L : List (ℕ × Bool)) (Rt : List ℕ) : (evalSegCfg .mAR L (1 :: Rt)) [target_tm]⊢⁺ evalSegCfg .mAR (bump2L L) Rt
step_mA0_1_cons
    (L : List (ℕ × Bool)) (Rt : List ℕ) : (evalSegCfg .mA0 L (1 :: Rt)) [target_tm]⊢⁺ evalSegCfg .mAR ((1, false) :: L) Rt
segmented_system_closed
    (s : SegState) (_ : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: One table, three starts, one entry away from a machine proved in merged PR 36. Law proved in Rocq. The rare entry keeps changing the head of the word, so the neighbour's invariant does not carry over.
- Tracker: simulated to: 1.0e67 steps

## Used here

- DeepMind's map ran here for 22,544,383 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^9.8 steps (trusted).
- Our own model ran deeper, a run that the ledger does not count: 10^194 steps without a halt (`README.md`, computed; `tools/outside/our_depths.json`).
