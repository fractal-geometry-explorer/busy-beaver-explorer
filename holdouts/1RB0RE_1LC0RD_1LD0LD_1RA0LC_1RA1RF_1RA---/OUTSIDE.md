# What others know about 1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RAHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RAHHH.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^221.3 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalSegCfg .mDL [] [1]
step_C_zero_base
    (Ls R : List ℕ) : (encLeft (0 :: Ls) <{{2}} (0 >> encRight R)) [target_tm]⊢⁺ evalSegCfg .mDL Ls (push0R (push0R R))
step_C_zero_step
    (c : ℕ) (Ls R : List ℕ) : (encLeft ((c + 1) :: Ls) <{{2}} (0 >> encRight R)) [target_tm]⊢⁺ (encLeft (c :: Ls) <{{2}} (0 >> encRight (1 :: R)))
step_C_zero_sweep
    (c : ℕ) (Ls R : List ℕ) : (encLeft (c :: Ls) <{{2}} (0 >> encRight R)) [target_tm]⊢⁺ evalSegCfg .mDL Ls (push0R (push0R (push01IterR c R)))
step_mDL_nil
    (R : List ℕ) : (evalSegCfg .mDL [] R) [target_tm]⊢⁺ evalSegCfg .mAR [0] R
step_mDL_zero_nil
    (R : List ℕ) : (evalSegCfg .mDL [0] R) [target_tm]⊢⁺ evalSegCfg .mAR [1] R
step_mDL_succ
    (d : ℕ) (Ls R : List ℕ) : (evalSegCfg .mDL ((d + 1) :: Ls) R) [target_tm]⊢⁺ evalSegCfg .mDL (d :: Ls) (0 :: push0R R)
step_mAR_nil
    (L : List ℕ) : (evalSegCfg .mAR L []) [target_tm]⊢⁺ evalSegCfg .mDL L [1]
step_mAR_0_nil
    (L : List ℕ) : (evalSegCfg .mAR L [0]) [target_tm]⊢⁺ evalSegCfg .mAR (incL L) []
step_mAR_0_0_nil
    (L : List ℕ) : (evalSegCfg .mAR L [00]) [target_tm]⊢⁺ evalSegCfg .mAR (0 :: incL L) []
step_mAR_0_0_0_halt
    (L Rt : List ℕ) : (evalSegCfg .mAR L (0 :: 0 :: 0 :: Rt)) [target_tm]⊢⁺ cfgHalt L Rt
step_mAR_0_0_succ
    (z : ℕ) (L Rt : List ℕ) : (evalSegCfg .mAR L (0 :: 0 :: (z + 1) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mAR (0 :: incL L) (z :: Rt)
step_mAR_0_succ
    (z : ℕ) (L Rt : List ℕ) : (evalSegCfg .mAR L (0 :: (z + 1) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mAR (incL L) (z :: Rt)
step_mAR_1_nil
    (L : List ℕ) : (evalSegCfg .mAR L [1]) [target_tm]⊢⁺ evalSegCfg .mAR (1 :: L) []
step_mAR_1_0_nilL
    (Rt : List ℕ) : (evalSegCfg .mAR [] (1 :: 0 :: Rt)) [target_tm]⊢⁺ evalSegCfg .mAR [1] (0 :: push0R Rt)
step_mAR_1_succ
    (z : ℕ) (L Rt : List ℕ) : (evalSegCfg .mAR L (1 :: (z + 1) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mAR (1 :: L) (z :: Rt)
step_mAR_succ2
    (z : ℕ) (L Rt : List ℕ) : (evalSegCfg .mAR L ((z + 2) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mDL L (1 :: z :: Rt)
stepOut_trans
    {c1 c2 : Cfg (Fin 2) (Fin 6)} (h1 : c1 [target_tm]⊢⁺ c2) (h2 : ∃ cfg', (c2 [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)) : ∃ cfg', (c1 [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
step_mAR_zero_drain
    (L Rt : List ℕ) : ∃ cfg', ((evalSegCfg .mAR L (0 :: Rt)) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_step_sound
    (m : SegMode) (L R : List ℕ) : ∃ cfg', ((evalSegCfg m L R) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
step_mDL_zero_cons
    (c : ℕ) (Ls R : List ℕ) : (evalSegCfg .mDL (0 :: c :: Ls) R) [target_tm]⊢⁺ evalSegCfg .mDL Ls (push0R (push0R (push01IterR c R)))
step_mAR_1_0_consL
    (c : ℕ) (Ls Rt : List ℕ) : (evalSegCfg .mAR (c :: Ls) (1 :: 0 :: Rt)) [target_tm]⊢⁺ evalSegCfg .mDL Ls (push0R (push0R (push01IterR c (0 :: push0R Rt))))
segmented_system_closed
    (s : SegState) (_ : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/RWLAccHaltv3.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/RWLAccHaltv3.v): the same table started in another state.

## Wiki and community tracker

- Tracker class: Skelet 1-like Class 2.
- Tracker: simulated to: 1.0e17 steps

## Used here

- DeepMind's map ran here for 52,428,799 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^691.3 steps (trusted).
