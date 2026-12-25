# What others know about 1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LDHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LDHHH.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^116.0 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalSegCfg .mCR [00] []
step_B_zero_base
    (L Rs : List ℕ) : ((0 >> encLeft L) {{1}}> encRight (0 :: Rs)) [target_tm]⊢⁺ evalSegCfg .mCR (push0L (push0L L)) Rs
step_B_zero_step
    (c : ℕ) (L Rs : List ℕ) : ((0 >> encLeft L) {{1}}> encRight ((c + 1) :: Rs)) [target_tm]⊢⁺ ((0 >> encLeft (1 :: L)) {{1}}> encRight (c :: Rs))
step_B_zero_sweep
    (c : ℕ) (L Rs : List ℕ) : ((0 >> encLeft L) {{1}}> encRight (c :: Rs)) [target_tm]⊢⁺ evalSegCfg .mCR (push0L (push0L (push01IterL c L))) Rs
step_mCR_nil
    (L : List ℕ) : (evalSegCfg .mCR L []) [target_tm]⊢⁺ evalSegCfg .mDL L [0]
step_mCR_zero_nil
    (L : List ℕ) : (evalSegCfg .mCR L [0]) [target_tm]⊢⁺ evalSegCfg .mDL L [1]
step_mCR_succ
    (d : ℕ) (L Rs : List ℕ) : (evalSegCfg .mCR L ((d + 1) :: Rs)) [target_tm]⊢⁺ evalSegCfg .mCR (0 :: push0L L) (d :: Rs)
step_mDL_nil
    (R : List ℕ) : (evalSegCfg .mDL [] R) [target_tm]⊢⁺ evalSegCfg .mCR [1] R
step_mDL_0_nil
    (R : List ℕ) : (evalSegCfg .mDL [0] R) [target_tm]⊢⁺ evalSegCfg .mDL [] (incR R)
step_mDL_0_0_nil
    (R : List ℕ) : (evalSegCfg .mDL [00] R) [target_tm]⊢⁺ evalSegCfg .mDL [] (0 :: incR R)
step_mDL_0_0_0_halt
    (Lt R : List ℕ) : (evalSegCfg .mDL (0 :: 0 :: 0 :: Lt) R) [target_tm]⊢⁺ cfgHalt Lt R
step_mDL_0_0_succ
    (z : ℕ) (Lt R : List ℕ) : (evalSegCfg .mDL (0 :: 0 :: (z + 1) :: Lt) R) [target_tm]⊢⁺ evalSegCfg .mDL (z :: Lt) (0 :: incR R)
step_mDL_0_succ
    (z : ℕ) (Lt R : List ℕ) : (evalSegCfg .mDL (0 :: (z + 1) :: Lt) R) [target_tm]⊢⁺ evalSegCfg .mDL (z :: Lt) (incR R)
step_mDL_1_nil
    (R : List ℕ) : (evalSegCfg .mDL [1] R) [target_tm]⊢⁺ evalSegCfg .mDL [] (1 :: R)
step_mDL_1_0_nilR
    (Lt : List ℕ) : (evalSegCfg .mDL (1 :: 0 :: Lt) []) [target_tm]⊢⁺ evalSegCfg .mDL (0 :: push0L Lt) [1]
step_mDL_1_succ
    (z : ℕ) (Lt R : List ℕ) : (evalSegCfg .mDL (1 :: (z + 1) :: Lt) R) [target_tm]⊢⁺ evalSegCfg .mDL (z :: Lt) (1 :: R)
step_mDL_succ2
    (z : ℕ) (Lt R : List ℕ) : (evalSegCfg .mDL ((z + 2) :: Lt) R) [target_tm]⊢⁺ evalSegCfg .mCR (1 :: z :: Lt) R
stepOut_trans
    {c1 c2 : Cfg (Fin 2) (Fin 6)} (h1 : c1 [target_tm]⊢⁺ c2) (h2 : ∃ cfg', (c2 [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)) : ∃ cfg', (c1 [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
step_mDL_zero_drain
    (Lt R : List ℕ) : ∃ cfg', ((evalSegCfg .mDL (0 :: Lt) R) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_step_sound
    (m : SegMode) (L R : List ℕ) : ∃ cfg', ((evalSegCfg m L R) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
step_mCR_zero_cons
    (c : ℕ) (L Rs : List ℕ) : (evalSegCfg .mCR L (0 :: c :: Rs)) [target_tm]⊢⁺ evalSegCfg .mCR (push0L (push0L (push01IterL c L))) Rs
step_mDL_1_0_consR
    (c : ℕ) (Lt Rs : List ℕ) : (evalSegCfg .mDL (1 :: 0 :: Lt) (c :: Rs)) [target_tm]⊢⁺ evalSegCfg .mCR (push0L (push0L (push01IterL c (0 :: push0L Lt)))) Rs
segmented_system_closed
    (s : SegState) (_ : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/RWLAccHaltv3.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/RWLAccHaltv3.v): the same table started in another state.

## Wiki and community tracker

- Tracker class: Skelet 1-like Class 2.
- Tracker: simulated to: 1.0e17 steps

## Used here

- DeepMind's map ran here for 34,603,007 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^1,067 steps (trusted).
