# What others know about 1RB0RB_1LC1RA_1LF0LD_0LE1LD_1RA1LC_---1LA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RB_1LC1RA_1LF0LD_0LE1LD_1RA1LC_HHH1LA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0RB_1LC1RA_1LF0LD_0LE1LD_1RA1LC_HHH1LA.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^17.3 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalSegCfg .mEB [] 0 [01]
step_mBB_nil_zero
    (c : ℕ) (Rp : List ℕ) : (evalSegCfg .mBB [] c (0 :: Rp)) [target_tm]⊢⁺ evalSegCfg .mBB [] (c + 1) Rp
step_mBB_nil_succ
    (c d : ℕ) (Rp : List ℕ) : (evalSegCfg .mBB [] c ((d + 1) :: Rp)) [target_tm]⊢⁺ evalSegCfg .mBR [] (c + 1) (d :: Rp)
step_mBB_nil_0_nil
    (evalSegCfg .mBB [] 0 []) [target_tm]⊢⁺ evalSegCfg .mEB [] 0 [01]
step_mBB_nil_succ_nil
    (c : ℕ) : (evalSegCfg .mBB [] (c + 1) []) [target_tm]⊢⁺ evalSegCfg .mEL [] (c + 1) [00]
step_mBR_zero
    (L : List ℕ) (c : ℕ) (Rp : List ℕ) : (evalSegCfg .mBR L c (0 :: Rp)) [target_tm]⊢⁺ evalSegCfg .mDB L c (incR Rp)
step_mBR_one
    (L : List ℕ) (c : ℕ) (Rp : List ℕ) : (evalSegCfg .mBR L c (1 :: Rp)) [target_tm]⊢⁺ evalSegCfg .mBB (0 :: L) c Rp
step_mBR_succ2
    (L : List ℕ) (c d : ℕ) (Rp : List ℕ) : (evalSegCfg .mBR L c ((d + 2) :: Rp)) [target_tm]⊢⁺ evalSegCfg .mBR (0 :: L) c (d :: Rp)
step_mDB_nil_0_halt
    (R : List ℕ) : (evalSegCfg .mDB [] 0 R) [target_tm]⊢⁺ cfgHalt R
step_mDB_nil_succ
    (c : ℕ) (R : List ℕ) : (evalSegCfg .mDB [] (c + 1) R) [target_tm]⊢⁺ evalSegCfg .mBR [0] c (incR R)
step_mDB_zero
    (Lp : List ℕ) (c : ℕ) (R : List ℕ) : (evalSegCfg .mDB (0 :: Lp) c R) [target_tm]⊢⁺ evalSegCfg .mBB Lp c (incR (incR R))
step_mDB_succ
    (a : ℕ) (Lp : List ℕ) (c : ℕ) (R : List ℕ) : (evalSegCfg .mDB ((a + 1) :: Lp) c R) [target_tm]⊢⁺ evalSegCfg .mBR (0 :: a :: Lp) c (incR R)
step_mEB_nil_0
    (R : List ℕ) : (evalSegCfg .mEB [] 0 R) [target_tm]⊢⁺ evalSegCfg .mBB [0] 0 R
step_mEB_nil_1
    (R : List ℕ) : (evalSegCfg .mEB [] 1 R) [target_tm]⊢⁺ evalSegCfg .mEB [] 0 (0 :: 1 :: R)
step_mEB_nil_succ2
    (c : ℕ) (R : List ℕ) : (evalSegCfg .mEB [] (c + 2) R) [target_tm]⊢⁺ evalSegCfg .mEL [] (c + 1) (0 :: 0 :: R)
step_mEB_zero
    (Lp : List ℕ) (c : ℕ) (R : List ℕ) : (evalSegCfg .mEB (0 :: Lp) c R) [target_tm]⊢⁺ evalSegCfg .mDB Lp c (0 :: R)
step_mEB_succ
    (a : ℕ) (Lp : List ℕ) (c : ℕ) (R : List ℕ) : (evalSegCfg .mEB ((a + 1) :: Lp) c R) [target_tm]⊢⁺ evalSegCfg .mEL (a :: Lp) c (0 :: 0 :: R)
step_mEL_nil_1
    (R : List ℕ) : (evalSegCfg .mEL [] 1 R) [target_tm]⊢⁺ evalSegCfg .mEB [] 0 (incR R)
step_mEL_nil_succ2
    (c : ℕ) (R : List ℕ) : (evalSegCfg .mEL [] (c + 2) R) [target_tm]⊢⁺ evalSegCfg .mEL [] (c + 1) (incR (incR R))
step_mEL_succ
    (a : ℕ) (Lp : List ℕ) (c : ℕ) (R : List ℕ) : (evalSegCfg .mEL ((a + 1) :: Lp) c R) [target_tm]⊢⁺ evalSegCfg .mEL (a :: Lp) c (incR (incR R))
step_mEL_drain
    (a : ℕ) (Lp : List ℕ) (c : ℕ) (R : List ℕ) : (evalSegCfg .mEL ((a + 1) :: Lp) c R) [target_tm]⊢⁺ evalSegCfg .mEB Lp c (incR2Iter (a + 1) R)
step_mEL_even_drain
    (c : ℕ) (R : List ℕ) : (evalSegCfg .mEL [] (c + 1) R) [target_tm]⊢⁺ evalSegCfg .mEB [] 0 (incR (incR2Iter c R))
step_mBB_all
    (L : List ℕ) (c : ℕ) (R : List ℕ) : ∃ cfg', ((evalSegCfg .mBB L c R) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
step_mEB_all
    (L : List ℕ) (c : ℕ) (R : List ℕ) : ∃ cfg', ((evalSegCfg .mEB L c R) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_step_sound
    (m : SegMode) (L : List ℕ) (c : ℕ) (R : List ℕ) (_ : ValidSeg (m, L, c, R)) : ∃ cfg', ((evalSegCfg m L c R) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
step_mBB_cons_nil
    (a : ℕ) (Lp : List ℕ) (c : ℕ) : (evalSegCfg .mBB (a :: Lp) c []) [target_tm]⊢⁺ evalSegCfg .mEL (a :: Lp) c [00]
step_mBB_cons_zero
    (a : ℕ) (Lp : List ℕ) (c : ℕ) (Rp : List ℕ) : (evalSegCfg .mBB (a :: Lp) c (0 :: Rp)) [target_tm]⊢⁺ evalSegCfg .mBB ((a + 1) :: Lp) c Rp
step_mBB_cons_succ
    (a d : ℕ) (Lp : List ℕ) (c : ℕ) (Rp : List ℕ) : (evalSegCfg .mBB (a :: Lp) c ((d + 1) :: Rp)) [target_tm]⊢⁺ evalSegCfg .mBR ((a + 1) :: Lp) c (d :: Rp)
step_mBB_cons_sweep
    (R : List ℕ) (a : ℕ) (Lp : List ℕ) (c : ℕ) : (evalSegCfg .mBB (a :: Lp) c R) [target_tm]⊢⁺ evalCfg (nextMBBCons R a Lp c)
segmented_system_closed
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

## Wiki and community tracker

- Tracker class: Shift-overflow bouncer counter.
- Newer tracker: A family of five-run tapes. The first level lasts about 2^2800 records.
- Tracker: simulated to: 1.0e17 steps

## Used here

- DeepMind's map ran here for 234,881,023 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^39.2 steps (native).
