# What others know about 1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_HHH1LB.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_HHH1LB.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^1,242 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
drain_ones_step
    (b : ℕ) (Lt : List ℕ) (t : zB) : ((0 >> encLeft b Lt) {{2}}> (1 >> t)) [target_tm]⊢⁺ ((0 >> encLeft (b + 1) Lt) {{2}}> t)
drain_o3Word
    (b : ℕ) (Lt : List ℕ) (c : ℕ) (t : zB) : ((0 >> encLeft b Lt) {{2}}> (o3Word c +> t)) [target_tm]⊢⁺ ((0 >> encLeft (b + c + 3) Lt) {{2}}> t)
step_mCR0_empty
    (b : ℕ) (Lt : List ℕ) : (evalSegCfg .mCR0 (b + 1) Lt .empty) [target_tm]⊢⁺ evalSegCfg .mDR 1 (b :: Lt) .empty
step_mCR0_zsucc
    (b z c : ℕ) (Lt : List ℕ) (rest : List (ℕ × ℕ)) : (evalSegCfg .mCR0 (b + 1) Lt (.runs (z + 1) c rest)) [target_tm]⊢⁺ evalSegCfg .mDR 1 (b :: Lt) (.runs z c rest)
step_mCR0_z0
    (b c : ℕ) (Lt : List ℕ) (rest : List (ℕ × ℕ)) : (evalSegCfg .mCR0 b Lt (.runs 0 c rest)) [target_tm]⊢⁺ evalSegCfg .mCR0 (b + c + 3) Lt (unburyR rest)
step_mDR_1_empty_nil_halt
    (evalSegCfg .mDR 1 [] .empty) [target_tm]⊢⁺ cfgHaltFL 1 []
step_mDR_z0
    (b c : ℕ) (Lt : List ℕ) (rest : List (ℕ × ℕ)) : (evalSegCfg .mDR b Lt (.runs 0 c rest)) [target_tm]⊢⁺ evalSegCfg .mCR0 (b + c + 2) Lt (unburyR rest)
step_mDR_z1
    (b c : ℕ) (Lt : List ℕ) (rest : List (ℕ × ℕ)) : (evalSegCfg .mDR (b + 1) Lt (.runs 1 (c + 1) rest)) [target_tm]⊢⁺ evalSegCfg .mCL (b + 2) Lt (.runs 1 c rest)
step_mDR_z2
    (b c : ℕ) (Lt : List ℕ) (rest : List (ℕ × ℕ)) : (evalSegCfg .mDR (b + 1) Lt (.runs 2 c rest)) [target_tm]⊢⁺ evalSegCfg .mFL (b + 2) Lt (.runs 0 (c + 1) rest)
step_mDR_1_z3_nil_halt
    (zi c : ℕ) (rest : List (ℕ × ℕ)) : (evalSegCfg .mDR 1 [] (.runs (zi + 3) c rest)) [target_tm]⊢⁺ cfgHaltFL 1 ((zi, c) :: rest)
step_mFL_1_nil
    (c : ℕ) (rest : List (ℕ × ℕ)) : (evalSegCfg .mFL 1 [] (.runs 0 c rest)) [target_tm]⊢⁺ evalSegCfg .mCR0 1 [] (.runs 0 c rest)
step_mFL_2_nil_halt
    (c : ℕ) (rest : List (ℕ × ℕ)) : (evalSegCfg .mFL 2 [] (.runs 0 c rest)) [target_tm]⊢⁺ cfgHaltFL (c + 3) rest
step_mFL_2_ones_sweep
    (Lt : List ℕ) (c : ℕ) (rest : List (ℕ × ℕ)) : (evalSegCfg .mFL 2 Lt (.runs 0 c rest)) [target_tm]⊢* evalSegCfg .mFL 2 (sweepOnesFL Lt c).1 (.runs 0 (sweepOnesFL Lt c).2 rest)
step_mFL_succ3
    (b0 c : ℕ) (Lt : List ℕ) (rest : List (ℕ × ℕ)) : (evalSegCfg .mFL (b0 + 3) Lt (.runs 0 c rest)) [target_tm]⊢⁺ evalSegCfg .mCL b0 Lt (.runs 1 (c + 2) rest)
step_mCL_0_nil
    (z c : ℕ) (rest : List (ℕ × ℕ)) : (evalSegCfg .mCL 0 [] (.runs (z + 1) c rest)) [target_tm]⊢⁺ evalSegCfg .mDR 1 [] (.runs (z + 1) c rest)
step_mCL_1_nil
    (z c : ℕ) (rest : List (ℕ × ℕ)) : (evalSegCfg .mCL 1 [] (.runs (z + 1) c rest)) [target_tm]⊢⁺ evalSegCfg .mCR0 1 [] (.runs (z + 1) c rest)
step_mCL_2_nil
    (z c : ℕ) (rest : List (ℕ × ℕ)) : (evalSegCfg .mCL 2 [] (.runs (z + 1) c rest)) [target_tm]⊢⁺ evalSegCfg .mCL 1 [] (.runs (z + 3) c rest)
step_mCL_succ3
    (b0 z c : ℕ) (Lt : List ℕ) (rest : List (ℕ × ℕ)) : (evalSegCfg .mCL (b0 + 3) Lt (.runs (z + 1) c rest)) [target_tm]⊢⁺ evalSegCfg .mCR0 (b0 + 1) Lt (.runs (z + 2) c rest)
segmented_step_sound
    (m : SegMode) (b : ℕ) (Lt : List ℕ) (R : RRight) (hv : ValidSeg (m, b, Lt, R)) : ∃ cfg', ((evalSegCfg m b Lt R) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
step_mDR_1_empty_cons
    (a : ℕ) (Lt : List ℕ) : (evalSegCfg .mDR 1 (a :: Lt) .empty) [target_tm]⊢⁺ evalSegCfg .mFL (a + 1) Lt (.runs 0 1 [])
step_mDR_1_z3_cons
    (a zi c : ℕ) (Lt : List ℕ) (rest : List (ℕ × ℕ)) : (evalSegCfg .mDR 1 (a :: Lt) (.runs (zi + 3) c rest)) [target_tm]⊢⁺ evalSegCfg .mFL (a + 1) Lt (.runs 0 1 ((zi, c) :: rest))
step_mFL_1_cons
    (a c : ℕ) (Lt : List ℕ) (rest : List (ℕ × ℕ)) : (evalSegCfg .mFL 1 (a :: Lt) (.runs 0 c rest)) [target_tm]⊢⁺ evalSegCfg .mCR0 (a + 1) Lt (.runs 0 (c + 1) rest)
step_mFL_2_cons
    (a c : ℕ) (Lt : List ℕ) (rest : List (ℕ × ℕ)) : (evalSegCfg .mFL 2 (a :: Lt) (.runs 0 c rest)) [target_tm]⊢⁺ evalSegCfg .mFL (a + 1) Lt (.runs 0 (c + 3) rest)
step_mCL_0_cons
    (a z c : ℕ) (Lt : List ℕ) (rest : List (ℕ × ℕ)) : (evalSegCfg .mCL 0 (a :: Lt) (.runs (z + 1) c rest)) [target_tm]⊢⁺ evalSegCfg .mDR (a + 2) Lt (.runs (z + 1) c rest)
step_mCL_1_cons
    (a z c : ℕ) (Lt : List ℕ) (rest : List (ℕ × ℕ)) : (evalSegCfg .mCL 1 (a :: Lt) (.runs (z + 1) c rest)) [target_tm]⊢⁺ evalSegCfg .mCR0 (a + 2) Lt (.runs (z + 1) c rest)
step_mCL_2_cons
    (a z c : ℕ) (Lt : List ℕ) (rest : List (ℕ × ℕ)) : (evalSegCfg .mCL 2 (a :: Lt) (.runs (z + 1) c rest)) [target_tm]⊢⁺ evalSegCfg .mCL (a + 2) Lt (.runs (z + 3) c rest)
segmented_system_closed
    ∀ s : SegState, ValidSeg s → ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_RegularPairs.v, line 407](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_RegularPairs.v#L407): `guarded:  c0 -[tm]->* (D,(l,1,r)) -> exists t,r=[1]*>t`

## Wiki and community tracker

- Tracker class: Quadratic Mess.
- Newer tracker: Short lists of counters, with the main rules known. Slightly changed tapes do halt, so a proof has to use what the real run keeps.
- Tracker: simulated to: 1.5e79 steps

## Used here

- DeepMind's map ran here for 310,378,495 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^17.6 steps (trusted).
- DeepMind states a deeper reach (10^1,242).
