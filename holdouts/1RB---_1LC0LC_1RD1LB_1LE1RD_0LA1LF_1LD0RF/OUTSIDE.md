# What others know about 1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RBHHH_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RBHHH_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^92.2 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
step_mDR_succ
    (d : ℕ) (Os Z : List ℕ) : (evalSegCfg .mDR (d + 1) Os Z) [target_tm]⊢⁺ evalSegCfg .mDR d Os (0 :: Z)
step_mDR_zero_nil
    (Z : List ℕ) : (evalSegCfg .mDR 0 [] Z) [target_tm]⊢⁺ evalSegCfg .mEL 0 [] (0 :: Z)
step_mDR_drain_nil
    (d : ℕ) (Z : List ℕ) : (evalSegCfg .mDR d [] Z) [target_tm]⊢⁺ evalSegCfg .mEL 0 [] (prependZeros (d + 1) Z)
step_mFR_succ
    (d : ℕ) (Os Z : List ℕ) : (evalSegCfg .mFR (d + 1) Os Z) [target_tm]⊢⁺ evalSegCfg .mFR d Os (push0Z Z)
step_mFR_zero_nil
    (Z : List ℕ) : (evalSegCfg .mFR 0 [] Z) [target_tm]⊢⁺ evalSegCfg .mEL 1 [] Z
step_mFR_drain_nil
    (d : ℕ) (Z : List ℕ) : (evalSegCfg .mFR d [] Z) [target_tm]⊢⁺ evalSegCfg .mEL 1 [] (iterPush0Z d Z)
step_mBL_nil
    (d : ℕ) (Os : List ℕ) : (evalSegCfg .mBL d Os []) [target_tm]⊢⁺ evalSegCfg .mDR (d + 1) Os [0]
step_mBL_z0_nil
    (d : ℕ) (Os : List ℕ) : (evalSegCfg .mBL d Os [0]) [target_tm]⊢⁺ evalSegCfg .mEL (d + 1) Os [0]
step_mBL_z00
    (d : ℕ) (Os Zs : List ℕ) : (evalSegCfg .mBL d Os (0 :: 0 :: Zs)) [target_tm]⊢⁺ evalSegCfg .mBL 0 (d :: Os) Zs
step_mBL_z00_sweep
    ∀ (Z Os : List ℕ), (evalSegCfg .mBL 0 Os Z) [target_tm]⊢* evalSegCfg .mBL 0 (sweepZeroPairs Z Os).2 (sweepZeroPairs Z Os).1
step_mBL_z0_zsucc
    (d z2 : ℕ) (Os Zs2 : List ℕ) : (evalSegCfg .mBL d Os (0 :: (z2 + 1) :: Zs2)) [target_tm]⊢⁺ evalSegCfg .mEL (d + 1) Os (0 :: z2 :: Zs2)
step_mBL_z1
    (d : ℕ) (Os Zs : List ℕ) : (evalSegCfg .mBL d Os (1 :: Zs)) [target_tm]⊢⁺ evalSegCfg .mBL (d + 2) Os Zs
step_mBL_zge2
    (d z : ℕ) (Os Zs : List ℕ) : (evalSegCfg .mBL d Os ((z + 2) :: Zs)) [target_tm]⊢⁺ evalSegCfg .mDR (d + 1) Os (0 :: z :: Zs)
step_mEL_nil
    (d : ℕ) (Os : List ℕ) : (evalSegCfg .mEL d Os []) [target_tm]⊢⁺ evalSegCfg .mBL (d + 2) Os []
step_mEL_z0_nil
    (d : ℕ) (Os : List ℕ) : (evalSegCfg .mEL d Os [0]) [target_tm]⊢⁺ evalSegCfg .mEL (d + 3) Os []
step_mEL_z00
    (d : ℕ) (Os Zs2 : List ℕ) : (evalSegCfg .mEL d Os (0 :: 0 :: Zs2)) [target_tm]⊢⁺ evalSegCfg .mFR (d + 1) Os (push0Z Zs2)
step_mEL_z01
    (d : ℕ) (Os Zs2 : List ℕ) : (evalSegCfg .mEL d Os (0 :: 1 :: Zs2)) [target_tm]⊢⁺ evalSegCfg .mDR (d + 2) Os (0 :: Zs2)
step_mEL_z0_zge2
    (d z2 : ℕ) (Os Zs2 : List ℕ) : (evalSegCfg .mEL d Os (0 :: (z2 + 2) :: Zs2)) [target_tm]⊢⁺ evalSegCfg .mEL (d + 3) Os (z2 :: Zs2)
step_mEL_z1_halt
    (d : ℕ) (Os Zs : List ℕ) : (evalSegCfg .mEL d Os (1 :: Zs)) [target_tm]⊢⁺ cfgHaltA d Os Zs
step_mEL_zge2
    (d z : ℕ) (Os Zs : List ℕ) : (evalSegCfg .mEL d Os ((z + 2) :: Zs)) [target_tm]⊢⁺ evalSegCfg .mBL (d + 2) Os (z :: Zs)
segmented_step_sound
    (m : SegMode) (d : ℕ) (Os Z : List ℕ) (hv : ValidSeg (m, d, Os, Z)) : ∃ cfg', ((evalSegCfg m d Os Z) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
step_mDR_zero_cons
    (a : ℕ) (Os Z : List ℕ) : (evalSegCfg .mDR 0 (a :: Os) Z) [target_tm]⊢⁺ evalSegCfg .mEL (a + 1) Os (0 :: Z)
step_mDR_drain_cons
    (d a : ℕ) (Os Z : List ℕ) : (evalSegCfg .mDR d (a :: Os) Z) [target_tm]⊢⁺ evalSegCfg .mEL (a + 1) Os (prependZeros (d + 1) Z)
step_mFR_zero_cons
    (a : ℕ) (Os Z : List ℕ) : (evalSegCfg .mFR 0 (a :: Os) Z) [target_tm]⊢⁺ evalSegCfg .mEL (a + 2) Os Z
step_mFR_drain_cons
    (d a : ℕ) (Os Z : List ℕ) : (evalSegCfg .mFR d (a :: Os) Z) [target_tm]⊢⁺ evalSegCfg .mEL (a + 2) Os (iterPush0Z d Z)
segmented_system_closed
    ∀ s : SegState, ValidSeg s → ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_WordPairs.v, line 418](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_WordPairs.v#L418): `f_spec:  match f c with | Some c' => to_config b c -[machine b]->+ to_config b c' | None => halts (machine b) (to_config b c) end`
- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.
- [verify/Eqv_v3.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v): the same table started in another state.
- [verify/RWL_mod_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/RWL_mod_v2.v): the same table started in another state.
- [verify/RWL_mod_v3.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/RWL_mod_v3.v): the same table started in another state.

## Wiki and community tracker

- Tracker class: Shift-overflow structural counter.
- Tracker note: Notes
- Newer tracker: Nested shift-overflow counters on 2-cell units with base-4 levels. The first overflow freezes the old tape.
- Tracker: simulated to: 1.1e17 steps

## Used here

- DeepMind's map ran here for 369,098,751 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^15.4 steps (trusted).
- DeepMind states a deeper reach (10^92.2).
