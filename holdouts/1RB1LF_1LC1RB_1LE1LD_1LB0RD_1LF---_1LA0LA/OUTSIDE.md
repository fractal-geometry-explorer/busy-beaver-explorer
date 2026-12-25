# What others know about 1RB1LF_1LC1RB_1LE1LD_1LB0RD_1LF---_1LA0LA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LF_1LC1RB_1LE1LD_1LB0RD_1LFHHH_1LA0LA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1LF_1LC1RB_1LE1LD_1LB0RD_1LFHHH_1LA0LA.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^4,448 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
step_mBR_succ
    (d : ℕ) (Os Z : List ℕ) : (evalSegCfg .mBR (d + 1) Os Z) [target_tm]⊢⁺ evalSegCfg .mBR d Os (0 :: Z)
step_mBR_zero_nil
    (Z : List ℕ) : (evalSegCfg .mBR 0 [] Z) [target_tm]⊢⁺ evalSegCfg .mCL 0 [] (0 :: Z)
step_mBR_drain_nil
    (d : ℕ) (Z : List ℕ) : (evalSegCfg .mBR d [] Z) [target_tm]⊢⁺ evalSegCfg .mCL 0 [] (prependZeros (d + 1) Z)
step_mDR_succ
    (d : ℕ) (Os Z : List ℕ) : (evalSegCfg .mDR (d + 1) Os Z) [target_tm]⊢⁺ evalSegCfg .mDR d Os (push0Z Z)
step_mDR_zero_nil
    (Z : List ℕ) : (evalSegCfg .mDR 0 [] Z) [target_tm]⊢⁺ evalSegCfg .mCL 1 [] Z
step_mDR_drain_nil
    (d : ℕ) (Z : List ℕ) : (evalSegCfg .mDR d [] Z) [target_tm]⊢⁺ evalSegCfg .mCL 1 [] (iterPush0Z d Z)
step_mFL_nil
    (d : ℕ) (Os : List ℕ) : (evalSegCfg .mFL d Os []) [target_tm]⊢⁺ evalSegCfg .mBR (d + 1) Os [0]
step_mFL_z0_nil
    (d : ℕ) (Os : List ℕ) : (evalSegCfg .mFL d Os [0]) [target_tm]⊢⁺ evalSegCfg .mCL (d + 1) Os [0]
step_mFL_z00
    (d : ℕ) (Os Zs : List ℕ) : (evalSegCfg .mFL d Os (0 :: 0 :: Zs)) [target_tm]⊢⁺ evalSegCfg .mFL 0 (d :: Os) Zs
step_mFL_z00_sweep
    ∀ (Z Os : List ℕ), (evalSegCfg .mFL 0 Os Z) [target_tm]⊢* evalSegCfg .mFL 0 (sweepZeroPairs Z Os).2 (sweepZeroPairs Z Os).1
step_mFL_z0_zsucc
    (d z2 : ℕ) (Os Zs2 : List ℕ) : (evalSegCfg .mFL d Os (0 :: (z2 + 1) :: Zs2)) [target_tm]⊢⁺ evalSegCfg .mCL (d + 1) Os (0 :: z2 :: Zs2)
step_mFL_z1
    (d : ℕ) (Os Zs : List ℕ) : (evalSegCfg .mFL d Os (1 :: Zs)) [target_tm]⊢⁺ evalSegCfg .mFL (d + 2) Os Zs
step_mFL_zge2
    (d z : ℕ) (Os Zs : List ℕ) : (evalSegCfg .mFL d Os ((z + 2) :: Zs)) [target_tm]⊢⁺ evalSegCfg .mBR (d + 1) Os (0 :: z :: Zs)
step_mCL_nil
    (d : ℕ) (Os : List ℕ) : (evalSegCfg .mCL d Os []) [target_tm]⊢⁺ evalSegCfg .mFL (d + 2) Os []
step_mCL_z0_nil
    (d : ℕ) (Os : List ℕ) : (evalSegCfg .mCL d Os [0]) [target_tm]⊢⁺ evalSegCfg .mCL (d + 3) Os []
step_mCL_z00
    (d : ℕ) (Os Zs2 : List ℕ) : (evalSegCfg .mCL d Os (0 :: 0 :: Zs2)) [target_tm]⊢⁺ evalSegCfg .mDR (d + 1) Os (push0Z Zs2)
step_mCL_z01
    (d : ℕ) (Os Zs2 : List ℕ) : (evalSegCfg .mCL d Os (0 :: 1 :: Zs2)) [target_tm]⊢⁺ evalSegCfg .mBR (d + 2) Os (0 :: Zs2)
step_mCL_z0_zge2
    (d z2 : ℕ) (Os Zs2 : List ℕ) : (evalSegCfg .mCL d Os (0 :: (z2 + 2) :: Zs2)) [target_tm]⊢⁺ evalSegCfg .mCL (d + 3) Os (z2 :: Zs2)
step_mCL_z1_halt
    (d : ℕ) (Os Zs : List ℕ) : (evalSegCfg .mCL d Os (1 :: Zs)) [target_tm]⊢⁺ cfgHaltE d Os Zs
step_mCL_zge2
    (d z : ℕ) (Os Zs : List ℕ) : (evalSegCfg .mCL d Os ((z + 2) :: Zs)) [target_tm]⊢⁺ evalSegCfg .mFL (d + 2) Os (z :: Zs)
segmented_step_sound
    (m : SegMode) (d : ℕ) (Os Z : List ℕ) (hv : ValidSeg (m, d, Os, Z)) : ∃ cfg', ((evalSegCfg m d Os Z) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
step_mBR_zero_cons
    (a : ℕ) (Os Z : List ℕ) : (evalSegCfg .mBR 0 (a :: Os) Z) [target_tm]⊢⁺ evalSegCfg .mCL (a + 1) Os (0 :: Z)
step_mBR_drain_cons
    (d a : ℕ) (Os Z : List ℕ) : (evalSegCfg .mBR d (a :: Os) Z) [target_tm]⊢⁺ evalSegCfg .mCL (a + 1) Os (prependZeros (d + 1) Z)
step_mDR_zero_cons
    (a : ℕ) (Os Z : List ℕ) : (evalSegCfg .mDR 0 (a :: Os) Z) [target_tm]⊢⁺ evalSegCfg .mCL (a + 2) Os Z
step_mDR_drain_cons
    (d a : ℕ) (Os Z : List ℕ) : (evalSegCfg .mDR d (a :: Os) Z) [target_tm]⊢⁺ evalSegCfg .mCL (a + 2) Os (iterPush0Z d Z)
segmented_system_closed
    ∀ s : SegState, ValidSeg s → ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/CPS_LRU_v3.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/CPS_LRU_v3.v): the same table started in another state.
- [verify/Eqv_WordPairs.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_WordPairs.v): the same table started in another state.
- [verify/Eqv_v2.v, line 23350](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L23350): proved to halt together with `1LB1RA_1LC1LF_1LD---_1LE0LE_1RA1LD_1LA0RF`
- [verify/Eqv_v3.v, line 2421](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L2421): proved to halt together with `1RB1LF_1LC1RB_0LE1LD_1LB0RD_1RF---_1LA0LA`
- [verify/RWL_mod_v3.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/RWL_mod_v3.v): the same table started in another state.

## Wiki and community tracker

- Tracker class: Shift-overflow structural counter.
- Newer tracker: Nested shift-overflow counters on 2-cell units with base-4 levels. The first overflow freezes the old tape.
- Tracker: simulated to: 1.0e17 steps

## Used here

- DeepMind's map ran here for 301,989,887 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^17.8 steps (trusted).
- Our own model ran deeper, a run that the ledger does not count: 10^4475 steps without a halt (`README.md`, computed; `tools/outside/our_depths.json`).
