# What others know about 1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RD_1LC1RA_HHH1LD_1LE0RA_1LF0LE_0RB0LB.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RD_1LC1RA_HHH1LD_1LE0RA_1LF0LE_0RB0LB.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^6.2 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalSegCfg .mB [] 1 []
step_C_nil_1
    (R : List ℕ) : (cfgC [] 1 R) [target_tm]⊢⁺ evalSegCfg .mEL [] 0 (0 :: 0 :: R)
step_C_nil_succ2
    (b : ℕ) (R : List ℕ) : (cfgC [] (b + 2) R) [target_tm]⊢⁺ evalSegCfg .mAR0 [] b (0 :: R)
step_C_0
    (L : List ℕ) (b : ℕ) (R : List ℕ) : (cfgC (0 :: L) b R) [target_tm]⊢⁺ evalSegCfg .mEL L b (0 :: 0 :: R)
step_C_succ
    (m : ℕ) (L : List ℕ) (b : ℕ) (R : List ℕ) : (cfgC ((m + 1) :: L) b R) [target_tm]⊢⁺ evalSegCfg .mAR0 (m :: L) b (0 :: R)
step_mAR0_nil
    (L : List ℕ) (b : ℕ) : (evalSegCfg .mAR0 L b []) [target_tm]⊢⁺ evalSegCfg .mB (0 :: L) b []
step_mAR0_0
    (L : List ℕ) (b : ℕ) (R : List ℕ) : (evalSegCfg .mAR0 L b (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mD (0 :: L) b R
step_mAR0_succ
    (k : ℕ) (L : List ℕ) (b : ℕ) (R : List ℕ) : (evalSegCfg .mAR0 L b ((k + 1) :: R)) [target_tm]⊢⁺ evalSegCfg .mB (0 :: L) b (k :: R)
step_mD_nil
    (L : List ℕ) (b : ℕ) : (evalSegCfg .mD L b []) [target_tm]⊢⁺ evalSegCfg .mEL L b [0]
step_mD_0
    (L : List ℕ) (b : ℕ) (R : List ℕ) : (evalSegCfg .mD L b (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mAR0 L b R
step_mD_succ
    (k : ℕ) (L : List ℕ) (b : ℕ) (R : List ℕ) : (evalSegCfg .mD L b ((k + 1) :: R)) [target_tm]⊢⁺ evalSegCfg .mEL L b (0 :: k :: R)
step_mB_nil_to_C
    (L : List ℕ) (b : ℕ) : (evalSegCfg .mB L b []) [target_tm]⊢⁺ cfgC L b [0]
step_mB_0_nil
    (L : List ℕ) (b : ℕ) : (evalSegCfg .mB L b [0]) [target_tm]⊢⁺ evalSegCfg .mB (push11L L b).1 (push11L L b).2 []
step_mB_0_0
    (L : List ℕ) (b : ℕ) (R : List ℕ) : (evalSegCfg .mB L b (0 :: 0 :: R)) [target_tm]⊢⁺ evalSegCfg .mD (push11L L b).1 (push11L L b).2 R
step_mB_0_succ
    (k : ℕ) (L : List ℕ) (b : ℕ) (R : List ℕ) : (evalSegCfg .mB L b (0 :: (k + 1) :: R)) [target_tm]⊢⁺ evalSegCfg .mB (push11L L b).1 (push11L L b).2 (k :: R)
step_mB_succ_to_C
    (k : ℕ) (L : List ℕ) (b : ℕ) (R : List ℕ) : (evalSegCfg .mB L b ((k + 1) :: R)) [target_tm]⊢⁺ cfgC L b (0 :: k :: R)
step_mEL_nil_0
    (R : List ℕ) : (evalSegCfg .mEL [] 0 R) [target_tm]⊢⁺ evalSegCfg .mB [] 0 (0 :: R)
step_mEL_nil_step
    (b : ℕ) (R : List ℕ) : (evalSegCfg .mEL [] (b + 1) R) [target_tm]⊢⁺ evalSegCfg .mEL [] b (push0R R)
step_mEL_nil_succ
    (b : ℕ) (R : List ℕ) : (evalSegCfg .mEL [] (b + 1) R) [target_tm]⊢⁺ evalSegCfg .mB [] 0 (0 :: push0Iter (b + 1) R)
step_mEL_0
    (L : List ℕ) (b : ℕ) (R : List ℕ) : (evalSegCfg .mEL (0 :: L) b R) [target_tm]⊢⁺ evalSegCfg .mFL L b (0 :: push0R R)
step_mEL_succ
    (m : ℕ) (L : List ℕ) (b : ℕ) (R : List ℕ) : (evalSegCfg .mEL ((m + 1) :: L) b R) [target_tm]⊢⁺ evalSegCfg .mEL (m :: L) b (push0R (push0R R))
step_mFL_nil_0
    (R : List ℕ) : (evalSegCfg .mFL [] 0 R) [target_tm]⊢⁺ evalSegCfg .mB [] 0 R
step_mFL_nil_1_to_C
    (R : List ℕ) : (evalSegCfg .mFL [] 1 R) [target_tm]⊢⁺ cfgC [] 0 (0 :: push0R R)
step_mFL_nil_succ2
    (b : ℕ) (R : List ℕ) : (evalSegCfg .mFL [] (b + 2) R) [target_tm]⊢⁺ evalSegCfg .mB [] (b + 2) R
step_mFL_0_to_C
    (L : List ℕ) (b : ℕ) (R : List ℕ) : (evalSegCfg .mFL (0 :: L) b R) [target_tm]⊢⁺ cfgC L b (0 :: push0R R)
step_mFL_succ
    (m : ℕ) (L : List ℕ) (b : ℕ) (R : List ℕ) : (evalSegCfg .mFL ((m + 1) :: L) b R) [target_tm]⊢⁺ evalSegCfg .mB ((m + 1) :: L) b R
stepOut_trans
    {c1 c2 : Cfg (Fin 2) (Fin 6)} (h1 : c1 [target_tm]⊢⁺ c2) (h2 : ∃ cfg', (c2 [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)) : ∃ cfg', (c1 [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
step_mB_zero_drain
    (L : List ℕ) (b : ℕ) (R : List ℕ) : ∃ cfg', ((evalSegCfg .mB L b (0 :: R)) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_step_sound
    (m : SegMode) (L : List ℕ) (b : ℕ) (R : List ℕ) : ∃ cfg', ((evalSegCfg m L b R) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
step_C_closed
    (L : List ℕ) (b : ℕ) (R : List ℕ) {c₀ : Cfg (Fin 2) (Fin 6)} (hc₀ : c₀ [target_tm]⊢⁺ cfgC L b R) : ∃ cfg', (c₀ [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_system_closed
    (s : SegState) (_ : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 4940](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L4940): proved to halt together with `1LB0LA_0RC0LC_1LE1RD_1RC1RF_---1LF_1LA0RD`

## Wiki and community tracker

- Tracker class: Shift-overflow bouncer counter.
- Tracker note: Possibly tetrational machine
- Newer tracker: A wide shift-overflow bouncer counter.
- Tracker: simulated to: 1.0e17 steps

## Used here

- DeepMind's map ran here for 32,505,855 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^12.3 steps (trusted).
