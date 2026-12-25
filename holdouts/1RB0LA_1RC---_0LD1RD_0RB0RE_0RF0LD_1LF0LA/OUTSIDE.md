# What others know about 1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LA_1RCHHH_0LD1RD_0RB0RE_0RF0LD_1LF0LA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LA_1RCHHH_0LD1RD_0RB0RE_0RF0LD_1LF0LA.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^19.6 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
step_mBR_nil
    (W : List (ℕ × Bool)) : (evalSegCfg .mBR W []) [target_tm]⊢⁺ evalSegCfg .mFL W [000]
step_A_base
    (b : Bool) (Wt : List (ℕ × Bool)) (Z : List ℕ) : ((wWord 0 b +> encLeft Wt) <{{0}} encRight Z) [target_tm]⊢⁺ evalSegCfg .mBR (finishW b Wt) (push0R Z)
step_A_step
    (d : ℕ) (b : Bool) (Wt : List (ℕ × Bool)) (Z : List ℕ) : ((wWord (d + 1) b +> encLeft Wt) <{{0}} encRight Z) [target_tm]⊢⁺ ((wWord d b +> encLeft Wt) <{{0}} encRight (push0R Z))
step_A_sweep
    (d : ℕ) (b : Bool) (Wt : List (ℕ × Bool)) (Z : List ℕ) : ((wWord d b +> encLeft Wt) <{{0}} encRight Z) [target_tm]⊢⁺ evalSegCfg .mBR (finishW b Wt) (push0Iter d (push0R Z))
step_mBR_1
    (W : List (ℕ × Bool)) (Zt : List ℕ) : (evalSegCfg .mBR W (1 :: Zt)) [target_tm]⊢⁺ evalSegCfg .mDR (incW (incW W)) Zt
step_mBR_2
    (W : List (ℕ × Bool)) (Zt : List ℕ) : (evalSegCfg .mBR W (2 :: Zt)) [target_tm]⊢⁺ evalSegCfg .mBR ((0, false) :: W) (push0R Zt)
step_mBR_succ3
    (z : ℕ) (W : List (ℕ × Bool)) (Zt : List ℕ) : (evalSegCfg .mBR W ((z + 3) :: Zt)) [target_tm]⊢⁺ evalSegCfg .mFL W (0 :: 0 :: 0 :: z :: Zt)
step_mDR_nil
    (c : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) : (evalSegCfg .mDR ((c + 1, b) :: Ws) []) [target_tm]⊢⁺ evalSegCfg .mFL ((c + 1, b) :: Ws) [0000]
step_mDR_0_nil
    (c : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) : (evalSegCfg .mDR ((c + 1, b) :: Ws) [0]) [target_tm]⊢⁺ evalSegCfg .mFL ((c + 1, b) :: Ws) [000]
step_mDR_0_0_nil
    (c : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) : (evalSegCfg .mDR ((c + 1, b) :: Ws) [00]) [target_tm]⊢⁺ evalSegCfg .mFL ((c + 1, b) :: Ws) [0000]
step_mDR_0_0_0
    (c : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) (Zt : List ℕ) : (evalSegCfg .mDR ((c + 1, b) :: Ws) (0 :: 0 :: 0 :: Zt)) [target_tm]⊢⁺ evalSegCfg .mDR ((1, false) :: (c + 1, b) :: Ws) Zt
step_mDR_0_0_0_fullW
    (Ws : List (ℕ × Bool)) (d_bot : ℕ) (Zt : List ℕ) (hpos : headPos (fullW Ws d_bot)) : (evalSegCfg .mDR (fullW Ws d_bot) (0 :: 0 :: 0 :: Zt)) [target_tm]⊢⁺ evalSegCfg .mDR (fullW ((1, false) :: Ws) d_bot) Zt
sweep_mDR_triples
    ∀ (Z : List ℕ) (Ws : List (ℕ × Bool)) (d_bot : ℕ), headPos (fullW Ws d_bot) → (evalSegCfg .mDR (fullW Ws d_bot) (0 :: 0 :: 0 :: Z)) [target_tm]⊢⁺ evalSegCfg .mDR (fullW (peelZeroTriples Z ((1, false) :: Ws)).1 d_bot) (peelZeroTriples Z ((1, false) :: Ws)).2 | 0 :: 0 :: 0 :: Zt, Ws, d_bot, hpos => by have h1
step_mDR_0_0_1
    (c : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) (Zt : List ℕ) : (evalSegCfg .mDR ((c + 1, b) :: Ws) (0 :: 0 :: 1 :: Zt)) [target_tm]⊢⁺ evalSegCfg .mBR ((0, true) :: (c + 1, b) :: Ws) (push0R Zt)
step_mDR_0_0_succ2
    (c z : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) (Zt : List ℕ) : (evalSegCfg .mDR ((c + 1, b) :: Ws) (0 :: 0 :: (z + 2) :: Zt)) [target_tm]⊢⁺ evalSegCfg .mFL ((c + 1, b) :: Ws) (0 :: 0 :: 0 :: 0 :: z :: Zt)
step_mDR_0_1
    (c : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) (Zt : List ℕ) : (evalSegCfg .mDR ((c + 1, b) :: Ws) (0 :: 1 :: Zt)) [target_tm]⊢⁺ evalSegCfg .mBR ((0, false) :: (c + 1, b) :: Ws) (push0R Zt)
step_mDR_0_succ2
    (c z : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) (Zt : List ℕ) : (evalSegCfg .mDR ((c + 1, b) :: Ws) (0 :: (z + 2) :: Zt)) [target_tm]⊢⁺ evalSegCfg .mFL ((c + 1, b) :: Ws) (0 :: 0 :: 0 :: z :: Zt)
step_mDR_1_halt
    (c : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) (Zt : List ℕ) : (evalSegCfg .mDR ((c + 1, b) :: Ws) (1 :: Zt)) [target_tm]⊢⁺ cfgHalt ((c + 1, b) :: Ws) Zt
step_mDR_2
    (c : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) (Zt : List ℕ) : (evalSegCfg .mDR ((c + 1, b) :: Ws) (2 :: Zt)) [target_tm]⊢⁺ evalSegCfg .mDR ((1, false) :: (c + 1, b) :: Ws) Zt
step_mDR_3
    (c : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) (Zt : List ℕ) : (evalSegCfg .mDR ((c + 1, b) :: Ws) (3 :: Zt)) [target_tm]⊢⁺ evalSegCfg .mBR ((0, true) :: (c + 1, b) :: Ws) (push0R Zt)
step_mDR_succ4
    (c z : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) (Zt : List ℕ) : (evalSegCfg .mDR ((c + 1, b) :: Ws) ((z + 4) :: Zt)) [target_tm]⊢⁺ evalSegCfg .mFL ((c + 1, b) :: Ws) (0 :: 0 :: 0 :: 0 :: z :: Zt)
step_mFL_zero
    (b : Bool) (Wt : List (ℕ × Bool)) (Z : List ℕ) : (evalSegCfg .mFL ((0, b) :: Wt) Z) [target_tm]⊢⁺ evalSegCfg .mBR (finishW b Wt) (push0R Z)
step_mFL_succ
    (d : ℕ) (b : Bool) (Wt : List (ℕ × Bool)) (Z : List ℕ) : (evalSegCfg .mFL ((d + 1, b) :: Wt) Z) [target_tm]⊢⁺ evalSegCfg .mBR (finishW b Wt) (push0Iter d (push0R (push0R Z)))
segmented_step_sound
    (m : SegMode) (Ws : List (ℕ × Bool)) (d_bot : ℕ) (Z : List ℕ) (hv : ValidSeg (m, Ws, d_bot, Z)) : ∃ cfg', ((evalCfg (m, Ws, d_bot, Z)) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_system_closed
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v3.v, line 8577](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L8577): proved to halt together with `1RB0LA_1RC---_0LD1RD_0RB0RE_0RF1RC_1LF0LA`

## Wiki and community tracker

- Tracker class: Translated Counter.
- Newer tracker: A translated counter in base 4, with lazy carries.
- Tracker: simulated to: 2.9e12 steps

## Used here

- DeepMind's map ran here for 285,212,671 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^10.0 steps (trusted).
- DeepMind states a deeper reach (10^19.6).
