# What others know about 1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Outside proof or run:** nonhalting, by Eric Marion (github.com/emmarion; proof written by AI agents, Claude and Astra): https://github.com/emmarion/bb6-175438. Rebuilt here on 26 December 2026; see `README.md`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^15.9 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
step_mCL_base
    (b : Bool) (Wt : List (ℕ × Bool)) (Z : List ℕ) : (evalSegCfg .mCL ((0, b) :: Wt) Z) [target_tm]⊢⁺ evalSegCfg .mBR (finishW b Wt) (0 :: Z)
step_mCL_step
    (d : ℕ) (b : Bool) (Wt : List (ℕ × Bool)) (Z : List ℕ) : (evalSegCfg .mCL ((d + 1, b) :: Wt) Z) [target_tm]⊢⁺ evalSegCfg .mCL ((d, b) :: Wt) (push0R Z)
step_mCL_drain
    (d : ℕ) (b : Bool) (Wt : List (ℕ × Bool)) (Z : List ℕ) : (evalSegCfg .mCL ((d, b) :: Wt) Z) [target_tm]⊢⁺ evalSegCfg .mBR (finishW b Wt) (0 :: push0Iter d Z)
step_mBR_nil
    (W : List (ℕ × Bool)) : (evalSegCfg .mBR W []) [target_tm]⊢⁺ evalSegCfg .mCL W [00]
step_mBR_0_nil
    (W : List (ℕ × Bool)) : (evalSegCfg .mBR W [0]) [target_tm]⊢⁺ evalSegCfg .mCL W [000]
step_mBR_0_0_nil
    (W : List (ℕ × Bool)) : (evalSegCfg .mBR W [00]) [target_tm]⊢⁺ evalSegCfg .mBR (incW (incW (incW (incW W)))) []
step_mBR_0_0_0
    (W : List (ℕ × Bool)) (Zt : List ℕ) : (evalSegCfg .mBR W (0 :: 0 :: 0 :: Zt)) [target_tm]⊢⁺ evalSegCfg .mBR0 (incW (incW W)) Zt
step_mBR_0_0_1_nil_halt
    (W : List (ℕ × Bool)) : (evalSegCfg .mBR W [001]) [target_tm]⊢⁺ cfgHalt (incW (incW (incW (incW W)))) []
step_mBR_0_0_1_0
    (W : List (ℕ × Bool)) (Zt : List ℕ) : (evalSegCfg .mBR W (0 :: 0 :: 1 :: 0 :: Zt)) [target_tm]⊢⁺ evalSegCfg .mCL (incW (incW (incW (incW W)))) (push0R Zt)
step_mBR_0_0_1_succ_halt
    (z : ℕ) (W : List (ℕ × Bool)) (Zt : List ℕ) : (evalSegCfg .mBR W (0 :: 0 :: 1 :: (z + 1) :: Zt)) [target_tm]⊢⁺ cfgHalt (incW (incW (incW (incW W)))) (z :: Zt)
step_mBR_0_0_succ2
    (z : ℕ) (W : List (ℕ × Bool)) (Zt : List ℕ) : (evalSegCfg .mBR W (0 :: 0 :: (z + 2) :: Zt)) [target_tm]⊢⁺ evalSegCfg .mBR (incW (incW (incW (incW W)))) (z :: Zt)
step_mBR_0_1
    (W : List (ℕ × Bool)) (Zt : List ℕ) : (evalSegCfg .mBR W (0 :: 1 :: Zt)) [target_tm]⊢⁺ evalSegCfg .mBR ((0, false) :: W) (0 :: Zt)
step_mBR_0_succ2
    (z : ℕ) (W : List (ℕ × Bool)) (Zt : List ℕ) : (evalSegCfg .mBR W (0 :: (z + 2) :: Zt)) [target_tm]⊢⁺ evalSegCfg .mCL W (0 :: 0 :: 0 :: z :: Zt)
step_mBR_1
    (W : List (ℕ × Bool)) (Zt : List ℕ) : (evalSegCfg .mBR W (1 :: Zt)) [target_tm]⊢⁺ evalSegCfg .mBR (incW W) (0 :: Zt)
step_mBR_succ2
    (z : ℕ) (W : List (ℕ × Bool)) (Zt : List ℕ) : (evalSegCfg .mBR W ((z + 2) :: Zt)) [target_tm]⊢⁺ evalSegCfg .mCL W (0 :: 0 :: z :: Zt)
step_mBR0_nil
    (c : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) : (evalSegCfg .mBR0 ((c + 1, b) :: Ws) []) [target_tm]⊢⁺ evalSegCfg .mCL ((c + 1, b) :: Ws) [000]
step_mBR0_0_nil
    (c : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) : (evalSegCfg .mBR0 ((c + 1, b) :: Ws) [0]) [target_tm]⊢⁺ evalSegCfg .mCL ((c + 1, b) :: Ws) [0000]
step_mBR0_0_0_nil
    (c : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) : (evalSegCfg .mBR0 ((c + 1, b) :: Ws) [00]) [target_tm]⊢⁺ evalSegCfg .mBR ((3, false) :: (c + 1, b) :: Ws) []
step_mBR0_0_0_0
    (c : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) (Zt : List ℕ) : (evalSegCfg .mBR0 ((c + 1, b) :: Ws) (0 :: 0 :: 0 :: Zt)) [target_tm]⊢⁺ evalSegCfg .mBR0 ((1, false) :: (c + 1, b) :: Ws) Zt
step_mBR0_0_0_0_fullW
    (Ws : List (ℕ × Bool)) (d_bot : ℕ) (Zt : List ℕ) (hpos : headPos (fullW Ws d_bot)) : (evalSegCfg .mBR0 (fullW Ws d_bot) (0 :: 0 :: 0 :: Zt)) [target_tm]⊢⁺ evalSegCfg .mBR0 (fullW ((1, false) :: Ws) d_bot) Zt
sweep_mBR0_triples
    ∀ (Z : List ℕ) (Ws : List (ℕ × Bool)) (d_bot : ℕ), headPos (fullW Ws d_bot) → (evalSegCfg .mBR0 (fullW Ws d_bot) (0 :: 0 :: 0 :: Z)) [target_tm]⊢⁺ evalSegCfg .mBR0 (fullW (peelZeroTriples Z ((1, false) :: Ws)).1 d_bot) (peelZeroTriples Z ((1, false) :: Ws)).2 | 0 :: 0 :: 0 :: Zt, Ws, d_bot, hpos => by have h1
step_mBR0_0_0_1_nil_halt
    (c : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) : (evalSegCfg .mBR0 ((c + 1, b) :: Ws) [001]) [target_tm]⊢⁺ cfgHalt ((3, false) :: (c + 1, b) :: Ws) []
step_mBR0_0_0_1_0
    (c : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) (Zt : List ℕ) : (evalSegCfg .mBR0 ((c + 1, b) :: Ws) (0 :: 0 :: 1 :: 0 :: Zt)) [target_tm]⊢⁺ evalSegCfg .mCL ((3, false) :: (c + 1, b) :: Ws) (push0R Zt)
step_mBR0_0_0_1_succ_halt
    (c z : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) (Zt : List ℕ) : (evalSegCfg .mBR0 ((c + 1, b) :: Ws) (0 :: 0 :: 1 :: (z + 1) :: Zt)) [target_tm]⊢⁺ cfgHalt ((3, false) :: (c + 1, b) :: Ws) (z :: Zt)
step_mBR0_0_0_succ2
    (c z : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) (Zt : List ℕ) : (evalSegCfg .mBR0 ((c + 1, b) :: Ws) (0 :: 0 :: (z + 2) :: Zt)) [target_tm]⊢⁺ evalSegCfg .mBR ((3, false) :: (c + 1, b) :: Ws) (z :: Zt)
step_mBR0_0_1
    (c : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) (Zt : List ℕ) : (evalSegCfg .mBR0 ((c + 1, b) :: Ws) (0 :: 1 :: Zt)) [target_tm]⊢⁺ evalSegCfg .mBR ((0, true) :: (c + 1, b) :: Ws) (0 :: Zt)
step_mBR0_0_succ2
    (c z : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) (Zt : List ℕ) : (evalSegCfg .mBR0 ((c + 1, b) :: Ws) (0 :: (z + 2) :: Zt)) [target_tm]⊢⁺ evalSegCfg .mCL ((c + 1, b) :: Ws) (0 :: 0 :: 0 :: 0 :: z :: Zt)
step_mBR0_1
    (c : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) (Zt : List ℕ) : (evalSegCfg .mBR0 ((c + 1, b) :: Ws) (1 :: Zt)) [target_tm]⊢⁺ evalSegCfg .mBR ((0, false) :: (c + 1, b) :: Ws) (0 :: Zt)
step_mBR0_succ2
    (c z : ℕ) (b : Bool) (Ws : List (ℕ × Bool)) (Zt : List ℕ) : (evalSegCfg .mBR0 ((c + 1, b) :: Ws) ((z + 2) :: Zt)) [target_tm]⊢⁺ evalSegCfg .mCL ((c + 1, b) :: Ws) (0 :: 0 :: 0 :: z :: Zt)
segmented_step_sound
    (m : SegMode) (Ws : List (ℕ × Bool)) (d_bot : ℕ) (Z : List ℕ) (hv : ValidSeg (m, Ws, d_bot, Z)) : ∃ cfg', ((evalCfg (m, Ws, d_bot, Z)) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_system_closed
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/CPS_LRU_v3.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/CPS_LRU_v3.v): the same table started in another state.

## Wiki and community tracker

- Tracker class: Translated Counter.
- Newer tracker: A translated counter in base 4, with lazy carries.
- Tracker: simulated to: 4.6e12 steps

## Used here

- DeepMind's map ran here for 218,103,807 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^10.2 steps (trusted).
- DeepMind states a deeper reach (10^15.9).
