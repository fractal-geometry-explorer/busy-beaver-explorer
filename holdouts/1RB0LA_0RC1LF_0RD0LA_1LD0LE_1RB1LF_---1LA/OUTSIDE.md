# What others know about 1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_HHH1LA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_HHH1LA.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape.
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
step_mF_zero
    (L : List ℕ) (b : ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mF 0 L b R) [target_tm]⊢⁺ evalSegCfg .mF (popL L).1 (popL L).2 (b + 1) R
step_mF_one
    (L : List ℕ) (b : ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mF 1 L b R) [target_tm]⊢⁺ evalSegCfg .mA (popL L).1 (popL L).2 0 ((0, b) :: R)
step_walkA_zero
    (L : List ℕ) (z b : ℕ) (R : List (ℕ × ℕ)) : (cfgWalkA 0 L z b R) [target_tm]⊢⁺ evalSegCfg .mA (popL L).1 (popL L).2 0 ((z + 1, b) :: R)
step_walkA_succ
    (a : ℕ) (L : List ℕ) (z b : ℕ) (R : List (ℕ × ℕ)) : (cfgWalkA (a + 1) L z b R) [target_tm]⊢⁺ cfgWalkA a L (z + 1) b R
walkA_drain
    (a : ℕ) (L : List ℕ) (z b : ℕ) (R : List (ℕ × ℕ)) : (cfgWalkA a L z b R) [target_tm]⊢⁺ evalSegCfg .mA (popL L).1 (popL L).2 0 ((z + 1 + a, b) :: R)
step_mF_succ2_enter
    (a : ℕ) (L : List ℕ) (b : ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mF (a + 2) L b R) [target_tm]⊢⁺ cfgWalkA a L 0 b R
step_mF_succ2
    (a : ℕ) (L : List ℕ) (b : ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mF (a + 2) L b R) [target_tm]⊢⁺ evalSegCfg .mA (popL L).1 (popL L).2 0 ((0 + 1 + a, b) :: R)
step_mA_b_succ
    (a : ℕ) (L : List ℕ) (b : ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mA a L (b + 1) R) [target_tm]⊢⁺ evalSegCfg .mF a L b R
step_mA_0_0_nil
    (L : List ℕ) : (evalSegCfg .mA 0 L 0 []) [target_tm]⊢⁺ evalSegCfg .mA ((popL L).1 + 1) (popL L).2 0 [(0, 0)]
step_mA_1_0_nil
    (L : List ℕ) : (evalSegCfg .mA 1 L 0 []) [target_tm]⊢⁺ cfgHalt (encLeft (popL L).1 (popL L).2) (1 >> 0 >> 1 >> 1 >> 1 >> default)
step_mA_succ2_0_nil
    (k : ℕ) (L : List ℕ) : (evalSegCfg .mA (k + 2) L 0 []) [target_tm]⊢⁺ evalSegCfg .mF k L 0 [(0, 1)]
step_mA_z0_osucc
    (a : ℕ) (L : List ℕ) (o : ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mA a L 0 ((0, o + 1) :: R)) [target_tm]⊢⁺ evalSegCfg .mA (a + 1) L 0 ((0, o) :: R)
step_mA_z0_o0
    (a : ℕ) (L : List ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mA a L 0 ((0, 0) :: R)) [target_tm]⊢⁺ evalSegCfg .mA (a + 2) L 0 (push0R R)
step_mA_z1_o0
    (a : ℕ) (L : List ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mA a L 0 ((1, 0) :: R)) [target_tm]⊢⁺ evalSegCfg .mA 1 (a :: L) 0 (push0R R)
step_mA_z1_o1
    (a : ℕ) (L : List ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mA a L 0 ((1, 1) :: R)) [target_tm]⊢⁺ evalSegCfg .mA 2 (a :: L) 0 (push0R R)
step_mA_z1_osucc2
    (a : ℕ) (L : List ℕ) (o : ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mA a L 0 ((1, o + 2) :: R)) [target_tm]⊢⁺ evalSegCfg .mA 1 (a :: L) 0 ((0, o) :: R)
step_mA_z2_a0
    (L : List ℕ) (o : ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mA 0 L 0 ((2, o) :: R)) [target_tm]⊢⁺ evalSegCfg .mA ((popL L).1 + 1) (popL L).2 0 ((0, o + 2) :: R)
step_mA_zsucc3_a0
    (L : List ℕ) (z o : ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mA 0 L 0 ((z + 3, o) :: R)) [target_tm]⊢⁺ evalSegCfg .mA ((popL L).1 + 1) (popL L).2 0 ((0, 0) :: (z, o) :: R)
step_mA_z2_a1
    (L : List ℕ) (o : ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mA 1 L 0 ((2, o) :: R)) [target_tm]⊢⁺ cfgHalt (encLeft (popL L).1 (popL L).2) (1 >> 0 >> 1 >> 1 >> 1 >> (rOnes o +> encRBase R))
step_mA_zsucc3_a1
    (L : List ℕ) (z o : ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mA 1 L 0 ((z + 3, o) :: R)) [target_tm]⊢⁺ cfgHalt (encLeft (popL L).1 (popL L).2) (1 >> 0 >> 1 >> 1 >> 1 >> (rZeros z o +> encRBase R))
step_mA_z2_asucc2
    (k : ℕ) (L : List ℕ) (o : ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mA (k + 2) L 0 ((2, o) :: R)) [target_tm]⊢⁺ evalSegCfg .mF k L 0 ((0, o + 3) :: R)
step_mA_zsucc3_asucc2
    (k : ℕ) (L : List ℕ) (z o : ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mA (k + 2) L 0 ((z + 3, o) :: R)) [target_tm]⊢⁺ evalSegCfg .mF k L 0 ((0, 1) :: (z, o) :: R)
sweep_mA_z1_o0
    (Rp : List (ℕ × ℕ)) (a : ℕ) (L : List ℕ) : (evalSegCfg .mA a L 0 ((1, 0) :: Rp)) [target_tm]⊢⁺ evalCfg (nextSweepR Rp a L)
segmented_step_sound
    (m : SegMode) (a : ℕ) (L : List ℕ) (b : ℕ) (R : List (ℕ × ℕ)) (_ : ValidSeg (m, a, L, b, R)) : ∃ cfg', ((evalSegCfg m a L b R) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_system_closed
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 4160](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L4160): proved to halt together with `1RB1LF_0RC1LF_0RD0LE_1LD0LA_1RB0LE_---1LE`
- [verify/Eqv_v3.v, line 6345](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L6345): proved to halt together with `1RB1LE_0RC1LE_0RD0LA_1LD0LA_---1LF_1RB0LF`

## Wiki and community tracker

- Tracker class: Spaghetti.
- Newer tracker: Tangled, chaotic tape. No structure that helps a proof yet.
- Tracker: simulated to: 9.9e12 steps

## Used here

- DeepMind's map ran here for 301,989,887 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^14.2 steps (trusted).
