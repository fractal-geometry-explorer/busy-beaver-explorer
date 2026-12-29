# What others know about 1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_---0LE

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, by SerbianKnifeFight, pull request 168, merged into its BB6 branch): nonhalting. File: `verify/Bouncer64598.v`. Compiled here; see `README.md`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_HHH0LE.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_HHH0LE.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart1.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_HHH0LE/SolutionPart1.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart0.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_HHH0LE/SolutionPart0.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart2.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_HHH0LE/SolutionPart2.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart4.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_HHH0LE/SolutionPart4.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart3.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_HHH0LE/SolutionPart3.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^2.9 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
reachPlus_trans
    {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} (h₁ : c₁ [target_tm]⊢⁺ c₂) (h₂ : c₂ [target_tm]⊢⁺ c₃) : c₁ [target_tm]⊢⁺ c₃
drain_mFL_zeros
    (Lt : List ℕ) (R : List RTok) (hV : ValidSeg (.mFL, 0 :: Lt, R)) : ∃ cfg', ((evalCfg (.mFL, 0 :: Lt, R)) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_step_sound
    (m : SegMode) (L : List ℕ) (R : List RTok) (hV : ValidSeg (m, L, R)) : ∃ cfg', ((evalCfg (m, L, R)) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
step_mFL_zero_cons
    (Lsub : List ℕ) (R : List RTok) : (evalCfg (.mFL, 0 :: Lsub, R)) [target_tm]⊢⁺ (evalCfg (.mFL, Lsub, .r00 :: R))
segmented_system_closed
    (s : SegState) (hV : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

## Wiki and community tracker

- Tracker class: Bouncer + Chaotic Edge.
- Newer tracker: A bouncer with a chaotic edge.
- Tracker: simulated to: 8.9e12 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^15.0 steps (native).
