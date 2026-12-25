# What others know about 1RB0LE_1RC---_0RD0RE_1LE0RB_0LA0LF_0RC0LD

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LE_1RCHHH_0RD0RE_1LE0RB_0LA0LF_0RC0LD.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LE_1RCHHH_0RD0RE_1LE0RB_0LA0LF_0RC0LD.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart9.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LE_1RCHHH_0RD0RE_1LE0RB_0LA0LF_0RC0LD/SolutionPart9.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart1.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LE_1RCHHH_0RD0RE_1LE0RB_0LA0LF_0RC0LD/SolutionPart1.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart6.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LE_1RCHHH_0RD0RE_1LE0RB_0LA0LF_0RC0LD/SolutionPart6.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart10.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LE_1RCHHH_0RD0RE_1LE0RB_0LA0LF_0RC0LD/SolutionPart10.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart0.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LE_1RCHHH_0RD0RE_1LE0RB_0LA0LF_0RC0LD/SolutionPart0.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart2.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LE_1RCHHH_0RD0RE_1LE0RB_0LA0LF_0RC0LD/SolutionPart2.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart8.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LE_1RCHHH_0RD0RE_1LE0RB_0LA0LF_0RC0LD/SolutionPart8.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart7.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LE_1RCHHH_0RD0RE_1LE0RB_0LA0LF_0RC0LD/SolutionPart7.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart5.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LE_1RCHHH_0RD0RE_1LE0RB_0LA0LF_0RC0LD/SolutionPart5.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart4.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LE_1RCHHH_0RD0RE_1LE0RB_0LA0LF_0RC0LD/SolutionPart4.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart3.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LE_1RCHHH_0RD0RE_1LE0RB_0LA0LF_0RC0LD/SolutionPart3.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^14,556 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
reachPlus_trans
    {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} (h₁ : c₁ [target_tm]⊢⁺ c₂) (h₂ : c₂ [target_tm]⊢⁺ c₃) : c₁ [target_tm]⊢⁺ c₃
step_mBR_r10
    (L : List LRec) (Rt : List RTok) : (evalCfg (.mBR, L, .r10 :: Rt)) [target_tm]⊢⁺ (evalCfg (.mBR, pushL_r10 L, Rt))
drain_mBR_r10
    (L : List LRec) (Rt : List RTok) (hV : ValidSeg (.mBR, L, .r10 :: Rt)) : ∃ cfg', ((evalCfg (.mBR, L, .r10 :: Rt)) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_step_sound
    (m : SegMode) (L : List LRec) (R : List RTok) (hV : ValidSeg (m, L, R)) : ∃ cfg', ((evalCfg (m, L, R)) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_system_closed
    (s : SegState) (hV : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

## Wiki and community tracker

- Tracker class: Quadratic Mess.
- Newer tracker: Short lists of counters, with the main rules known. Slightly changed tapes do halt, so a proof has to use what the real run keeps.
- Tracker: simulated to: 1.1e80 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^382.0 steps (trusted).
- DeepMind states a deeper reach (10^14,556).
