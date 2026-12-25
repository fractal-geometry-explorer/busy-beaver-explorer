# What others know about 1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_HHH0RE.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_HHH0RE.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart1.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_HHH0RE/SolutionPart1.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart0.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_HHH0RE/SolutionPart0.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart2.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_HHH0RE/SolutionPart2.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart3.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_HHH0RE/SolutionPart3.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^359.0 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 1 longer or further statements are only in the file.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
c_on_1101
    (u : List (Fin 2)) (ts : List RTok) : (((1 :: 1 :: 0 :: 1 :: u) +> default) <{{sC}} encToks ts) [target_tm]⊢* (((1 :: 1 :: 1 :: 1 :: u) +> default) {{sA}}> encToks ts)
f_box_step
    (l : List (Fin 2)) (ts : List RTok) : GoodStar ((l +> default) <{{sF}} encToks ts) ∨ ∃ l', l'.length = l.length ∧ (∃ u, l' = 0 :: u) ∧ (((l +> default) <{{sF}} encToks ts) [target_tm]⊢* ((l' +> default) {{sE}}> encToks ts))
sweep_right_stack_exits
    (ts : List RTok) : ∀ (l : List (Fin 2)) (q : Fin 6), (q = sA ∨ q = sB) → ∃ c', (((l +> default) {{q}}> encToks ts) [target_tm]⊢* c') ∧ ((∃ s', ValidSeg s' ∧ c' = evalCfg s') ∨ (step target_tm c').isNone)
segmented_step_sound
    (s : SegState) (_ : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_system_closed
    ∀ s, ValidSeg s → ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 10740](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L10740): proved to halt together with `1LB1LE_1RC0LD_1RD1RB_0LE0LF_0LC0LA_---0RB`

## Wiki and community tracker

- Tracker class: Quadratic Mess.
- Newer tracker: One table, two starts: exact gap-token laws plus a cascade. Halting tapes need a specific residue. A candidate invariant holds on real runs but does not close.
- Tracker: simulated to: 6.9e78 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^281.3 steps (trusted).
- DeepMind states a deeper reach (10^359.0).
