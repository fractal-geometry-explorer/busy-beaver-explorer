# What others know about 1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_HHH0RE.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_HHH0RE.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^980.4 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
reach_D1_step
    (l r : List (Fin 2)) : ReachesIn target_tm 1 (mkCfg stD 1 l r) (mkCfg stD (pop l).1 (pop l).2 (0 :: r))
reach_D0_0
    (l r : List (Fin 2)) (hl1 : (pop l).1 = 0) : ReachesIn target_tm 3 (mkCfg stD 0 l r) (mkCfg stB (pop r).1 (0 :: 1 :: (pop l).2) (pop r).2)
reach_D0_10
    (l r : List (Fin 2)) (hl1 : (pop l).1 = 1) (hl2 : (pop (pop l).2).1 = 0) : ReachesIn target_tm 5 (mkCfg stD 0 l r) (mkCfg stB (pop r).1 (0 :: 0 :: 1 :: (pop (pop l).2).2) (pop r).2)
reach_D0_110_one
    (l r : List (Fin 2)) : ReachesIn target_tm 3 (mkCfg stD 0 (1 :: 1 :: 0 :: l) r) (mkCfg stD 0 l (0 :: 1 :: 1 :: r))
reach_D0_110_rep
    ∀ (n : ℕ) (l r : List (Fin 2)), ReachesIn target_tm (3 * n) (mkCfg stD 0 (repWord [110] n l) r) (mkCfg stD 0 l (repWord [011] n r))
reach_B1_step
    (l r : List (Fin 2)) : ReachesIn target_tm 1 (mkCfg stB 1 l r) (mkCfg stB (pop r).1 (0 :: l) (pop r).2)
halt_B0_10
    (l r : List (Fin 2)) (hr1 : (pop r).1 = 1) (hr2 : (pop (pop r).2).1 = 0) : ∃ cfg', ((mkCfg stB 0 l r) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
reach_sweepD0Go
    (L : List Tok) : ∀ (acc : ℕ) (R : List Tok) (c0 : Cfg (Fin 2) (Fin 6)), ReachesIn target_tm acc c0 (mkCfg stD 0 (expand L) (expand R)) → acc ≤ (sweepD0Go L acc R).1 ∧ ReachesIn target_tm (sweepD0Go L acc R).1 c0 (mkCfg stD 0 (expand (sweepD0Go L acc R).2.1) (expand (sweepD0Go L acc R).2.2))
stepHub_sound
    (m : HubMode) (l r : List (Fin 2)) (hL : InvL m (pop r).1 l) : match stepHub m l r with | .halt => ∃ cfg', ((evalHubCfg m l r) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone | .step m' l' r' => ((evalHubCfg m l r) [target_tm]⊢⁺ evalHubCfg m' l' r') ∧ InvL m' (pop r').1 l'
close_at_r_nil
    (m : HubMode) (l : List (Fin 2)) (hL : InvL m 0 l) (hneD1 : m ≠ .mD1) : ∃ cfg', ((evalHubCfg m l []) [target_tm]⊢* cfg') ∧ ∃ s', ValidSeg s' ∧ cfg' = evalCfg s'
segmented_system_closed
    (s : SegState) (hs : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `B> 0 1 0` | 2 | 1 of 2 cells wrong, 36,555,563 times | `halt_B0_10` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 990](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L990): proved to halt together with `1RB1LE_1RC0RB_1RD1RF_1LA0LD_1RB0LD_---0RA`
- [verify/FARv1.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/FARv1.v): the same table started in another state.

## Wiki and community tracker

- Tracker class: Unknown.
- Newer tracker: Others have worked on it or discussed it. One table with an escalating counter. The deep tape does matter, so a simple proof fails.
- Tracker: simulated to: 1.0e17 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^12.7 steps (trusted).
- DeepMind states a deeper reach (10^980.4).
