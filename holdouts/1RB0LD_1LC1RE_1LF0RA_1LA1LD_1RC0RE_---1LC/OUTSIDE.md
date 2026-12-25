# What others know about 1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_HHH1LC.lean](https://github.com/google-deepmind/cryptids/blob/3392f63/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_HHH1LC.lean) (pull request 109, open at `3392f63`): reduction to two stacks of (word, repeat count) pairs.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer. Their stated simulation reach: 10^1,582 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepStack`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> #### Frame Hygiene (`GuardedMergedFrames`, `NoAdjStride0`, `NoTripleCommute`, `NoAdjNonPrimRawNonComm`, `No3DistinctNonPrimGe2`, `GuardedAnchoredFrames`)

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 5 longer or further statements are only in the file.

```text
init_reaches_one_sided_word_stack_system
    (init []) [target_tm]⊢⁺ evalStackCfg s₀
reach_AR_RW_one
    (L R : tape) : ((L {{0}}> ([0101] +> R)) [target_tm]⊢^{4} (([0111] +> L) {{0}}> R))
reach_AR_RW_pairs
    ∀ (k : ℕ) (L R : tape), (L {{0}}> (([01] ^ (2 * k)) +> R)) [target_tm]⊢^{4 * k} (((([0111] ^ k) +> L)) {{0}}> R)
reach_AR_0
    (L R : tape) : (L {{0}}> (0 >> R)) [target_tm]⊢^{1} ((1 >> L) {{1}}> R)
reach_AR_1
    (L R : tape) : ((L {{0}}> (1 >> R)) [target_tm]⊢^{1} (L <{{3}} (0 >> R)))
reach_AR_00
    (L R : tape) : ((L {{0}}> ([00] +> R)) [target_tm]⊢^{4} ((0 >> L) <{{3}} (0 >> R)))
reach_BR_0
    (L R : tape) : (((1 >> L) {{1}}> (0 >> R)) [target_tm]⊢^{3} ((0 >> L) <{{3}} (0 >> R)))
reach_E_ones
    ∀ (d : ℕ) (L R : tape), (L {{4}}> (([1] ^ d) +> R)) [target_tm]⊢^{d} (((([0] ^ d) +> L)) {{4}}> R)
reach_BR_R1_to_CR
    (d : ℕ) (L R : tape) : (L {{1}}> (([1] ^ (d + 1)) +> (0 >> R))) [target_tm]⊢^{d + 2} ((1 >> (([0] ^ d) +> (1 >> L))) {{2}}> R)
reach_CR_0
    (L R : tape) : ((L {{2}}> (0 >> R)) [target_tm]⊢^{1} (L <{{5}} (1 >> R)))
reach_CR_1
    (L R : tape) : (L {{2}}> (1 >> R)) [target_tm]⊢^{1} ((0 >> L) {{0}}> R)
reach_CR_11
    (L R : tape) : ((L {{2}}> ([11] +> R)) [target_tm]⊢^{2} ((0 >> L) <{{3}} (0 >> R)))
reach_DL_00_to_AR
    (L R : tape) : (([00] +> L) <{{3}} R) [target_tm]⊢^{1} (L {{0}}> ([01] +> R))
reach_DL_00
    (L R : tape) : (((([00] +> L)) <{{3}} R) [target_tm]⊢^{2} ((1 >> L) {{1}}> (1 >> R)))
reach_DL_L1
    ∀ (d : ℕ) (L R : tape), (((([1] ^ (d + 1)) +> L)) <{{3}} R) [target_tm]⊢^{d + 1} (L <{{3}} (([1] ^ (d + 1)) +> R))
reach_DL_LW_one
    (L R : tape) : (([0111] +> L) <{{3}} R) [target_tm]⊢^{4} (L <{{3}} ([1101] +> R))
reach_DL_LW
    ∀ (d : ℕ) (L R : tape), (((([0111] ^ (d + 1)) +> L)) <{{3}} R) [target_tm]⊢^{4 * (d + 1)} (L <{{3}} (([1101] ^ (d + 1)) +> R))
reach_DL_01
    (L R : tape) : (([01] +> L) <{{3}} R) [target_tm]⊢^{2} (L <{{3}} ([01] +> R))
reach_DL_011
    (L R : tape) : (([011] +> L) <{{3}} R) [target_tm]⊢^{3} (L <{{3}} ([101] +> R))
reach_FL_11
    (L R : tape) : (((([11] +> L)) <{{5}} R) [target_tm]⊢^{2} ((0 >> L) {{0}}> (1 >> R)))
reach_FL_101
    (L R : tape) : (([101] +> L) <{{5}} R) [target_tm]⊢^{2} ((1 >> L) <{{5}} ([11] +> R))
reach_FL_1011
    (L R : tape) : (((([1011] +> L)) <{{5}} R) [target_tm]⊢^{4} ((0 >> L) {{0}}> ([111] +> R)))
reach_FL_halt
    (L R : tape) : (([100] +> L) <{{5}} R) [target_tm]⊢^{2} mkCfgLB 5 0 L ([11] +> R)
step_none_halts_aux
    (s : GuardedStackState StackMode TokL TokR) (hv : evalOneSidedValid guardSpec s = true) (hnone : stepStack s = none) : ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `F> 0` | 0 | never in this state on this cell | `step_none_halts_aux` |
| `0 0 B> 0` | 2 | 1 of 2 cells wrong, 76 times; always the cell 1 to the left | `step_none_halts_aux` |
| `0 0 F> 1` | 2 | 2 of 2 cells wrong, 23 times | `step_none_halts_aux` |
| `0 0 1 1 1 0 B> 0 1 1 1 1 1 1 1 1 0 0` | 27 | 5 of 16 cells wrong, once | `step_none_halts_aux` |
| `00000011101110 B> 00000001111100` | 256 | 11 of 27 cells wrong, once | `step_none_halts_aux` |
| `000011101110 B> 000111111111111100` | 114 | 11 of 29 cells wrong, once | `step_none_halts_aux` |
| `000000111011101110 B> 00110101010111100` | 215 | 12 of 34 cells wrong, 3 times | `step_none_halts_aux` |
| `000000001110111011101110 B> 000111111100` | 404 | 15 of 35 cells wrong, 3 times | `step_none_halts_aux` |

1 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 21850](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L21850): proved to halt together with `1LB1LA_1RC0LA_1LE1RD_1RE0RD_1LF0RB_---1LE`

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: Looks like a binary shift-overflow counter. No exact rule found by 3e8 steps.
- Tracker: simulated to: 1.0e68 steps

## Used here

- DeepMind's map ran here for 39,845,887 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^188.2 steps (trusted).
- DeepMind states a deeper reach (10^1,582).
