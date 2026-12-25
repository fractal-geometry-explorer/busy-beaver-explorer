# What others know about 1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RA---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RAHHH.lean](https://github.com/google-deepmind/cryptids/blob/3392f63/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RAHHH.lean) (pull request 109, open at `3392f63`): reduction to two stacks of (word, repeat count) pairs.
- [SolutionPart1.lean](https://github.com/google-deepmind/cryptids/blob/3392f63/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RAHHH/SolutionPart1.lean) (pull request 109, open at `3392f63`): reduction to two stacks of (word, repeat count) pairs.
- [SolutionPart6.lean](https://github.com/google-deepmind/cryptids/blob/3392f63/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RAHHH/SolutionPart6.lean) (pull request 109, open at `3392f63`): reduction to two stacks of (word, repeat count) pairs.
- [SolutionPart0.lean](https://github.com/google-deepmind/cryptids/blob/3392f63/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RAHHH/SolutionPart0.lean) (pull request 109, open at `3392f63`): reduction to two stacks of (word, repeat count) pairs.
- [SolutionPart2.lean](https://github.com/google-deepmind/cryptids/blob/3392f63/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RAHHH/SolutionPart2.lean) (pull request 109, open at `3392f63`): reduction to two stacks of (word, repeat count) pairs.
- [SolutionPart5.lean](https://github.com/google-deepmind/cryptids/blob/3392f63/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RAHHH/SolutionPart5.lean) (pull request 109, open at `3392f63`): reduction to two stacks of (word, repeat count) pairs.
- [SolutionPart4.lean](https://github.com/google-deepmind/cryptids/blob/3392f63/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RAHHH/SolutionPart4.lean) (pull request 109, open at `3392f63`): reduction to two stacks of (word, repeat count) pairs.
- [SolutionPart3.lean](https://github.com/google-deepmind/cryptids/blob/3392f63/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RAHHH/SolutionPart3.lean) (pull request 109, open at `3392f63`): reduction to two stacks of (word, repeat count) pairs.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer. Their stated simulation reach: 10^254.3 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepStack`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Locked `HasOneSidedWordStackReduction` specification (`TokL4 + TokR3`, `ndDfaStates = 47 ≤ 47`):
> - 5 nullary modes (`mAR`, `mBL`, `mCL`, `mDL`, `mER`), eliminating TM state `5 = F`, zero cushions.
> - Dense left alphabet `TokL = {L0, L1, L01, L011}` (`tL = L011`),
>   nowhere-dense right alphabet `TokR = {R0, R1, R001}` (`tR = R001`).
> - 46-state bottom-up (`foldr`) DFA on `R` with 53-leaf left-prefix trie (`48` `qSeeds`),
>   universal `NoFactor [1, 1, 0, 1, 1, 0, 1, 0]`, exact `WordStackCountTag` on all `validR` stacks,
>   plus shared `ListBlank` / encoding / push / `HalfUpdate` / `UnifiedJBLU` / raw step lemmas.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 3 longer or further statements are only in the file.

```text
init_reaches_339
    (init []) [tm339]⊢⁺ evalStackCfg s339_0
init_reaches_one_sided_word_stack_system
    (init []) [tm735]⊢⁺ evalStackCfg735 s₀
step_B_011_one
    (l r : zB) : multiStep tm735 ((0 >> (1 >> (1 >> l))) <{{2}} r) 3 = some (l <{{2}} (0 >> (0 >> (1 >> r))))
sweep_B_011
    (n : ℕ) (l r : zB) : multiStep tm735 ((([011] ^ n) +> l) <{{2}} r) (3 * n) = some (l <{{2}} (([001] ^ n) +> r))
sweep_D_ones
    (n : ℕ) (l r : zB) : multiStep tm735 ((([1] ^ n) +> l) <{{0}} r) n = some (l <{{0}} (([1] ^ n) +> r))
trace_B_00
    (l r : zB) : multiStep tm735 ((0 >> (0 >> l)) <{{2}} r) 3 = some ((0 >> (1 >> l)) {{4}}> r)
trace_B_0101
    (l r : zB) : multiStep tm735 ((0 >> (1 >> (0 >> (1 >> l)))) <{{2}} r) 4 = some (l <{{0}} (1 >> (0 >> (0 >> (1 >> r)))))
trace_B_010101
    (l r : zB) : multiStep tm735 ((0 >> (1 >> (0 >> (1 >> (0 >> (1 >> l)))))) <{{2}} r) 5 = some ((1 >> (1 >> l)) {{1}}> (1 >> (0 >> (0 >> (1 >> r)))))
trace_C_010101_nil
    (l : zB) : multiStep tm735 ((0 >> (1 >> (0 >> (1 >> (0 >> (1 >> l)))))) <{{3}} blank) 16 = some ((0 >> (1 >> (1 >> l))) {{4}}> (0 >> (0 >> (1 >> blank))))
trace_C_0000_nil
    (l : zB) : multiStep tm735 ((0 >> (0 >> (0 >> (0 >> l)))) <{{3}} blank) 9 = some ((0 >> (1 >> l)) {{4}}> (0 >> (0 >> (1 >> blank))))
trace_C_11_nil
    (l : zB) : multiStep tm735 ((1 >> (1 >> l)) <{{3}} blank) 5 = some ((1 >> (0 >> l)) {{1}}> blank)
trace_C_011011_nil
    (l : zB) : multiStep tm735 ((0 >> (1 >> (1 >> (0 >> (1 >> (1 >> l)))))) <{{3}} blank) 15 = some ((1 >> (0 >> (1 >> (1 >> (0 >> (1 >> l)))))) {{1}}> blank)
multiStep_perm339
    ∀ (n : ℕ) (c c' : Cfg (Fin 2) (Fin 6)), multiStep tm735 c n = some c' → multiStep tm339 (permCfg339 c) n = some (permCfg339 c')
step_E_001_one
    (l r : zB) : multiStep tm735 (l {{4}}> (0 >> (0 >> (1 >> r)))) 5 = some ((0 >> (1 >> (1 >> l))) {{4}}> r)
sweep_E_001
    (n : ℕ) (l r : zB) : multiStep tm735 (l {{4}}> (([001] ^ n) +> r)) (5 * n) = some ((([011] ^ n) +> l) {{4}}> r)
trace_A_00
    (l r : zB) : multiStep tm735 (l {{1}}> (0 >> (0 >> r))) 3 = some (l <{{3}} (0 >> (1 >> r)))
trace_E_000_nil
    (r : zB) : multiStep tm735 (blank {{4}}> (0 >> (0 >> (0 >> r)))) 7 = some (blank <{{2}} (0 >> (0 >> (1 >> r))))
trace_E_010_nil
    (r : zB) : multiStep tm735 (blank {{4}}> (0 >> (1 >> (0 >> r)))) 7 = some ((0 >> (0 >> (1 >> blank))) <{{0}} (0 >> r))
trace_E_011_nil
    (r : zB) : multiStep tm735 (blank {{4}}> (0 >> (1 >> (1 >> r)))) 7 = some ((0 >> (0 >> (1 >> blank))) <{{2}} (0 >> r))
step_none_halts_of_validLR
    ∀ s, validL s.L = true → validR s.R = true → stepStack s = none → ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), n_h ≤ 64 ∧ ((evalStackCfg735 s) [tm735]⊢^{n_h} cfg_h) ∧ (step tm735 cfg_h).isNone
halt_sound_canon
    (s : GuardedStackState StackMode TokL TokR) (hs : evalOneSidedValid guardSpec s = true) (hnone : stepStack s = none) : ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), n_h ≤ 64 ∧ ((evalStackCfg735 s) [tm735]⊢^{n_h} cfg_h) ∧ (step tm735 cfg_h).isNone
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `E> 1 1` | 1 | 1 of 1 cells wrong, 134,749 times | `step_none_halts_of_validLR`, `halt_sound_canon` |
| `A> 0 1 1 1` | 3 | 1 of 3 cells wrong, 268,844 times | `step_none_halts_of_validLR`, `halt_sound_canon` |
| `0 B> 0 1 1` | 4 | 2 of 3 cells wrong, 410,173 times | `step_none_halts_of_validLR`, `halt_sound_canon` |
| `0 0 1 1 B> 0 1 1` | 12 | 1 of 6 cells wrong, 328 times | `step_none_halts_of_validLR`, `halt_sound_canon` |
| `1 1 1 B> 0 0 0 1 1 1` | 15 | 1 of 8 cells wrong, 133,923 times; always the cell 5 to the right | `step_none_halts_of_validLR`, `halt_sound_canon` |
| `0 0 0 0 0 0 0 0 0 0 0 0 0 0 B> 0 0 0 0 0 0 0 1` | 231 | 2 of 21 cells wrong, 490 times | `step_none_halts_of_validLR`, `halt_sound_canon` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Chaotic Bell Class 3.
- Tracker: simulated to: 1.9e15 steps

## Used here

- DeepMind's map ran here for 104,857,599 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^15.2 steps (trusted).
- DeepMind states a deeper reach (10^254.3).
