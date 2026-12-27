# What others know about 1RB1LC_1LA0RE_0LD---_1LB1LD_1RB1RF_0LA0RB

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LC_1LA0RE_0LDHHH_1LB1LD_1RB1RF_0LA0RB.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1LC_1LA0RE_0LDHHH_1LB1LD_1RB1RF_0LA0RB.lean) (main at `b4d84c3`): reduction to two stacks of (word, repeat count) pairs.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer. Their stated simulation reach: 10^1.2 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepStack`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 2 longer or further statements are only in the file.

```text
init_reaches_one_sided_word_stack_system
    (init []) [target_tm]⊢⁺ evalStackCfg s₀
step_mAL_1
    (L R : tape) : multiStep target_tm ((lb1 L) <{{0}} R) 1 = some (L <{{2}} (lb1 R))
step_mAL_halt
    (L R : tape) : ∃ cfg_h, multiStep target_tm (lb1 (lb1 L) <{{0}} R) 1 = some cfg_h ∧ (step target_tm cfg_h).isNone = true
step_B_111
    (L R : tape) : multiStep target_tm (L {{1}}> (lb1 (lb1 (lb1 R)))) 3 = some ((lb0 (lb1 (lb0 L))) {{1}}> R)
ms_B_ones3
    (n : ℕ) (L R : tape) : multiStep target_tm (L {{1}}> (([1] ^ (3 * n)) +> R)) (3 * n) = some ((([010] ^ n) +> L) {{1}}> R)
step_E_01
    (L R : tape) : multiStep target_tm (L {{4}}> (lb0 (lb1 R))) 2 = some ((lb0 (lb1 L)) {{4}}> R)
ms_E_R01
    (n : ℕ) (L R : tape) : multiStep target_tm (L {{4}}> (([01] ^ n) +> R)) (2 * n) = some ((([01] ^ n) +> L) {{4}}> R)
step_E_111
    (L R : tape) : multiStep target_tm (L {{4}}> (lb1 (lb1 (lb1 R)))) 3 = some ((lb0 (lb0 (lb1 L))) {{4}}> R)
ms_E_ones3
    (n : ℕ) (L R : tape) : multiStep target_tm (L {{4}}> (([1] ^ (3 * n)) +> R)) (3 * n) = some ((([001] ^ n) +> L) {{4}}> R)
step_E_1_0_halt
    (L R : tape) : ∃ cfg_h, multiStep target_tm ((lb1 L) {{4}}> (lb1 (lb0 R))) 3 = some cfg_h ∧ (step target_tm cfg_h).isNone = true
step_E_11_B_other
    (L R : tape) : multiStep target_tm (L {{4}}> (lb1 (lb1 R))) 2 = some ((lb0 (lb1 L)) {{1}}> R)
step_E_11_0_R1
    (L R : tape) : multiStep target_tm (L {{4}}> (lb1 (lb1 (lb0 R)))) 4 = some ((lb1 (lb1 L)) {{1}}> (lb1 R))
step_E_00_halt
    (L R : tape) : False → ∃ cfg_h, multiStep target_tm (L {{4}}> (lb0 (lb0 R))) 1 = some cfg_h ∧ (step target_tm cfg_h).isNone = true
step_D_01_R0
    (L R : tape) : multiStep target_tm ((lb0 (lb1 L)) <{{3}} (lb0 R)) 6 = some (L <{{3}} (lb0 (lb1 (lb0 R))))
ms_D_L01
    (n : ℕ) (L R : tape) : multiStep target_tm ((([01] ^ n) +> L) <{{3}} (lb0 R)) (6 * n) = some (L <{{3}} (([01] ^ n) +> (lb0 R)))
ms_D_ones
    (n : ℕ) (L R : tape) : multiStep target_tm ((([1] ^ n) +> L) <{{3}} R) n = some (L <{{3}} (([1] ^ n) +> R))
step_D_001_C
    (L R : tape) : multiStep target_tm ((lb0 (lb0 (lb1 L))) <{{3}} R) 3 = some (L <{{2}} (lb1 (lb1 (lb1 R))))
step_C_001_D
    (L R : tape) : multiStep target_tm ((lb0 (lb0 (lb1 L))) <{{2}} R) 7 = some (L <{{3}} (lb0 (lb1 (lb0 R))))
ms_D_001_pairs
    (q : ℕ) (L R : tape) : multiStep target_tm ((([001] ^ (2 * q)) +> L) <{{3}} R) (10 * q) = some (L <{{3}} (([010111] ^ q) +> R))
step_D_00
    (L R : tape) : multiStep target_tm ((lb0 (lb0 L)) <{{3}} R) 2 = some (L <{{0}} (lb1 (lb1 R)))
step_C_0
    (L R : tape) : multiStep target_tm ((lb0 L) <{{2}} R) 1 = some (L <{{3}} (lb0 R))
step_C_000
    (L R : tape) : multiStep target_tm ((lb0 (lb0 (lb0 L))) <{{2}} R) 3 = some (L <{{0}} (lb1 (lb1 (lb0 R))))
step_C_01
    (L R : tape) : multiStep target_tm ((lb0 (lb1 L)) <{{2}} R) 2 = some (L <{{3}} (lb1 (lb0 R)))
one_sided_word_stack_halt_sound
    (s : GuardedStackState StackMode TokL TokR) (hv : evalOneSidedValid guardSpec s = true) (hs : stepStack s = none) : ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `1 A> 1` | 1 | 1 of 1 cells wrong, 31,262,891 times | `step_mAL_halt`, `one_sided_word_stack_halt_sound` |
| `1 E> 0 0` | 3 | 1 of 2 cells wrong, 4,368 times; always the cell 1 to the left | `one_sided_word_stack_halt_sound` |
| `1 E> 1 0` | 3 | 1 of 2 cells wrong, 18,808,666 times; always the cell 1 to the left | `step_E_1_0_halt`, `one_sided_word_stack_halt_sound` |
| `1 1 0 0 0 E> 0 0` | 7 | 2 of 6 cells wrong, 2,936 times | `one_sided_word_stack_halt_sound` |
| `1 1 0 1 0 1 0 0 0 0 0 D> 0 0 0` | 71 | 3 of 13 cells wrong, 968 times | `one_sided_word_stack_halt_sound` |
| `1 1 0 1 0 1 0 1 0 0 1 0 0 E> 0 0 0 0 0` | 97 | 3 of 17 cells wrong, 31,173 times | `one_sided_word_stack_halt_sound` |
| `1 1 0 0 0 1 0 0 1 0 0 1 0 0 1 0 0 E> 0 0` | 27 | 3 of 18 cells wrong, 4 times | `one_sided_word_stack_halt_sound` |
| `1 1 0 0 0 0 0 0 1 0 1 0 1 0 E> 0 0 0 0 0 0` | 56 | 2 of 19 cells wrong, 109 times | `one_sided_word_stack_halt_sound` |

7 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- No tape obtained from: `step_E_00_halt`. Read them in their file.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 16830](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L16830): proved to halt together with `1RB1RF_1LC0RA_1RB1LD_0LE---_1LB1LE_0LC0RB`

## Wiki and community tracker

- Tracker class: Unknown.
- Tracker note: Messy bouncer
- Newer tracker: A bouncer over a periodic texture, with defects.
- Tracker: simulated to: 9.5e14 steps

## Used here

- DeepMind's map ran here for 31,457,279 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^10.3 steps (trusted).
