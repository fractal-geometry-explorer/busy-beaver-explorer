# What others know about 1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 138): nonhalting. Files: `verify/PR130_138_NestedBouncer.v`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RAHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RAHHH.lean) (main at `b4d84c3`): reduction to two stacks of (word, repeat count) pairs.
- [PriorGuarded.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RAHHH/PriorGuarded.lean) (main at `b4d84c3`): reduction to two stacks of (word, repeat count) pairs.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer. Their stated simulation reach: 10^6,062 steps (7 December snapshot, method not stated).

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `D> 1 1` | 1 | 1 of 1 cells wrong, 7,100 times | `step_mDR_11_halt`, `step_halt_mDR` and others |
| `B> 1 1 1` | 2 | 1 of 2 cells wrong, 8,928 times | `guarded_list_counter_halt_sound` |
| `D> 0 0 1 1 1` | 4 | 1 of 4 cells wrong, 7,058 times | `guarded_list_counter_halt_sound` |
| `D> 1 0 0 1 1 1` | 5 | 1 of 5 cells wrong, 23 times; always the cell 5 to the right | `step_halt_mDR` |
| `B> 1 1 0 0 1 1 1` | 6 | 1 of 6 cells wrong, 23 times; always the cell 6 to the right | `guarded_list_counter_halt_sound` |
| `0 0 1 D> 0 0 0 1 1` | 16 | 1 of 7 cells wrong, 19 times; always the cell 4 to the right | `step_halt_mDR`, `guarded_list_counter_halt_sound` |
| `0 0 0 0 1 D> 1 0 0 0 1` | 30 | 1 of 9 cells wrong, once; always the cell 4 to the left | `guarded_list_counter_halt_sound` |
| `0 0 1 0 1 D> 0 0 0 0 1 1` | 23 | 1 of 10 cells wrong, once; always the cell 2 to the left | `step_halt_mDR` |

7 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- No tape obtained from: `one_sided_word_stack_halt_sound`. Read them in their file.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/FARv1.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/FARv1.v): the same table started in another state.
- [verify/PR130_138_NestedBouncer.v, line 1418](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR130_138_NestedBouncer.v#L1418): `nonhalt_B:  ~halts TM1.tm (B;; tape0)`

## Wiki and community tracker

- Tracker class: Bell-like.
- Newer tracker: One table, two starts. Token rules proved in Rocq. Marks on a periodic background act as a base-3 odometer. Invariant open.
- Tracker: simulated to: 1.8e79 steps
