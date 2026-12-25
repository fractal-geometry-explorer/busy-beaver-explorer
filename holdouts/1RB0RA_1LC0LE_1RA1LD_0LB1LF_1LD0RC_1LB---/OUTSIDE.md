# What others know about 1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 130): nonhalting. Files: `verify/PR130_138_NestedBouncer.v`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LBHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LBHHH.lean) (main at `b4d84c3`): reduction to two stacks of (word, repeat count) pairs.
- [PriorGuarded.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LBHHH/PriorGuarded.lean) (main at `b4d84c3`): reduction to two stacks of (word, repeat count) pairs.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer. Their stated simulation reach: 10^1,007 steps (7 December snapshot, method not stated).

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `1 D> 1` | 1 | 1 of 1 cells wrong, 10,119 times | `step_mDL_11_halt`, `step_halt_mDL` and others |
| `1 1 C> 1` | 2 | 1 of 2 cells wrong, 16,487 times | `guarded_list_counter_halt_sound` |
| `1 1 1 0 0 D> 1` | 5 | 1 of 5 cells wrong, 40 times | `step_halt_mDL` |
| `1 1 0 0 D> 0 1 0 0` | 16 | 1 of 7 cells wrong, 34 times | `step_halt_mDL` |
| `1 1 0 0 0 D> 0 1 0 1 0 0` | 23 | 2 of 10 cells wrong, 33 times | `step_halt_mDL` |
| `1 1 1 1 0 0 0 0 1 C> 1 1 1 0 0 0 0` | 59 | 3 of 15 cells wrong, once | `guarded_list_counter_halt_sound` |
| `1 1 0 0 0 0 0 D> 0 1 0 0 1 0 0 1 0 0 0 0` | 101 | 3 of 18 cells wrong, 40 times | `step_halt_mDL` |
| `1 1 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 C> 1` | 21 | 2 of 21 cells wrong, 7,473 times | `guarded_list_counter_halt_sound` |

3 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- No tape obtained from: `one_sided_word_stack_halt_sound`. Read them in their file.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/FARv1.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/FARv1.v): the same table started in another state.
- [verify/PR130_138_NestedBouncer.v, line 16](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR130_138_NestedBouncer.v#L16): `start:  c0 -->* cfg 2 (lv 0 72 (lv 12 26 R3))`

## Wiki and community tracker

- Tracker class: Bell-like.
- Newer tracker: One table, two starts. Token rules proved in Rocq. Marks on a periodic background act as a base-3 odometer. Invariant open.
- Tracker: simulated to: 5.1e79 steps
