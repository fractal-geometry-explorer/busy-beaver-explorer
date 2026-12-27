# What others know about 1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Outside proof or run:** halts, by shok-ing (github.com/shok-ing): https://github.com/shok-ing/bb6/tree/main/1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RAHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RAHHH.lean) (main at `b4d84c3`): reduction to two stacks of (word, repeat count) pairs.
- [PriorGuarded.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RAHHH/PriorGuarded.lean) (main at `b4d84c3`): reduction to two stacks of (word, repeat count) pairs.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer. Their stated simulation reach: 10^4.1 steps (7 December snapshot, method not stated).

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `1 1 D> 1` | 2 | 1 of 2 cells wrong, 34,581,659 times | `step_A_111_halt`, `core_halt_sound` and others |
| `1 1 1 0 D> 1` | 4 | 1 of 4 cells wrong, 23,043,591 times | `core_halt_sound`, `guarded_list_counter_halt_sound` |
| `1 1 1 0 1 0 1 0 1 0 1 D> 1 0 0` | 27 | 2 of 13 cells wrong, 135 times | `core_halt_sound` |
| `1 1 1 1 0 1 1 0 1 1 0 1 1 0 D> 1 0 0 0` | 42 | 2 of 17 cells wrong, 1,090 times | `core_halt_sound` |
| `1 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 D> 1 0 0 0` | 44 | 2 of 19 cells wrong, 538 times | `guarded_list_counter_halt_sound` |
| `1 1 1 A> 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 0 0` | 39 | 2 of 21 cells wrong, 103 times | `core_halt_sound`, `guarded_list_counter_halt_sound` |
| `11100100100100 A> 01010101010000` | 56 | 3 of 27 cells wrong, once | `core_halt_sound` |
| `11100000101010 A> 0101010100100000` | 106 | 5 of 29 cells wrong, 46 times | `guarded_list_counter_halt_sound` |

23 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- No tape obtained from: `one_sided_word_stack_halt_sound`. Read them in their file.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Other repositories

- [shok-ing/bb6: 1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---](https://github.com/shok-ing/bb6/tree/a31f720/1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---)
- [shok-ing/bb6: 1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---/rocq](https://github.com/shok-ing/bb6/tree/a31f720/1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---/rocq)
- [shok-ing/bb6: 1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---/sim](https://github.com/shok-ing/bb6/tree/a31f720/1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---/sim)
- [shok-ing/bb6: README.md](https://github.com/shok-ing/bb6/tree/a31f720/README.md)

## Wiki and community tracker

- Tracker class: Shift-overflow bouncer counter.
- Newer tracker: Mirror twins: a shift-overflow bouncer counter whose block slowly erodes.
- Tracker: simulated to: 2.4e17 steps
