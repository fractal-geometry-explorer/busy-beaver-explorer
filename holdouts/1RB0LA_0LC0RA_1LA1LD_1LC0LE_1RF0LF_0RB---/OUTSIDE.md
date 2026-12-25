# What others know about 1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RBHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RBHHH.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^1.2 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `E> 0 1` | 1 | 1 of 1 cells wrong, 24,970,129 times | `step_EL_halts` |
| `1 E> 1` | 1 | 1 of 1 cells wrong, 20,623 times | `step_EL_halts` |
| `1 1 1 0 1 E> 0 0 0` | 11 | 2 of 7 cells wrong, 9,948,438 times | `step_EL_halts` |
| `1 1 1 0 1 E> 0 0 1 1` | 21 | 1 of 8 cells wrong, 5,341,305 times | `step_EL_halts` |
| `1 1 1 0 1 E> 0 0 1 0 0` | 15 | 1 of 9 cells wrong, 7,852 times | `step_EL_halts` |
| `1 1 1 0 1 0 1 0 1 E> 0 0 1 0 0` | 29 | 1 of 13 cells wrong, 5,987 times | `step_EL_halts` |
| `1 1 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 E> 0 0 1 0 0` | 57 | 1 of 21 cells wrong, 5,299 times | `step_EL_halts` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/RWLAccHaltv3.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/RWLAccHaltv3.v): the same table started in another state.

## Wiki and community tracker

- Tracker class: Unknown.
- Tracker note: Simulated to 1.63e14 steps.
- Newer tracker: Another start of this table is proved to halt.
- Tracker: simulated to: 1.1e14 steps
