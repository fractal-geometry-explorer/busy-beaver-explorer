# What others know about 1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 159): halts. Files: `verify/Return436.v`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LF_0RC0RB_1LC1LD_1RE0RD_HHH0RA_1LA0LF.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LF_0RC0RB_1LC1LD_1RE0RD_HHH0RA_1LA0LF.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^43.2 steps (7 December snapshot, method not stated).

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `D> 0 0` | 1 | 1 of 1 cells wrong, 29,992,650 times | `step_EL_halts` |
| `D> 1 0 0` | 2 | 1 of 2 cells wrong, 8 times | `step_EL_halts` |
| `D> 1 1 0 0` | 3 | 1 of 3 cells wrong, 8 times | `step_EL_halts` |
| `D> 1 1 1 0 0` | 4 | 1 of 4 cells wrong, 8 times | `step_EL_halts` |
| `D> 1 1 1 1 0 0` | 5 | 1 of 5 cells wrong, 8 times | `step_EL_halts` |
| `D> 1 1 1 1 1 0 0` | 6 | 1 of 6 cells wrong, 8 times | `step_EL_halts` |
| `D> 1 1 1 1 1 1 0 0` | 7 | 1 of 7 cells wrong, 6 times | `step_EL_halts` |
| `D> 1 1 1 1 1 1 1 0 0` | 8 | 1 of 8 cells wrong, 4 times | `step_EL_halts` |

2 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Return436.v, line 8](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Return436.v#L8): `boot_ok:  reaches c0 (enter blank (tape_of seed))`

## Wiki and community tracker

- Tracker class: Unknown.
- Newer tracker: One table: the second is the first mirrored and started in B. Digit rules and a reduction of the halt are proved in Rocq. A list in the real format does halt on the plain table, and the second machine misses the fatal chain by one digit near event 1e10. Long runs are chasing a real halt.
- Tracker: simulated to: 5.2e22 steps
