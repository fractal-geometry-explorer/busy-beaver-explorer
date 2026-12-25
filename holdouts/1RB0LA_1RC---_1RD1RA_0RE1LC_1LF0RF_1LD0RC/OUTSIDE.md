# What others know about 1RB0LA_1RC---_1RD1RA_0RE1LC_1LF0RF_1LD0RC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 143): nonhalting. Files: `verify/PR143_145BEC.v`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LA_1RCHHH_1RD1RA_0RE1LC_1LF0RF_1LD0RC.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LA_1RCHHH_1RD1RA_0RE1LC_1LF0RF_1LD0RC.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^3.1 steps (7 December snapshot, method not stated).

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `A> 0 1` | 1 | 1 of 1 cells wrong, 26,292,942 times | `step_EL_halts` |
| `0 A> 1 1 0 1` | 5 | 1 of 4 cells wrong, 8,581,246 times; always the cell 1 to the right | `step_EL_halts` |
| `0 A> 1 1 0 0 1 0 1` | 8 | 2 of 7 cells wrong, 8,658,766 times | `step_EL_halts` |
| `0 0 A> 0 0 0 1 1 0 1` | 28 | 1 of 8 cells wrong, 76,542 times | `step_EL_halts` |
| `0 0 A> 1 0 0 0 1 0 1` | 20 | 1 of 8 cells wrong, 312,022 times | `step_EL_halts` |
| `0 0 0 1 1 0 E> 0 0 1` | 34 | 1 of 8 cells wrong, 26 times; always the cell 4 to the left | `step_AL_halts` |
| `0 0 A> 1 0 0 0 1 1 1 1 0 1` | 49 | 1 of 11 cells wrong, 39,585 times | `step_EL_halts` |
| `0 0 0 A> 1 1 1 1 1 1 1 0 1` | 56 | 2 of 11 cells wrong, 2,075 times | `step_EL_halts` |

43 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.
- [verify/PR143_145BEC.v, line 2018](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR143_145BEC.v#L2018): `checked_nonhalt:  found 425000000 (start false)=true -> ~halts tm c0`

## Wiki and community tracker

- Tracker class: Unknown.
- Tracker note: Simulated to 2.264e14 steps.
- Newer tracker: Grows very slowly or stalls.
- Tracker: simulated to: 2.4e14 steps
