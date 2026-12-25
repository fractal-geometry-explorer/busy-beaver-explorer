# What others know about 1RB0LB_1RC0LD_0LA1RD_1LC1LE_1LF0RE_1LD---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 145): nonhalting. Files: `verify/PR143_145BEC.v`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LB_1RC0LD_0LA1RD_1LC1LE_1LF0RE_1LDHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LB_1RC0LD_0LA1RD_1LC1LE_1LF0RE_1LDHHH.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^3.3 steps (7 December snapshot, method not stated).

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `1 E> 0` | 1 | 1 of 1 cells wrong, 26,307,792 times | `step_EL_halts` |
| `1 0 1 E> 1 0` | 5 | 1 of 4 cells wrong, 8,601,453 times; always the cell 1 to the left | `step_EL_halts` |
| `1 0 1 0 0 1 E> 1 0` | 8 | 2 of 7 cells wrong, 8,673,333 times | `step_EL_halts` |
| `1 0 A> 0 0 1 1 0 0 0` | 34 | 1 of 8 cells wrong, 22 times; always the cell 4 to the right | `step_AL_halts` |
| `1 0 1 0 0 0 E> 1 0 0` | 20 | 1 of 8 cells wrong, 286,705 times | `step_EL_halts` |
| `1 0 1 1 0 0 E> 0 0 0` | 28 | 1 of 8 cells wrong, 71,238 times | `step_EL_halts` |
| `1 0 1 1 1 1 0 0 0 E> 1 0 0` | 49 | 1 of 11 cells wrong, 36,442 times | `step_EL_halts` |
| `1 0 1 1 1 1 1 1 E> 1 0 0 0` | 56 | 2 of 11 cells wrong, 1,443 times | `step_EL_halts` |

43 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 3850](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L3850): proved to halt together with `1LB---_1LC1LF_0LD1RB_1RE0LE_1RC0LB_1LA0RF`
- [verify/Eqv_v2.v, line 9990](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L9990): proved to halt together with `1LB1LE_0LC1RA_1RD0LD_1RB0LA_1LF0RE_1LA---`
- [verify/PR143_145BEC.v, line 2002](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR143_145BEC.v#L2002): `checked_nonhalt:  cert145=true -> ~halts tm c0`

## Wiki and community tracker

- Tracker class: Unknown.
- Tracker note: Simulated to 2.177e14 steps.
- Newer tracker: Slightly edited tapes can halt.
- Tracker: simulated to: 2.2e14 steps
