# What others know about 1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 158): nonhalting. Files: `verify/FT7Pair.v`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_HHH1LC.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_HHH1LC.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^9.5 steps (7 December snapshot, method not stated).

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 1 D> 0` | 2 | 1 of 2 cells wrong, 28,702 times | `step_mD_1_nil_halts`, `step_mD_1_succ_halts` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/FT7Pair.v, line 2029](https://github.com/ccz181078/busycoq/blob/2e09779/verify/FT7Pair.v#L2029): `nonhalt:  ~halts tm c0`

## Other repositories

- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m177](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m177) (15 files name this machine)

## Wiki and community tracker

- Tracker class: Chaotic Fractal Type 1.
- Tracker: simulated to: 1.5e27 steps
