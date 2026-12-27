# What others know about 1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_---1RA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 156): nonhalting. Files: `verify/SOC93.v`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_HHH1RA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_HHH1RA.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Interleaved Multi-Separator Pair-Stack. Their stated simulation reach: 10^35.4 steps (7 December snapshot, method not stated).

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `E> 0 0` | 1 | 1 of 1 cells wrong, 4,411,776 times | `rule_E_nil` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/SOC93.v, line 9](https://github.com/ccz181078/busycoq/blob/2e09779/verify/SOC93.v#L9): `nonhalt:  ~halts tm c0`

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: Looks like a binary shift-overflow counter. No exact rule found by 3e8 steps.
- Tracker: simulated to: 1e145 steps
