# What others know about 1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 151): nonhalting. Files: `verify/Sk1Class1_M5_Binary.v`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_HHH1LC.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_HHH1LC.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: 2nd-Order Stride-k Digit-Stack. Their stated simulation reach: 10^9,747 steps (7 December snapshot, method not stated).

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC`.
>
> E1 sibling of `1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB` in the 2nd-Order Stride-k Digit-Stack
> family (`B1`/`E1`/`E0`/`C1`).

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 1 C> 1` | 2 | 1 of 2 cells wrong, 16,640,614 times | `rule_C1_one` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Sk1Class1_M5_Binary.v, line 2607](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Sk1Class1_M5_Binary.v#L2607): `start98:  c0 -[rotated]->* flip_conf (rename D,snd entry98)`
- [verify/Sk1Class1_M5_Binary.v, line 2676](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Sk1Class1_M5_Binary.v#L2676): `nonhalt:  ~halts tm c0`

## Wiki and community tracker

- Tracker class: Skelet 1-like Class 1.
- Tracker: simulated to: 1.0e17 steps
