# What others know about 1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 150): nonhalting. Files: `verify/Sk1Class1_M5_Binary.v`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_HHH1RB.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_HHH1RB.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: 2nd-Order Stride-k Digit-Stack. Their stated simulation reach: 10^10,094 steps (7 December snapshot, method not stated).

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB`.
>
> In the **2nd-Order Stride-k Digit-Stack** family, the machine enters a 6-mode (`A`, `B`, `C`, `D`,
> `E`, `BR`) single-zero-separated `1`-run digit-stack system (`encLeft1`, `encRight1`), closed
> under modular left/right sweeps.

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `B> 1 1 0` | 2 | 1 of 2 cells wrong, 16,642,569 times | `rule_BR_one`, `counterexample_validStack67_BR_one_halts` |
| `A> 0 1 1 0` | 3 | 1 of 3 cells wrong, 16,642,565 times | `preimage_A_one_halts` |
| `B> 0 1 0 1 1 0` | 5 | 1 of 5 cells wrong, 16,624,722 times | `preimage_B_zero_one_halts`, `counterexample_validStack67_B_zero_one_halts` |
| `D> 0 1 0 1 1 0` | 5 | 1 of 5 cells wrong, 17,867 times | `preimage_D_zero_one_halts` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Sk1Class1_M5_Binary.v, line 273](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Sk1Class1_M5_Binary.v#L273): `blank_entry:  c0 -[tm]->* era true (if early edge f then e *> 0inf else z *> 0inf)`
- [verify/Sk1Class1_M5_Binary.v, line 2682](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Sk1Class1_M5_Binary.v#L2682): `nonhalt:  ~halts tm c0`

## Wiki and community tracker

- Tracker class: Skelet 1-like Class 1.
- Tracker: simulated to: 3.2e17 steps
