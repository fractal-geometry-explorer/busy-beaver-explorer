# What others know about 1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 148): nonhalting. Files: `verify/Sk1Class1_M5_Binary.v`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_HHH1RD.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OdometerReduction/M_1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_HHH1RD.lean) (main at `b4d84c3`): reduction to an odometer (carry through a list of digits).
- Their family name: Unary-Binary Bounded Stack Counter. Their stated simulation reach: 10^7,577 steps (7 December snapshot, method not stated).

### Their description

> Formal `IsValidAcceleration` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD`.
>
> Along the trajectory from step 4 onward, the machine returns to right-moving configurations
> $$B(L, E, c) := \mathrm{encStack}(L)\,\mathrm{B}{>}\,\mathrm{encRight}(E, c)$$
> where `encStack L` encodes unary blocks $1^{a_i + 1} 0$ outward on the left and `encRight E c`
> encodes even-width blocks $1^{2 e_j + 1} 0$ followed by a bottom block $1^{c + 1}$ on the right.
> Starting from `init []`, the machine reaches $B([0], [], 1)$ in 4 raw steps.
>
> ## Accelerated Transition Rules
>
> ```text
> drainD([], E, c)              = B([0], E, c)
> drainD((2k + 1) :: Lt, E, c)  = B(bumpHead Lt, 0^(k + 1) ++ E, c)
> drainD(2k :: Lt, E, c)        = drainD(Lt, [], c + 2)              if 0^k ++ E = []
>                               = drainD(Lt, (e + 1) :: Et, c)       if 0^k ++ E = e :: Et
>
> B(L, [], c)                   -> drainD(bumpHeadBy c L, [], 3)
> B(L, [e0], 0)                 -> drainD(bumpHeadBy (2 * e0) L, [], 2)
> B(L, [e0], 1)                 -> Halt
> B(L, [e0], 2)                 -> B(bumpHead (bumpHeadBy (2 * e0) L), [0, 0], 1)
> B(L, [e0], 3)                 -> drainD(bumpHeadBy (2 * e0) L, [1], 0)
> B(L, [e0], c + 4)             -> drainD(bumpHeadBy (2 * e0) L, [1, 0], c)
> B(L, e0 :: 0 :: E2, c)        -> drainD(bumpHeadBy (2 * e0) L, 1 :: E2, c)
> B(L, e0 :: 1 :: E2, c)        -> B(4 :: bumpHeadBy (2 * e0) L, E2, c)
> B(L, e0 :: (e1 + 2) :: E2, c) -> drainD(4 :: bumpHeadBy (2 * e0) L, e1 :: E2, c)
>
> Start: B([0], [], 1), reached after 4 raw TM steps
> ```
>
> Restricting to the Poincaré return section $L = [0]$ eliminates the left stack completely, yielding
> a single-stack transition system $B_{\mathrm{HL}}(E, c) := B([0], E, c)$ starting at
> $B_{\mathrm{HL}}([], 1)$.

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `B> 1 0 1 1 0` | 4 | 1 of 4 cells wrong, 16,637,501 times | `halt_B_single_one` |
| `B> 1 1 1 0 1 1 0` | 10 | 1 of 6 cells wrong, 19,918 times | `halt_B_single_one` |
| `B> 1 1 1 1 1 0 1 1 0` | 16 | 1 of 8 cells wrong, 16 times | `halt_B_single_one` |
| `B> 1 1 1 1 1 1 1 0 1 1 0` | 22 | 2 of 10 cells wrong, 25 times | `halt_B_single_one` |
| `B> 1 1 1 1 1 1 1 1 1 0 1 1 0` | 28 | 3 of 12 cells wrong, 24,854 times | `halt_B_single_one` |
| `B> 1 1 1 1 1 1 1 1 1 1 1 0 1 1 0` | 34 | 3 of 14 cells wrong, 22 times | `halt_B_single_one` |
| `B> 1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 1 0` | 40 | 4 of 16 cells wrong, 58 times | `halt_B_single_one` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 4330](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L4330): proved to halt together with `1RB0LD_1LC0RC_1RD1LA_1RB1RE_0LC1RF_---1RA`
- [verify/Sk1Class1_M5_Binary.v, line 275](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Sk1Class1_M5_Binary.v#L275): `blank_entry:  c0 -[tm]->* era true (if early edge f then e *> 0inf else z *> 0inf)`
- [verify/Sk1Class1_M5_Binary.v, line 2664](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Sk1Class1_M5_Binary.v#L2664): `nonhalt:  ~halts tm c0`

## Wiki and community tracker

- Tracker class: Skelet 1-like Class 1.
- Tracker: simulated to: 1.0e17 steps
