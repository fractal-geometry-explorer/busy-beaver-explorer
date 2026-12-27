# What others know about 1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 149): nonhalting. Files: `verify/Sk1Class1_M5_Binary.v`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RF_1LC1RD_1RA1LD_1RE0LA_HHH0RC_0LC1RB.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1RF_1LC1RD_1RA1LD_1RE0LA_HHH0RC_0LC1RB.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Unary-Binary Bounded Stack Counter. Their stated simulation reach: 10^7,144 steps (7 December snapshot, method not stated).

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB`.
>
> Two-mode bounded-digit (`d <= 5`) stack odometer closed under even-peel and zero-drain
> contractions (`peel_D_even`, `drain_D_zeros`, `drain_D_aux_zeros`, `peel_D_aux_even`).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Sk1Class1_M5_Binary.v, line 278](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Sk1Class1_M5_Binary.v#L278): `blank_entry:  c0 -[tm]->* era true (if early edge f then e *> 0inf else z *> 0inf)`
- [verify/Sk1Class1_M5_Binary.v, line 2694](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Sk1Class1_M5_Binary.v#L2694): `nonhalt:  ~halts tm c0`

## Wiki and community tracker

- Tracker class: Skelet 1-like Class 1.
- Tracker: simulated to: 1.0e17 steps
