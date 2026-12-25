# What others know about 1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 146): nonhalting. Files: `verify/Sk1Class1_M5_Binary.v`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_HHH1RD.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_HHH1RD.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Unary-Binary Bounded Stack Counter. Their stated simulation reach: 10^9,366 steps (7 December snapshot, method not stated).

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD`.
>
> E1 sibling of `1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD`: 2-mode bounded-digit (`d <= 5`)
> stack odometer closed under `peel_D_even`, `drain_D_zeros`, `drain_D_aux_zeros`.

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.
- [verify/Sk1Class1_M5_Binary.v, line 276](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Sk1Class1_M5_Binary.v#L276): `blank_entry:  c0 -[tm]->* era true (if early edge f then e *> 0inf else z *> 0inf)`
- [verify/Sk1Class1_M5_Binary.v, line 2670](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Sk1Class1_M5_Binary.v#L2670): `nonhalt:  ~halts tm c0`

## Wiki and community tracker

- Tracker class: Skelet 1-like Class 1.
- Tracker: simulated to: 3.3e19 steps
