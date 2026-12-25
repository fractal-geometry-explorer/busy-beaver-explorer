# What others know about 1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request None): nonhalting. Files: `verify/Long49.v`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RAHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RAHHH.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Interleaved Multi-Separator Pair-Stack. Their stated simulation reach: 10^279.2 steps (7 December snapshot, method not stated).

### Their description

> Formal `HasStackReduction` proof for `1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA---`,
> a 5-mode (`MA`, `MAt`, `MFR`, `MD`, `MBL`) asymmetric `(3, 2)`-separator zero-digit
> pair-stack (`dSym = 0, sSym = 1`) with mod-3 separator contractions. Paired twin of
> `1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RA---`.

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_Misc.v, line 3398](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_Misc.v#L3398): proved to halt together with `1LB1RC_0LC0LE_0RD0RF_1RA0RB_1LB0LA_1RD---`
- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.
- [verify/Long49.v, line 9](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Long49.v#L9): `init:  c0 -[tm]->* ready start`

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: A doubling counter on words.
- Tracker: simulated to: 1.0e38 steps
