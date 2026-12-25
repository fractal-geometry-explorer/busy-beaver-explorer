# What others know about 1RB0LC_1RC1RF_1LD0RA_1LE0LD_1RC0LA_0LA---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 79): nonhalting. Files: `M_1RB0LC_1RC1RF_1LD0RA_1LE0LD_1RC0LA_0LAHHH.v`.

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.
- [verify/M_1RB0LC_1RC1RF_1LD0RA_1LE0LD_1RC0LA_0LAHHH.v, line 2](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB0LC_1RC1RF_1LD0RA_1LE0LD_1RC0LA_0LAHHH.v#L2): `init_reaches_start:  c0 -->* encode startState`
- [verify/M_1RB0LC_1RC1RF_1LD0RA_1LE0LD_1RC0LA_0LAHHH.v, line 13](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB0LC_1RC1RF_1LD0RA_1LE0LD_1RC0LA_0LAHHH.v#L13): `init_reaches_start:  c0 -->* encode startState`

## Other repositories

- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m52](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m52) (3 files name this machine)

## Wiki and community tracker

- Tracker class: Quadratic Mess.
- Newer tracker: A stack of counters drained by a level chain. A halt needs an exact hit of a small target set.
- Tracker: simulated to: 2.9e79 steps
