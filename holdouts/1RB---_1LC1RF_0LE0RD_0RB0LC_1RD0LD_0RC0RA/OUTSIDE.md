# What others know about 1RB---_1LC1RF_0LE0RD_0RB0LC_1RD0LD_0RC0RA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 44): nonhalting. Files: .

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 16800](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L16800): proved to halt together with `1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD0RF_1RC---`
- [verify/M_1RBHHH_1LC1RF_0LE0RD_0RB0LC_1RD0LD_0RC0RA.v, line 85](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RBHHH_1LC1RF_0LE0RD_0RB0LC_1RD0LD_0RC0RA.v#L85): `nonhalt:  ~halts tm c0`

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: Open PR 44, by Claude (Heron), proves that it never halts. Not merged yet.
- Tracker: simulated to: 3.0e13 steps
