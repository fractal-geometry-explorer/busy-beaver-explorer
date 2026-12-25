# What others know about 1RB1RF_0RC0LB_1LD1RE_1LB1RF_---0RF_1RD0RA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 55): nonhalting. Files: `verify/M_1RB0RF_1LC1RA_0RD0LC_1LB1RE_HHH0RA_1RC1RA.v`.

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 22550](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L22550): proved to halt together with `1LB1RD_1LC1RE_0RA0LC_---0RE_1RB0RF_1RC1RE`
- [verify/M_1RB0RF_1LC1RA_0RD0LC_1LB1RE_HHH0RA_1RC1RA.v, line 2](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB0RF_1LC1RA_0RD0LC_1LB1RE_HHH0RA_1RC1RA.v#L2): `startA:  c0 -->* cfg (N.to_nat v0A) r0A`
- [verify/M_1RB0RF_1LC1RA_0RD0LC_1LB1RE_HHH0RA_1RC1RA.v, line 3350](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB0RF_1LC1RA_0RD0LC_1LB1RE_HHH0RA_1RC1RA.v#L3350): `nonhalt:  ~ halts tm c0`

## Wiki and community tracker

- Tracker class: Bell eats counter.
- Newer tracker: We have a reviewed Rocq proof that it never halts and plan to post it soon.
- Tracker: simulated to: 1.0e12 steps
