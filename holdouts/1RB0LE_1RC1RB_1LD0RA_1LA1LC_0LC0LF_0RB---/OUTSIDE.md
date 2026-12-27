# What others know about 1RB0LE_1RC1RB_1LD0RA_1LA1LC_0LC0LF_0RB---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 102): halts. Files: `verify/M_1RB0LE_1RC1RB_1LD0RA_1LA1LC_0LC0LF_0RBHHH.v`.

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_Misc_v2.v, line 251](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_Misc_v2.v#L251): proved to halt together with `1LB0LF_0RC---_1RD1RC_1LE0RA_1LA1LD_0LD0LB`
- [verify/M_1RB0LE_1RC1RB_1LD0RA_1LA1LC_0LC0LF_0RBHHH.v, line 284](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB0LE_1RC1RB_1LD0RA_1LA1LC_0LC0LF_0RBHHH.v#L284): `halt_from_certificate:  ShiftScan.check k D = true -> halts tm c0`
- [verify/M_1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0LCHHH.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0LCHHH.v): the same table started in another state.

## Wiki and community tracker

- Tracker class: Chaotic Bell Class 1.
- Newer tracker: Chaotic Bell with a neighbour that halts.
- Tracker: simulated to: 1.4e13 steps
