# What others know about 1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA0RF_0LD---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 108): halts. Files: `M_1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA0RF_0LDHHH.v`, `PR100RunShared.v`.

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_Misc_v2.v, line 361](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_Misc_v2.v#L361): proved to halt together with `1LB0RC_1LC1LA_1LD0LF_0RE---_1RA1RE_0LA0LD`
- [verify/M_1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA0RF_0LDHHH.v, line 6](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA0RF_0LDHHH.v#L6): `halt_from_certificate:  check_start 19 B = true -> halts tm c0`
- [verify/M_1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0LCHHH.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0LCHHH.v): the same table started in another state.

## Wiki and community tracker

- Tracker class: Chaotic Bell Class 1.
- Newer tracker: Chaotic Bell with a neighbour that halts.
- Tracker: simulated to: 1.4e13 steps
