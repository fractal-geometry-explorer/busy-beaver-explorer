# What others know about 1RB1RD_0LC0LB_0RE0LD_1LB0RB_1RF---_0RA0RC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 89): halts. Files: `M_1RB1RD_0LC0LB_0RE0LD_1LB0RB_1RFHHH_0RA0RC.v`.

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 25640](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L25640): proved to halt together with `1LB0RB_0LC0LB_0RD0LA_1RE---_0RF0RC_1RB1RA`
- [verify/M_1RB1RD_0LC0LB_0RE0LD_1LB0RB_1RFHHH_0RA0RC.v, line 1](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB1RD_0LC0LB_0RE0LD_1LB0RB_1RFHHH_0RA0RC.v#L1): `halted_halts:  Q * tape) : halted tm c -> halts tm c`
- [verify/M_1RB1RD_0LC0LB_0RE0LD_1LB0RB_1RFHHH_0RA0RC.v, line 9](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB1RD_0LC0LB_0RE0LD_1LB0RB_1RFHHH_0RA0RC.v#L9): `halted_halts:  Q * tape) : halted tm c -> halts tm c`

## Wiki and community tracker

- Tracker class: Skelet 1-like Class 1.
- Newer tracker: Our experiments suggest the outcome turns on chaotic digits.
- Tracker: simulated to: 1.0e17 steps
