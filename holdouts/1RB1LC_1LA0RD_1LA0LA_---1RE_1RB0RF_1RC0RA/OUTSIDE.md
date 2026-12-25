# What others know about 1RB1LC_1LA0RD_1LA0LA_---1RE_1RB0RF_1RC0RA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 90): nonhalting. Files: .

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 6770](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L6770): proved to halt together with `1RB0RC_1LC0LC_1RD1LB_1LC0RE_---1RF_1RD0RA`
- [verify/Eqv_v2.v, line 14590](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L14590): proved to halt together with `1RB0RF_1LC0RE_1RB1LD_1LC0LC_---1RA_1RD0RC`
- [verify/M_1RB1LC_1LA0RD_1LA0LA_HHH1RE_1RB0RF_1RC0RA.v, line 1](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB1LC_1LA0RD_1LA0LA_HHH1RE_1RB0RF_1RC0RA.v#L1): `entry_step_init:  c0 -[ tm ]->* encCfg (const S0) false (LB1 0 LNil) RNil`
- [verify/M_1RB1LC_1LA0RD_1LA0LA_HHH1RE_1RB0RF_1RC0RA.v, line 7](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB1LC_1LA0RD_1LA0LA_HHH1RE_1RB0RF_1RC0RA.v#L7): `entry_step_init:  c0 -[ tm ]->* encCfg (const S0) false (LB1 0 LNil) RNil`

## Wiki and community tracker

- Tracker class: Unknown.
- Newer tracker: A queue the machine writes itself. Redrawn counts often halt.
- Tracker: simulated to: 1.0e21 steps
