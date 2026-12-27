# What others know about 1RB1RC_0LC1RE_1RA0LD_1LB0RD_0RF---_0RA0RF

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 46): nonhalting. Files: .

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RC_0LC1RE_1RA0LD_1LB0RD_0RFHHH_0RA0RF.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/NonHalt/M_1RB1RC_0LC1RE_1RA0LD_1LB0RD_0RFHHH_0RA0RF.lean) (main at `b4d84c3`): proof that it never halts.

### Their description

> ## Blank-Tape Trajectory (861 Macro Steps) and `is_not_halt`

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 2500](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L2500): proved to halt together with `1LB0RA_0LC1RE_1RD0LA_1RB1RC_0RF---_0RD0RF`
- [verify/Eqv_v2.v, line 5480](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L5480): proved to halt together with `1RB0LD_1RC1RA_0LA1RE_1LC0RD_0RF---_0RB0RF`
- [verify/M_1RB1RC_0LC1RE_1RA0LD_1LB0RD_0RFHHH_0RA0RF.v, line 1](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB1RC_0LC1RE_1RA0LD_1LB0RD_0RFHHH_0RA0RF.v#L1): `nonhalt:  ~ halts tm c0`
- [verify/M_1RB1RC_0LC1RE_1RA0LD_1LB0RD_0RFHHH_0RA0RF.v, line 36](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB1RC_0LC1RE_1RA0LD_1LB0RD_0RFHHH_0RA0RF.v#L36): `nonhalt:  ~ halts tm c0`

## Wiki and community tracker

- Tracker class: Unknown.
- Tracker note: Code. Binary counting + bouncing
- Newer tracker: Open PR 46, by Claude (Heron), proves that it never halts. Not merged yet.
