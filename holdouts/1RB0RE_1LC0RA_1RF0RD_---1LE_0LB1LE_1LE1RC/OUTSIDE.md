# What others know about 1RB0RE_1LC0RA_1RF0RD_---1LE_0LB1LE_1LE1RC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 67): nonhalting. Files: .

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RE_1LC0RA_1RF0RD_HHH1LE_0LB1LE_1LE1RC.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/NonHalt/M_1RB0RE_1LC0RA_1RF0RD_HHH1LE_0LB1LE_1LE1RC.lean) (main at `b4d84c3`): proof that it never halts.

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 21270](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L21270): proved to halt together with `1LB1RD_0LC1LB_1LD0RF_1RA0RE_---1LB_1RC0RB`
- [verify/Eqv_v3.v, line 9243](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L9243): proved to halt together with `1RB0RE_1LC0RA_1RF1RD_---1LA_0LB1LE_1LE1RC`
- [verify/M_1RB0RE_1LC0RA_1RF0RD_HHH1LE_0LB1LE_1LE1RC.v, line 1](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB0RE_1LC0RA_1RF0RD_HHH1LE_0LB1LE_1LE1RC.v#L1): `init_reaches_start:  c0 -[ tm ]->+ encode start`
- [verify/M_1RB0RE_1LC0RA_1RF0RD_HHH1LE_0LB1LE_1LE1RC.v, line 13](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB0RE_1LC0RA_1RF0RD_HHH1LE_0LB1LE_1LE1RC.v#L13): `init_reaches_start:  c0 -[ tm ]->+ encode start`

## Wiki and community tracker

- Tracker class: Quadratic Mess, listed as a cryptid.
- Newer tracker: Its halting reduces to a Collatz-like question.
