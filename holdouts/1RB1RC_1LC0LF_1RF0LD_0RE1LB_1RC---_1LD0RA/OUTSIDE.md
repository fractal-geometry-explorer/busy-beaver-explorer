# What others know about 1RB1RC_1LC0LF_1RF0LD_0RE1LB_1RC---_1LD0RA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 47): halts. Files: `PR47Shared.v`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RC_1LC0LF_1RF0LD_0RE1LB_1RCHHH_1LD0RA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Halt/M_1RB1RC_1LC0LF_1RF0LD_0RE1LB_1RCHHH_1LD0RA.lean) (main at `b4d84c3`): proof that it halts.

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.
- [verify/Eqv_v3.v, line 9135](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L9135): proved to halt together with `1LB0RD_1RC0RF_1LF0RD_0LE1RB_1LC---_1RD0LA`
- [verify/PR47Shared.v, line 2685](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR47Shared.v#L2685): `blank_entry:  c0 -[tm]->+ evalM C D B boot`

## Wiki and community tracker

- Tracker class: Bell-like.
- Newer tracker: Open PR 47, by Dahoas, proves that it halts. Not merged yet.
- Tracker: simulated to: 3.1e13 steps
