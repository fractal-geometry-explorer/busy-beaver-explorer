# What others know about 1RB0RD_1RC1RB_1LD0LA_1LE0RA_0LF---_0LA0LC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 55): nonhalting. Files: `verify/M_1RB0LD_0RCHHH_0RD0RF_1LE0LA_1LF1LE_1RA0RD.v`.

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.
- [verify/M_1RB0LD_0RCHHH_0RD0RF_1LE0LA_1LF1LE_1RA0RD.v, line 2](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB0LD_0RCHHH_0RD0RF_1LE0LA_1LF1LE_1RA0RD.v#L2): `nonhalt_from:  forall q p, chk1 (runp p true (q, [], [])) = true -> ~ halts tm (q;; tape0)`
- [verify/M_1RB0LD_0RCHHH_0RD0RF_1LE0LA_1LF1LE_1RA0RD.v, line 1500](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB0LD_0RCHHH_0RD0RF_1LE0LA_1LF1LE_1RA0RD.v#L1500): `nonhalt:  ~ halts tm c0`

## Wiki and community tracker

- Tracker class: Unknown.
- Newer tracker: We have a reviewed Rocq proof that it never halts and plan to post it soon.
- Tracker: simulated to: 5.6e17 steps
