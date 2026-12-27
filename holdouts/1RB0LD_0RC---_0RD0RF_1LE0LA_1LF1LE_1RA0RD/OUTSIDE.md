# What others know about 1RB0LD_0RC---_0RD0RF_1LE0LA_1LF1LE_1RA0RD

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 55): nonhalting. Files: .

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 24250](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L24250): proved to halt together with `1LB1LA_1RC0RD_1RE0LD_1LA0LC_0RF---_0RD0RB`
- [verify/M_1RB0LD_0RCHHH_0RD0RF_1LE0LA_1LF1LE_1RA0RD.v, line 1](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB0LD_0RCHHH_0RD0RF_1LE0LA_1LF1LE_1RA0RD.v#L1): `nonhalt_from:  forall q p, chk1 (runp p true (q, [], [])) = true -> ~ halts tm (q;; tape0)`
- [verify/M_1RB0LD_0RCHHH_0RD0RF_1LE0LA_1LF1LE_1RA0RD.v, line 25](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB0LD_0RCHHH_0RD0RF_1LE0LA_1LF1LE_1RA0RD.v#L25): `nonhalt_from:  forall q p, chk1 (runp p true (q, [], [])) = true -> ~ halts tm (q;; tape0)`

## Wiki and community tracker

- Tracker class: Unknown.
- Newer tracker: We have a reviewed Rocq proof that it never halts and plan to post it soon.
- Tracker: simulated to: 3.0e17 steps
