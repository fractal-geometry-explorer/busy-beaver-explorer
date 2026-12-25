# What others know about 1RB0RD_1LC0LE_0RA0LB_1RC1RF_1LB1RD_0RC---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 113): nonhalting. Files: .

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RD_1LC0LE_0RA0LB_1RC1RF_1LB1RD_0RCHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/NonHalt/M_1RB0RD_1LC0LE_0RA0LB_1RC1RF_1LB1RD_0RCHHH.lean) (main at `b4d84c3`): proof that it never halts.

### Their description

> ## Pillar 3: Step-Indexed CPS Safety Contracts (`BoxCPS` & `top_safe`)

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 12060](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L12060): proved to halt together with `1LB1RE_1LC0LA_0RD0LB_1RB0RE_1RC1RF_0RC---`
- [verify/Eqv_v2.v, line 14800](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L14800): proved to halt together with `1RB1RF_0RC0LD_1RD0RA_1LB0LE_1LD1RA_0RB---`
- [verify/Eqv_v2.v, line 17900](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L17900): proved to halt together with `1LB0LE_0RC0LA_1RA0RD_1RB1RF_1LA1RD_0RB---`
- [verify/M_1RB0RD_1LC0LE_0RA0LB_1RC1RF_1LB1RD_0RCHHH.v, line 1](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB0RD_1LC0LE_0RA0LB_1RC1RF_1LB1RD_0RCHHH.v#L1): `nonhalt_of_forall_safe:  Q * tape) (Hinit : c0 -[ tm ]->+ c_start) (Hsafe : forall k, Safe k c_start) : ~ halts tm c0`
- [verify/M_1RB0RD_1LC0LE_0RA0LB_1RC1RF_1LB1RD_0RCHHH.v, line 9](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB0RD_1LC0LE_0RA0LB_1RC1RF_1LB1RD_0RCHHH.v#L9): `nonhalt_of_forall_safe:  Q * tape) (Hinit : c0 -[ tm ]->+ c_start) (Hsafe : forall k, Safe k c_start) : ~ halts tm c0`

## Wiki and community tracker

- Tracker class: Unknown.
- Newer tracker: Exact token law proved in Rocq. A simple bound on sizes is not inductive, and automaton-style closures have not finished.
- Tracker: simulated to: 2.8e34 steps
