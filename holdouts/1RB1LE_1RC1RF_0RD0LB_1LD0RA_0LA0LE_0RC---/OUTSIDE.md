# What others know about 1RB1LE_1RC1RF_0RD0LB_1LD0RA_0LA0LE_0RC---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 114): nonhalting. Files: .

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LE_1RC1RF_0RD0LB_1LD0RA_0LA0LE_0RCHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/NonHalt/M_1RB1LE_1RC1RF_0RD0LB_1LD0RA_0LA0LE_0RCHHH.lean) (main at `b4d84c3`): proof that it never halts.

### Their description

> ## Soundness Proof

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/M_1RB1LE_1RC1RF_0RD0LB_1LD0RA_0LA0LE_0RCHHH.v, line 1](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB1LE_1RC1RF_0RD0LB_1LD0RA_0LA0LE_0RCHHH.v#L1): `nonhalt_of_forall_safe:  Q * tape) (Hinit : c0 -[ tm ]->+ c_start) (Hsafe : forall k, Safe k c_start) : ~ halts tm c0`
- [verify/M_1RB1LE_1RC1RF_0RD0LB_1LD0RA_0LA0LE_0RCHHH.v, line 9](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB1LE_1RC1RF_0RD0LB_1LD0RA_0LA0LE_0RCHHH.v#L9): `nonhalt_of_forall_safe:  Q * tape) (Hinit : c0 -[ tm ]->+ c_start) (Hsafe : forall k, Safe k c_start) : ~ halts tm c0`

## Wiki and community tracker

- Tracker class: Unknown.
- Newer tracker: Slightly edited tapes can halt.
- Tracker: simulated to: 2.8e13 steps
