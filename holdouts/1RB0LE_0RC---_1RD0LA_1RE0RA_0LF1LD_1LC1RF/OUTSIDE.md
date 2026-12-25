# What others know about 1RB0LE_0RC---_1RD0LA_1RE0RA_0LF1LD_1LC1RF

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 45): halts. Files: .

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LE_0RCHHH_1RD0LA_1RE0RA_0LF1LD_1LC1RF.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Halt/M_1RB0LE_0RCHHH_1RD0LA_1RE0RA_0LF1LD_1LC1RF.lean) (main at `b4d84c3`): proof that it halts.

### Their description

> ## Signals, Shift Rules for `W`, and Direct 1/2-Pass Tile Checkers

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/M_1RB0LE_0RCHHH_1RD0LA_1RE0RA_0LF1LD_1LC1RF.v, line 1](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB0LE_0RCHHH_1RD0LA_1RE0RA_0LF1LD_1LC1RF.v#L1): `classify_halt:  classify x = RHalt -> forall l0 r0, halted tm (BC.to_config x l0 r0)`
- [verify/M_1RB0LE_0RCHHH_1RD0LA_1RE0RA_0LF1LD_1LC1RF.v, line 38](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB0LE_0RCHHH_1RD0LA_1RE0RA_0LF1LD_1LC1RF.v#L38): `classify_halt:  classify x = RHalt -> forall l0 r0, halted tm (BC.to_config x l0 r0)`
- [verify/RWLAccHaltv3.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/RWLAccHaltv3.v): the same table started in another state.
- [verify/RWLAccHaltv9.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/RWLAccHaltv9.v): the same table started in another state.

## Wiki and community tracker

- Tracker class: Skelet 1-like Class 1.
- Newer tracker: Open PR 45, by Claude (Heron), proves that it halts. Not merged yet.
- Tracker: simulated to: 1.8e17 steps
