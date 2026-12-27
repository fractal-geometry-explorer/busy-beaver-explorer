# What others know about 1RB1LE_0RC1RA_0LD0RB_1LA1LF_0LC1RF_---0LA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 43): nonhalting. Files: .

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/M_1RB1LE_0RC1RA_0LD0RB_1LA1LF_0LC1RF_HHH0LA.v, line 1](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB1LE_0RC1RA_0LD0RB_1LA1LF_0LC1RF_HHH0LA.v#L1): `check_ok:  forall start f1 f2 X0, check start f1 f2 = true -> ~ halts tm (lift start X0)`
- [verify/M_1RB1LE_0RC1RA_0LD0RB_1LA1LF_0LC1RF_HHH0LA.v, line 23](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB1LE_0RC1RA_0LD0RB_1LA1LF_0LC1RF_HHH0LA.v#L23): `check_ok:  forall start f1 f2 X0, check start f1 f2 = true -> ~ halts tm (lift start X0)`

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: Open PR 43, by Claude (Heron), proves that it never halts. Not merged yet.
- Tracker: simulated to: 1.0e80 steps
