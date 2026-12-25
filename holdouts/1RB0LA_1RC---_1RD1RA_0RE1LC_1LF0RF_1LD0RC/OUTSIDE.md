# What others know about 1RB0LA_1RC---_1RD1RA_0RE1LC_1LF0RF_1LD0RC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 143): nonhalting. Files: `verify/PR143_145BEC.v`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LA_1RCHHH_1RD1RA_0RE1LC_1LF0RF_1LD0RC.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LA_1RCHHH_1RD1RA_0RE1LC_1LF0RF_1LD0RC.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^3.1 steps (7 December snapshot, method not stated).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.
- [verify/PR143_145BEC.v, line 2018](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR143_145BEC.v#L2018): `checked_nonhalt:  found 425000000 (start false)=true -> ~halts tm c0`

## Wiki and community tracker

- Tracker class: Unknown.
- Tracker note: Simulated to 2.264e14 steps.
- Newer tracker: Grows very slowly or stalls.
- Tracker: simulated to: 2.4e14 steps
