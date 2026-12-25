# What others know about 1RB1LC_0RC0RB_1LD0LA_1LE---_1LF1RA_1LA1LC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 58): nonhalting. Files: `PR58Part1.v`, `ShiftOverflowCounter_F1C.v`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LC_0RC0RB_1LD0LA_1LEHHH_1LF1RA_1LA1LC.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/NonHalt/M_1RB1LC_0RC0RB_1LD0LA_1LEHHH_1LF1RA_1LA1LC.lean) (main at `b4d84c3`): proof that it never halts.

### Their description

> ## Bounded Execution, Congruence & Binary Counter Helpers

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v3.v, line 3123](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L3123): proved to halt together with `1LB1RC_0LC0LB_1RD0RA_1RE---_1RF0RA_1RA1RC`
- [verify/PR58Part1.v, line 40](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR58Part1.v#L40)
- [verify/PR58Part1.v, line 208](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR58Part1.v#L208)
- [verify/PR58Part1.v, line 328](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR58Part1.v#L328)
- [verify/PR58Part1.v, line 506](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR58Part1.v#L506)
- [verify/PR58Part1.v, line 736](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR58Part1.v#L736)
- [verify/ShiftOverflowCounter_F1C.v, line 1103](https://github.com/ccz181078/busycoq/blob/2e09779/verify/ShiftOverflowCounter_F1C.v#L1103): `mirrored_nonhalt:  ~halts mtm c0`
- [verify/ShiftOverflowCounter_F1C.v, line 1143](https://github.com/ccz181078/busycoq/blob/2e09779/verify/ShiftOverflowCounter_F1C.v#L1143): `nonhalt:  ~halts tm c0`
- [verify/ShiftOverflowCounter_F1C.v, line 1148](https://github.com/ccz181078/busycoq/blob/2e09779/verify/ShiftOverflowCounter_F1C.v#L1148)

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Tracker note: SOCSSv5.v (March 2026)
- Newer tracker: Someone reported a proof. We have not verified it.
