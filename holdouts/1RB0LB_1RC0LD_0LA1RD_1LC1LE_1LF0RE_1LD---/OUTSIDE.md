# What others know about 1RB0LB_1RC0LD_0LA1RD_1LC1LE_1LF0RE_1LD---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 145): nonhalting. Files: `verify/PR143_145BEC.v`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LB_1RC0LD_0LA1RD_1LC1LE_1LF0RE_1LDHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LB_1RC0LD_0LA1RD_1LC1LE_1LF0RE_1LDHHH.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^3.3 steps (7 December snapshot, method not stated).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 3850](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L3850): proved to halt together with `1LB---_1LC1LF_0LD1RB_1RE0LE_1RC0LB_1LA0RF`
- [verify/Eqv_v2.v, line 9990](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L9990): proved to halt together with `1LB1LE_0LC1RA_1RD0LD_1RB0LA_1LF0RE_1LA---`
- [verify/PR143_145BEC.v, line 2002](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR143_145BEC.v#L2002): `checked_nonhalt:  cert145=true -> ~halts tm c0`

## Wiki and community tracker

- Tracker class: Unknown.
- Tracker note: Simulated to 2.177e14 steps.
- Newer tracker: Slightly edited tapes can halt.
- Tracker: simulated to: 2.2e14 steps
