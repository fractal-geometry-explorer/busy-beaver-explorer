# What others know about 1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 159): halts. Files: `verify/Return436.v`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LF_0RC0RB_1LC1LD_1RE0RD_HHH0RA_1LA0LF.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LF_0RC0RB_1LC1LD_1RE0RD_HHH0RA_1LA0LF.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^43.2 steps (7 December snapshot, method not stated).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Return436.v, line 8](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Return436.v#L8): `boot_ok:  reaches c0 (enter blank (tape_of seed))`

## Wiki and community tracker

- Tracker class: Unknown.
- Newer tracker: One table: the second is the first mirrored and started in B. Digit rules and a reduction of the halt are proved in Rocq. A list in the real format does halt on the plain table, and the second machine misses the fatal chain by one digit near event 1e10. Long runs are chasing a real halt.
- Tracker: simulated to: 5.2e22 steps
