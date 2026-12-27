# What others know about 1RB0LA_0LC0RD_0RE1LA_0RC1LB_1LE0LF_1RD---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 144): halts. Files: `verify/PR144Loop4Mono.v`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LA_0LC0RD_0RE1LA_0RC1LB_1LE0LF_1RDHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LA_0LC0RD_0RE1LA_0RC1LB_1LE0LF_1RDHHH.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^5.6 steps (7 December snapshot, method not stated).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/PR144Loop4Mono.v, line 467](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR144Loop4Mono.v#L467): `halts_evstep:  forall c c', halts tm c' -> c -[ tm ]->* c' -> halts tm c`
- [verify/RWLAccHaltv9.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/RWLAccHaltv9.v): the same table started in another state.

## Wiki and community tracker

- Tracker class: Monotone list.
- Newer tracker: A monotone list whose frozen region is a non-regular counter.
- Tracker: simulated to: 2.6e16 steps
