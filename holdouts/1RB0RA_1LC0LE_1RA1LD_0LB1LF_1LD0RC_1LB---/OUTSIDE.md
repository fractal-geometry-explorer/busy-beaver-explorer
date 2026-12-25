# What others know about 1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 130): nonhalting. Files: `verify/PR130_138_NestedBouncer.v`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LBHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LBHHH.lean) (main at `b4d84c3`): reduction to two stacks of (word, repeat count) pairs.
- [PriorGuarded.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LBHHH/PriorGuarded.lean) (main at `b4d84c3`): reduction to two stacks of (word, repeat count) pairs.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer. Their stated simulation reach: 10^1,007 steps (7 December snapshot, method not stated).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/FARv1.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/FARv1.v): the same table started in another state.
- [verify/PR130_138_NestedBouncer.v, line 16](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR130_138_NestedBouncer.v#L16): `start:  c0 -->* cfg 2 (lv 0 72 (lv 12 26 R3))`

## Wiki and community tracker

- Tracker class: Bell-like.
- Newer tracker: One table, two starts. Token rules proved in Rocq. Marks on a periodic background act as a base-3 odometer. Invariant open.
- Tracker: simulated to: 5.1e79 steps
