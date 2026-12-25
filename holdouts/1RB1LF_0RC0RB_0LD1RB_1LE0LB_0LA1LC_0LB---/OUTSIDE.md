# What others know about 1RB1LF_0RC0RB_0LD1RB_1LE0LB_0LA1LC_0LB---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 103): nonhalting. Files: .

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LF_0RC0RB_0LD1RB_1LE0LB_0LA1LC_0LBHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/NonHalt/M_1RB1LF_0RC0RB_0LD1RB_1LE0LB_0LA1LC_0LBHHH.lean) (main at `b4d84c3`): proof that it never halts.

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/M_1RB1LF_0RC0RB_0LD1RB_1LE0LB_0LA1LC_0LBHHH.v, line 1](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB1LF_0RC0RB_0LD1RB_1LE0LB_0LA1LC_0LBHHH.v#L1): `init_to_br1:  c0 -[ tm ]->+ evalCfg (br1, [], [])`
- [verify/M_1RB1LF_0RC0RB_0LD1RB_1LE0LB_0LA1LC_0LBHHH.v, line 14](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB1LF_0RC0RB_0LD1RB_1LE0LB_0LA1LC_0LBHHH.v#L14): `init_to_br1:  c0 -[ tm ]->+ evalCfg (br1, [], [])`

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: A doubling counter with defect words.
- Tracker: simulated to: 1.0e75 steps
