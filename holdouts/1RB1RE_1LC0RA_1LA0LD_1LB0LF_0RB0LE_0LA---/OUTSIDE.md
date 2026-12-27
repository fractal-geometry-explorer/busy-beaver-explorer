# What others know about 1RB1RE_1LC0RA_1LA0LD_1LB0LF_0RB0LE_0LA---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 80): nonhalting. Files: `PR80Closure.v`, `PR80Core.v`, `PR80EntryBlocks.v`, `PR80MiddleBlocks.v`, `PR80Search.v`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RE_1LC0RA_1LA0LD_1LB0LF_0RB0LE_0LAHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/NonHalt/M_1RB1RE_1LC0RA_1LA0LD_1LB0LF_0RB0LE_0LAHHH.lean) (main at `b4d84c3`): proof that it never halts.

### Their description

> #### Top-Level Symbolic Dispatcher (`symStep`) & Binary-Doubling Runner (`symRunBits`)

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/PR80Closure.v, line 1](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR80Closure.v#L1)
- [verify/PR80Core.v, line 1](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR80Core.v#L1)
- [verify/PR80Core.v, line 13](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR80Core.v#L13)
- [verify/PR80EntryBlocks.v, line 1](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR80EntryBlocks.v#L1)
- [verify/PR80MiddleBlocks.v, line 1](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR80MiddleBlocks.v#L1)
- [verify/PR80Search.v, line 138](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR80Search.v#L138): `nonhalt:  ~ halts tm c0`

## Wiki and community tracker

- Tracker class: Quadratic Mess.
- Newer tracker: One table, two starts. Gap and word laws proved in Rocq. Word patterns alone look insufficient, because tapes with short tails halt, so an invariant seems to need a linear bound.
- Tracker: simulated to: 1.6e79 steps
