# What others know about 1RB1LE_1RC0RB_1LD1RC_1LA1LE_1LF0LA_1LC---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 57): nonhalting. Files: .

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LE_1RC0RB_1LD1RC_1LA1LE_1LF0LA_1LCHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/NonHalt/M_1RB1LE_1RC0RB_1LD1RC_1LA1LE_1LF0LA_1LCHHH.lean) (main at `b4d84c3`): proof that it never halts.

### Their description

> ## Odd-Round Inductive Steps and Full Invariant Step

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/M_1RB1LE_1RC0RB_1LD1RC_1LA1LE_1LF0LA_1LCHHH.v, line 1](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB1LE_1RC0RB_1LD1RC_1LA1LE_1LF0LA_1LCHHH.v#L1)
- [verify/M_1RB1LE_1RC0RB_1LD1RC_1LA1LE_1LF0LA_1LCHHH.v, line 41](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB1LE_1RC0RB_1LD1RC_1LA1LE_1LF0LA_1LCHHH.v#L41)

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: Two binary counters, proved in Rocq: left +1, right +2 per tick. A halt needs a coincidence at an overflow. It does not repeat, so it needs an invariant, which is open.
- Tracker: simulated to: 1e359 steps
