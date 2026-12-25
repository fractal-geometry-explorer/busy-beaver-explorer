# What others know about 1RB0RB_0LC1RA_1RD1LC_1LA1LE_1LF0LD_---0LA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 64): halts. Files: `verify/PR64Counter.v`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RB_0LC1RA_1RD1LC_1LA1LE_1LF0LD_HHH0LA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Halt/M_1RB0RB_0LC1RA_1RD1LC_1LA1LE_1LF0LD_HHH0LA.lean) (main at `b4d84c3`): proof that it halts.

### Their description

> ## Layer 2c & Layer 3: Reflective Tower Step & Halting (`Step356` + `Reach356`)

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/PR64Counter.v, line 13](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR64Counter.v#L13): `D_halt:  halts tm (const 0 << 0 << 1 <{{D}} r)`

## Wiki and community tracker

- Tracker class: Shift-overflow bouncer counter.
- Newer tracker: A wide shift-overflow bouncer counter.
- Tracker: simulated to: 1.8e17 steps
