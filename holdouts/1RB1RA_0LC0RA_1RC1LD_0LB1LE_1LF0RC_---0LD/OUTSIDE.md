# What others know about 1RB1RA_0LC0RA_1RC1LD_0LB1LE_1LF0RC_---0LD

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 44): nonhalting. Files: .

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RA_0LC0RA_1RC1LD_0LB1LE_1LF0RC_HHH0LD.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/NonHalt/M_1RB1RA_0LC0RA_1RC1LD_0LB1LE_1LF0RC_HHH0LD.lean) (main at `b4d84c3`): proof that it never halts.

### Their description

> ### Pure-`ℕ` 3-Variable Affine Forms (`Aff3`), Halfspaces, and Farkas Witnesses

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v3.v, line 9621](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L9621): proved to halt together with `1RB1RA_0LC0RA_1RC1LD_0LB1LE_1LF0LB_---0LD`
- [verify/M_1RB1RA_0LC0RA_1RC1LD_0LB1LE_1LF0RC_HHH0LD.v, line 6](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB1RA_0LC0RA_1RC1LD_0LB1LE_1LF0RC_HHH0LD.v#L6): `init:  c0 -[tm]->* (0inf <{{D}} fA 160 46 0inf)`
- [verify/M_1RB1RA_0LC0RA_1RC1LD_0LB1LE_1LF0RC_HHH0LD.v, line 18](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB1RA_0LC0RA_1RC1LD_0LB1LE_1LF0RC_HHH0LD.v#L18): `init:  c0 -[tm]->* (0inf <{{D}} fA 160 46 0inf)`

## Wiki and community tracker

- Tracker class: Bell-like.
- Newer tracker: Open PR 44, by Claude (Heron), proves that it never halts. Not merged yet.
- Tracker: simulated to: 1.4e79 steps
