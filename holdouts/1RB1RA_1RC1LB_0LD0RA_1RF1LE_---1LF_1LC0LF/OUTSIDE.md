# What others know about 1RB1RA_1RC1LB_0LD0RA_1RF1LE_---1LF_1LC0LF

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 50): nonhalting. Files: .

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RA_1RC1LB_0LD0RA_1RF1LE_HHH1LF_1LC0LF.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/NonHalt/M_1RB1RA_1RC1LB_0LD0RA_1RF1LE_HHH1LF_1LC0LF.lean) (main at `b4d84c3`): proof that it never halts.

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/M_1RB1RA_1RC1LB_0LD0RA_1RF1LE_HHH1LF_1LC0LF.v, line 1](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB1RA_1RC1LB_0LD0RA_1RF1LE_HHH1LF_1LC0LF.v#L1): `reflect_halts_in:  halts_in source c n -> halts_in target (reflect_tape f c) n`
- [verify/M_1RB1RA_1RC1LB_0LD0RA_1RF1LE_HHH1LF_1LC0LF.v, line 187](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB1RA_1RC1LB_0LD0RA_1RF1LE_HHH1LF_1LC0LF.v#L187): `reflect_halts_in:  halts_in source c n -> halts_in target (reflect_tape f c) n`

## Wiki and community tracker

- Tracker class: Counter Class 3.
- Tracker note: One of the machines with the least common transitions
- Newer tracker: Open PR 50, by Dahoas, proves that it never halts. Not merged yet.
- Tracker: simulated to: 1e230 steps
