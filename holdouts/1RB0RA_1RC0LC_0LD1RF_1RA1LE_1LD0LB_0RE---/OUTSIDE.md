# What others know about 1RB0RA_1RC0LC_0LD1RF_1RA1LE_1LD0LB_0RE---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 48): nonhalting. Files: .

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RA_1RC0LC_0LD1RF_1RA1LE_1LD0LB_0REHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/NonHalt/M_1RB0RA_1RC0LC_0LD1RF_1RA1LE_1LD0LB_0REHHH.lean) (main at `b4d84c3`): proof that it never halts.

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/M_1RB0RA_1RC0LC_0LD1RF_1RA1LE_1LD0LB_0REHHH.v, line 1](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB0RA_1RC0LC_0LD1RF_1RA1LE_1LD0LB_0REHHH.v#L1): `init_to_u0:  c0 -->* zCf (zTs u_0 0inf%sym)`
- [verify/M_1RB0RA_1RC0LC_0LD1RF_1RA1LE_1LD0LB_0REHHH.v, line 17](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB0RA_1RC0LC_0LD1RF_1RA1LE_1LD0LB_0REHHH.v#L17): `init_to_u0:  c0 -->* zCf (zTs u_0 0inf%sym)`

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: Open PR 48, by Dahoas, proves that it never halts. Not merged yet.
- Tracker: simulated to: 1.0e76 steps
