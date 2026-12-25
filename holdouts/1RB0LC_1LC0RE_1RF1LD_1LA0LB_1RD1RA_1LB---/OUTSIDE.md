# What others know about 1RB0LC_1LC0RE_1RF1LD_1LA0LB_1RD1RA_1LB---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 47): halts. Files: `PR47Shared.v`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LC_1LC0RE_1RF1LD_1LA0LB_1RD1RA_1LBHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Halt/M_1RB0LC_1LC0RE_1RF1LD_1LA0LB_1RD1RA_1LBHHH.lean) (main at `b4d84c3`): proof that it halts.

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 15640](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L15640): proved to halt together with `1LB0LC_1RC0LE_1LE0RD_1RA1RB_1RF1LA_1LC---`
- [verify/Eqv_v3.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v): the same table started in another state.
- [verify/PR47Shared.v, line 2668](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR47Shared.v#L2668): `blank_entry:  c0 -[tm]->+ evalM A C D boot`

## Wiki and community tracker

- Tracker class: Bell-like.
- Newer tracker: Open PR 47, by Dahoas, proves that it halts. Not merged yet.
- Tracker: simulated to: 3.5e13 steps
