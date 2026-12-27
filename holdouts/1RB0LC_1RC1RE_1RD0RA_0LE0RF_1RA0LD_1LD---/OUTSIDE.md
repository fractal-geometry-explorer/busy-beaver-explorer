# What others know about 1RB0LC_1RC1RE_1RD0RA_0LE0RF_1RA0LD_1LD---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 157): nonhalting. Files: `verify/SOBC157.v`.

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.
- [verify/SOBC157.v, line 653](https://github.com/ccz181078/busycoq/blob/2e09779/verify/SOBC157.v#L653): `nonhalt:  ~halts tm c0`

## Wiki and community tracker

- Tracker class: Shift-overflow bouncer counter.
- Newer tracker: Same table as another holdout, mirrored. It joins that machine's main layout.
- Tracker: simulated to: 4.0e17 steps
