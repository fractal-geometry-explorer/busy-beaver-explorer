# What others know about 1RB0LE_1RC1RB_1LD0RA_1LA1LC_0LC1LF_0RA---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 84): halts. Files: `PR84.v`.

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v3.v, line 5553](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L5553): proved to halt together with `1LB0RE_1LC1LB_1RD0LA_1RA1RC_0RC0RF_0RC---`
- [verify/Eqv_v3.v, line 11853](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L11853): proved to halt together with `1LB0RE_1LC1LB_1RD0LA_1RA1RC_0RC1RF_1LD---`
- [verify/PR84.v, line 12](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR84.v#L12): `evstep_halts:  bool} (c c' : Q * tape) : c -[ machine variant ]->* c' -> halts (machine variant) c' -> halts (machine variant) c`
- [verify/PR84.v, line 4524](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR84.v#L4524): `halt:  halts tm c0`

## Wiki and community tracker

- Tracker class: Chaotic Bell Class 1.
- Newer tracker: Several tables share one chaotic Bell orbit. The interior is chaotic.
- Tracker: simulated to: 1.4e13 steps
