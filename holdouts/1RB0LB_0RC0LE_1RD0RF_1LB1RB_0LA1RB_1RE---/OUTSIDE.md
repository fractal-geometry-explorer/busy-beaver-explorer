# What others know about 1RB0LB_0RC0LE_1RD0RF_1LB1RB_0LA1RB_1RE---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 73): halts. Files: `PR72_73Check.v`, `PR72_73Visit.v`, `VisitLaw2.v`.

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v4.v, line 801](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v4.v#L801): proved to halt together with `1LB0RB_0LC0RE_1LD0LF_1RB1LB_0RA1LB_1LD---`
- [verify/PR72_73Check.v, line 20](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR72_73Check.v#L20): `halt:  halts tm c0`
- [verify/PR72_73Visit.v, line 12](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR72_73Visit.v#L12): `round_halt:  forall s, stops C (S1 >> S0 >> s) -> halts tm (left_edge s)`

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: Same record tape as the Beaver Math Olympiad problem 10 machines.
- Tracker: simulated to: 4.9e13 steps
