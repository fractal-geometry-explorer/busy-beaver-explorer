# What others know about 1RB0LB_0RC0LE_1RD0RF_1LB1RB_0LA0RE_1RE---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 72): halts. Files: `PR72_73Check.v`, `PR72_73Visit.v`, `VisitLaw2.v`.

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/PR72_73Check.v, line 11](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR72_73Check.v#L11): `halt:  halts tm c0`
- [verify/PR72_73Visit.v, line 9](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR72_73Visit.v#L9): `round_halt:  forall s, stops C (S1 >> S0 >> s) -> halts tm (left_edge s)`

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: Same record tape as the Beaver Math Olympiad problem 10 machines.
- Tracker: simulated to: 6.5e13 steps
