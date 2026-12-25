# What others know about 1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 157): nonhalting. Files: `verify/SOBC157.v`.

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 16130](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L16130): proved to halt together with `1LB1LD_1LC0LF_0RD0LE_1LF0RC_1RC---_1LA0RB`
- [verify/SOBC157.v, line 8](https://github.com/ccz181078/busycoq/blob/2e09779/verify/SOBC157.v#L8): `safe:  0<a -> Fit b a -> ~halts tm (X 0inf a b)`

## Wiki and community tracker

- Tracker class: Shift-overflow bouncer counter.
- Newer tracker: An exact recursive law (x,y,c) to (x+2^y, y+1, c-1). The rebuild is a finite rewriting system.
- Tracker: simulated to: 1.0e17 steps
