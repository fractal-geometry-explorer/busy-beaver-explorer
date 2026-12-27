# What others know about 1RB0RE_1LC1LF_1RA0LD_1LB1LA_1RB1RC_---0LA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 95): nonhalting. Files: `M_1RB0RE_1LC1LF_1RA0LD_1LB1LA_1RB1RC_HHH0LA.v`.

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 5910](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L5910): proved to halt together with `1RB0LD_1RC0RF_1LA1LE_1LC1LB_---0LB_1RC1RA`
- [verify/Eqv_v2.v, line 19440](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L19440): proved to halt together with `1RB1RC_1LC1LF_1RE0LD_1LB1LE_1RB0RA_---0LE`
- [verify/M_1RB0RE_1LC1LF_1RA0LD_1LB1LA_1RB1RC_HHH0LA.v, line 1](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB0RE_1LC1LF_1RA0LD_1LB1LA_1RB1RC_HHH0LA.v#L1): `enc0_add:  nat) (lb : side) : enc0 (m + n) lb = enc0 m (enc0 n lb)`
- [verify/M_1RB0RE_1LC1LF_1RA0LD_1LB1LA_1RB1RC_HHH0LA.v, line 8](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB0RE_1LC1LF_1RA0LD_1LB1LA_1RB1RC_HHH0LA.v#L8): `enc0_add:  nat) (lb : side) : enc0 (m + n) lb = enc0 m (enc0 n lb)`

## Wiki and community tracker

- Tracker class: Quadratic Mess.
- Newer tracker: Short lists of counters, with the main rules known. Slightly changed tapes do halt, so a proof has to use what the real run keeps.
- Tracker: simulated to: 3.4e77 steps
