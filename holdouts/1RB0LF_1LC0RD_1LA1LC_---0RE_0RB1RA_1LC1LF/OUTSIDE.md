# What others know about 1RB0LF_1LC0RD_1LA1LC_---0RE_0RB1RA_1LC1LF

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 54): nonhalting. Files: `PR54Anchor.v`.

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_Misc.v, line 7414](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_Misc.v#L7414): proved to halt together with `1LB0RF_1RC0LD_1RA1RC_---0LE_0LB1LA_0RE1RF`
- [verify/Eqv_v3.v, line 7803](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L7803): proved to halt together with `1RB0LD_1LC0RE_1LA0RD_1LC1LD_---0RF_0RB1RA`
- [verify/PR54Anchor.v, line 7107](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR54Anchor.v#L7107): `nonhalt:  ~halts tm c0`

## Wiki and community tracker

- Tracker class: Bell eats counter.
- Newer tracker: Open PR 54, by Dahoas, proves that it never halts. Not merged yet.
- Tracker: simulated to: 1.2e16 steps
