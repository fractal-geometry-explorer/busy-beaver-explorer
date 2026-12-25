# What others know about 1RB0LF_1LC0RE_0LD1LC_1LA---_0RB1RA_1LC1LF

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 54): nonhalting. Files: `PR54Anchor.v`.

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v3.v, line 5463](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L5463): proved to halt together with `1LB0RD_1RC0LF_0RE0LD_1RC1RD_1RA---_0LB1LA`
- [verify/PR54Anchor.v, line 7129](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR54Anchor.v#L7129): `nonhalt:  ~halts tm c0`

## Wiki and community tracker

- Tracker class: Bell eats counter.
- Newer tracker: Open PR 54, by Dahoas, proves that it never halts. Not merged yet.
- Tracker: simulated to: 1.7e16 steps
