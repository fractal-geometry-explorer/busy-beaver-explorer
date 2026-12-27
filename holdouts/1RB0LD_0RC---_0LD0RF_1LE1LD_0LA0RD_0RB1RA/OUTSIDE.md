# What others know about 1RB0LD_0RC---_0LD0RF_1LE1LD_0LA0RD_0RB1RA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 54): nonhalting. Files: `PR54Anchor.v`.

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_Misc.v, line 7280](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_Misc.v#L7280): proved to halt together with `1LB0RE_0LC---_1RC0LD_0LB1LA_1RF1RE_0RA1RF`
- [verify/Eqv_v3.v, line 5031](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L5031): proved to halt together with `1LB0RD_0LC---_0RD0LF_1RE1RD_0RA1RE_0LB1LA`
- [verify/PR54Anchor.v, line 7096](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR54Anchor.v#L7096): `nonhalt:  ~halts tm c0`

## Wiki and community tracker

- Tracker class: Bell eats counter.
- Tracker note: Chaotic
- Newer tracker: Open PR 54, by Dahoas, proves that it never halts. Not merged yet.
