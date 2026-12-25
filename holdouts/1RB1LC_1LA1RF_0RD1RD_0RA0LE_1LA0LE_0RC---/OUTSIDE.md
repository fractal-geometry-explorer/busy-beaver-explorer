# What others know about 1RB1LC_1LA1RF_0RD1RD_0RA0LE_1LA0LE_0RC---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 104): nonhalting. Files: `PR96_104Shared.v`.

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv.v, line 1378](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv.v#L1378): proved to halt together with `1RB1LF_1LC1RE_0RA0LD_1LA0LD_0RF---_0RC1RC`
- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.
- [verify/Eqv_v3.v, line 8451](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L8451): proved to halt together with `1RB0LC_1LA1RD_1LA1LE_0RE---_0RF1RF_0RA0LC`
- [verify/PR96_104Shared.v, line 11](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR96_104Shared.v#L11)

## Wiki and community tracker

- Tracker class: Unknown.
- Tracker note: Simulated to 1.03e73975 steps.
- Newer tracker: A nested marker counter with 3 registers. Sweep laws are exact and proved in Rocq.
- Tracker: simulated to: 2.0e79 steps
