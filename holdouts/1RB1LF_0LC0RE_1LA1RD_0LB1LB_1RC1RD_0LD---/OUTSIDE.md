# What others know about 1RB1LF_0LC0RE_1LA1RD_0LB1LB_1RC1RD_0LD---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 96): nonhalting. Files: `PR96_104Shared.v`.

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv.v, line 1018](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv.v#L1018): proved to halt together with `1RB1LF_0LC0RE_1LA1RD_0LB1LB_1RC0RE_0LD---`
- [verify/Eqv_v2.v, line 22580](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L22580): proved to halt together with `1RB1RE_1LC1RE_1RF1LD_0LE---_0LF1LF_0LB0RA`
- [verify/PR96_104Shared.v, line 5430](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR96_104Shared.v#L5430): `init:  c0 -[ tm ]->* relocate (encodeBase start)`

## Wiki and community tracker

- Tracker class: Unknown.
- Tracker note: Simulated to 9.41e160394 steps.
- Newer tracker: Close to a studied machine: laws on a stack of marker levels, with no closed invariant yet.
- Tracker: simulated to: 10.0e78 steps
