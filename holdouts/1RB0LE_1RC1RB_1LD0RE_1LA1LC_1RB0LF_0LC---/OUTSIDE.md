# What others know about 1RB0LE_1RC1RB_1LD0RE_1LA1LC_1RB0LF_0LC---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 84): halts. Files: `PR84.v`.

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/ChaoticBell1Halt.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/ChaoticBell1Halt.v): the same table started in another state.
- [verify/Eqv_v2.v, line 17490](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L17490): proved to halt together with `1RB0LE_1RC1RB_1LD0RA_1LF1LC_0LC---_1RB0LA`
- [verify/PR84.v, line 11](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR84.v#L11): `evstep_halts:  bool} (c c' : Q * tape) : c -[ machine variant ]->* c' -> halts (machine variant) c' -> halts (machine variant) c`
- [verify/PR84.v, line 4530](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR84.v#L4530): `halt:  halts tm c0`

## Wiki and community tracker

- Tracker class: Chaotic Bell Class 1.
- Newer tracker: Chaotic Bell. The same table is proved to halt from another start.
- Tracker: simulated to: 1.9e13 steps
