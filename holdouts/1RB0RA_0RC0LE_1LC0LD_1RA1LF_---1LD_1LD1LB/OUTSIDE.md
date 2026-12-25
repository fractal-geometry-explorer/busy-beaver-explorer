# What others know about 1RB0RA_0RC0LE_1LC0LD_1RA1LF_---1LD_1LD1LB

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 94): halts. Files: `M_1RB0RA_0RC0LE_1LC0LD_1RA1LF_HHH1LD_1LD1LB.v`.

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/M_1RB0RA_0RC0LE_1LC0LD_1RA1LF_HHH1LD_1LD1LB.v, line 1](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB0RA_0RC0LE_1LC0LD_1RA1LF_HHH1LD_1LD1LB.v#L1): `evstep_to_halts:  Q * tape} (hev : c -[ tm ]->* ch) (hh : halted tm ch) : halts tm c`
- [verify/M_1RB0RA_0RC0LE_1LC0LD_1RA1LF_HHH1LD_1LD1LB.v, line 8](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB0RA_0RC0LE_1LC0LD_1RA1LF_HHH1LD_1LD1LB.v#L8): `evstep_to_halts:  Q * tape} (hev : c -[ tm ]->* ch) (hh : halted tm ch) : halts tm c`

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: Looks like a binary shift-overflow counter. No exact rule found by 3e8 steps.
- Tracker: simulated to: 3.8e14 steps
