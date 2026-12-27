# What others know about 1RB1RD_1RC1RB_1LD0RA_1RA0LE_1LF0LC_---1LE

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 76): halts. Files: `M_1RB1RD_1RC1RB_1LD0RA_1RA0LE_1LF0LC_HHH1LE.v`.

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/M_1RB1RD_1RC1RB_1LD0RA_1RA0LE_1LF0LC_HHH1LE.v, line 1](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB1RD_1RC1RB_1LD0RA_1RA0LE_1LF0LC_HHH1LE.v#L1): `act_halt:  forall q s f' b, act (T (q, s)) f' b = Halt -> halted T (semR (Bit s :: f') b q)`
- [verify/M_1RB1RD_1RC1RB_1LD0RA_1RA0LE_1LF0LC_HHH1LE.v, line 8](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB1RD_1RC1RB_1LD0RA_1RA0LE_1LF0LC_HHH1LE.v#L8): `act_halt:  forall q s f' b, act (T (q, s)) f' b = Halt -> halted T (semR (Bit s :: f') b q)`
- [verify/M_1RB1RD_1RC1RB_1LD0RA_1RA0LE_1LF0LC_HHH1LE.v, line 416](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB1RD_1RC1RB_1LD0RA_1RA0LE_1LF0LC_HHH1LE.v#L416): `semc_start:  semc start = c0`
- [verify/RWLAccHaltv7.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/RWLAccHaltv7.v): the same table started in another state.

## Other repositories

- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m113](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m113) (2 files name this machine)

## Wiki and community tracker

- Tracker class: Skelet 1-like Class 1.
- Tracker: simulated to: 1.0e17 steps
