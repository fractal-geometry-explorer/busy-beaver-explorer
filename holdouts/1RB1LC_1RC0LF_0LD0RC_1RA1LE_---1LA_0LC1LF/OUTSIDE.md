# What others know about 1RB1LC_1RC0LF_0LD0RC_1RA1LE_---1LA_0LC1LF

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 135): nonhalting. Files: `verify/SOC199.v`.

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/SOC199.v, line 20570](https://github.com/ccz181078/busycoq/blob/2e09779/verify/SOC199.v#L20570): `nonhalt:  ~halts tm c0`

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: Shift-overflow twins that are slow to simulate.
- Tracker: simulated to: 1e193 steps
