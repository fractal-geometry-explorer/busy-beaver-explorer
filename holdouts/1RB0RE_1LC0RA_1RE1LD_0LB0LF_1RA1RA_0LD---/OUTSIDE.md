# What others know about 1RB0RE_1LC0RA_1RE1LD_0LB0LF_1RA1RA_0LD---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 86): nonhalting. Files: .

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/M_1RB0RE_1LC0RA_1RE1LD_0LB0LF_1RA1RA_0LDHHH.v, line 1](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB0RE_1LC0RA_1RE1LD_0LB0LF_1RA1RA_0LDHHH.v#L1): `init_reaches_cyc:  exists restL0 : Stream sym, c0 -->* encode restL0 cycStart`
- [verify/M_1RB0RE_1LC0RA_1RE1LD_0LB0LF_1RA1RA_0LDHHH.v, line 11](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB0RE_1LC0RA_1RE1LD_0LB0LF_1RA1RA_0LDHHH.v#L11): `init_reaches_cyc:  exists restL0 : Stream sym, c0 -->* encode restL0 cycStart`

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: Looks like a binary shift-overflow counter. No exact rule found by 3e8 steps.
- Tracker: simulated to: 1e131 steps
