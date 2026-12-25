# What others know about 1RB0RC_1RC---_1LD1RE_1LE0LD_1RA0LF_0RC0RB

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 55): nonhalting. Files: .

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RC_1RCHHH_1LD1RE_1LE0LD_1RA0LF_0RC0RB.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/NonHalt/M_1RB0RC_1RCHHH_1LD1RE_1LE0LD_1RA0LF_0RC0RB.lean) (main at `b4d84c3`): proof that it never halts.

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 10030](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L10030): proved to halt together with `1RB---_1LC1RD_1LD0LC_1RE0LF_1RA0RB_0RB0RA`
- [verify/M_1RB0RC_1RCHHH_1LD1RE_1LE0LD_1RA0LF_0RC0RB.v, line 1](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB0RC_1RCHHH_1LD1RE_1LE0LD_1RA0LF_0RC0RB.v#L1): `start:  c0 -->* CC s0`
- [verify/M_1RB0RC_1RCHHH_1LD1RE_1LE0LD_1RA0LF_0RC0RB.v, line 39](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB0RC_1RCHHH_1LD1RE_1LE0LD_1RA0LF_0RC0RB.v#L39): `start:  c0 -->* CC s0`

## Wiki and community tracker

- Tracker class: Quadratic Mess.
- Newer tracker: We have a reviewed Rocq proof that it never halts and plan to post it soon.
- Tracker: simulated to: 6.5e79 steps
