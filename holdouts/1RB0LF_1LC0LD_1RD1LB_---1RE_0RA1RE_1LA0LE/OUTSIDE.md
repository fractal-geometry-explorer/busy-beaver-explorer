# What others know about 1RB0LF_1LC0LD_1RD1LB_---1RE_0RA1RE_1LA0LE

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 67): nonhalting. Files: .

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LF_1LC0LD_1RD1LB_HHH1RE_0RA1RE_1LA0LE.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/NonHalt/M_1RB0LF_1LC0LD_1RD1LB_HHH1RE_0RA1RE_1LA0LE.lean) (main at `b4d84c3`): proof that it never halts.

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v3.v, line 10233](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L10233): proved to halt together with `1RB0LF_1LC1LE_1RD1LB_0RA1RD_---1RF_1LA0LD`
- [verify/M_1RB0LF_1LC0LD_1RD1LB_HHH1RE_0RA1RE_1LA0LE.v, line 1](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB0LF_1LC0LD_1RD1LB_HHH1RE_0RA1RE_1LA0LE.v#L1): `init_to_E:  c0 -[ tm ]->+ E_cfg 0 4`
- [verify/M_1RB0LF_1LC0LD_1RD1LB_HHH1RE_0RA1RE_1LA0LE.v, line 11](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB0LF_1LC0LD_1RD1LB_HHH1RE_0RA1RE_1LA0LE.v#L11): `init_to_E:  c0 -[ tm ]->+ E_cfg 0 4`
- [verify/PR67Common.v, line 14](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR67Common.v#L14)

## Wiki and community tracker

- Tracker class: Quadratic Mess, listed as a cryptid.
- Newer tracker: Its halting reduces to a Collatz-like question.
