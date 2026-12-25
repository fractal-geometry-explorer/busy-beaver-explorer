# What others know about 1RB0RC_1LC0RB_1LD0LD_1RA1LE_---0LF_1LB1LF

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 121): nonhalting. Files: `M_1RB0RC_1LC0RB_1LD0LD_1RA1LE_HHH0LF_1LB1LF.v`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RC_1LC0RB_1LD0LD_1RA1LE_HHH0LF_1LB1LF.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/NonHalt/M_1RB0RC_1LC0RB_1LD0LD_1RA1LE_HHH0LF_1LB1LF.lean) (main at `b4d84c3`): proof that it never halts.

### Their description

> ## Local Multi-Step Helpers & Budget-Indexed Safety Calculus (`safe`)

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/M_1RB0RC_1LC0RB_1LD0LD_1RA1LE_HHH0LF_1LB1LF.v, line 1](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB0RC_1LC0RB_1LD0LD_1RA1LE_HHH0LF_1LB1LF.v#L1): `hist_decide_spec:  hist_decide tm simT maxT maxS NG_n len1 len2 LRU_n = true -> ~DHTMFromTM.TM.halts' tm DHTMFromTM.TM.c0`
- [verify/M_1RB0RC_1LC0RB_1LD0LD_1RA1LE_HHH0LF_1LB1LF.v, line 49](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB0RC_1LC0RB_1LD0LD_1RA1LE_HHH0LF_1LB1LF.v#L49): `nonhalt:  ~halts tm c0`
- [verify/NG_v1.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/NG_v1.v): the same table started in another state.

## Wiki and community tracker

- Tracker class: Bouncer + Chaotic Edge.
- Tracker: simulated to: 9.1e12 steps
