# What others know about 1RB0LC_1LC0RB_0LE0LD_1LC---_0RA1LF_1LA1LF

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 52): nonhalting. Files: .

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LC_1LC0RB_0LE0LD_1LCHHH_0RA1LF_1LA1LF.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/NonHalt/M_1RB0LC_1LC0RB_0LE0LD_1LCHHH_0RA1LF_1LA1LF.lean) (main at `b4d84c3`): proof that it never halts.

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_Misc.v, line 5357](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_Misc.v#L5357): proved to halt together with `1RB0LA_0RC0RF_0LD1RE_1LA0RB_1RD1RE_1RB---`
- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.
- [verify/M_1RB0LC_1LC0RB_0LE0LD_1LCHHH_0RA1LF_1LA1LF.v, line 1](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB0LC_1LC0RB_0LE0LD_1LCHHH_0RA1LF_1LA1LF.v#L1): `init_reaches_blk0:  c0 -->* decode_blk (M6_h11D, [L10; L1], [])`
- [verify/M_1RB0LC_1LC0RB_0LE0LD_1LCHHH_0RA1LF_1LA1LF.v, line 17](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB0LC_1LC0RB_0LE0LD_1LCHHH_0RA1LF_1LA1LF.v#L17): `init_reaches_blk0:  c0 -->* decode_blk (M6_h11D, [L10; L1], [])`

## Wiki and community tracker

- Tracker class: Bouncer + Chaotic Edge.
- Newer tracker: Open PR 52, by Dahoas, proves that it never halts. Not merged yet.
- Tracker: simulated to: 2.3e21 steps
