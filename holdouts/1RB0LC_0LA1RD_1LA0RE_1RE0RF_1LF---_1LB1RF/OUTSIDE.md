# What others know about 1RB0LC_0LA1RD_1LA0RE_1RE0RF_1LF---_1LB1RF

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 112): nonhalting. Files: `M_1RB0LC_0LA1RD_1LA0RE_1RE0RF_1LFHHH_1LB1RF.v`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LC_0LA1RD_1LA0RE_1RE0RF_1LFHHH_1LB1RF.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/NonHalt/M_1RB0LC_0LA1RD_1LA0RE_1RE0RF_1LFHHH_1LB1RF.lean) (main at `b4d84c3`): proof that it never halts.

### Their description

> ## Step-indexed safety (exact non-halting without halting-or-termination measures)

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 8040](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L8040): proved to halt together with `1LB0RE_1RC0LA_0LB1RD_1RE0RF_1LF---_1LC1RF`
- [verify/M_1RB0LC_0LA1RD_1LA0RE_1RE0RF_1LFHHH_1LB1RF.v, line 7](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB0LC_0LA1RD_1LA0RE_1RE0RF_1LFHHH_1LB1RF.v#L7): `nonhalt:  ~halts tm c0`

## Wiki and community tracker

- Tracker class: Spaghetti.
- Newer tracker: Chaotic, with no passive part. Variants that keep run lengths mod 12 do halt.
- Tracker: simulated to: 1.5e14 steps
