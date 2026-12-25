# What others know about 1RB0RD_1RC0LF_1LA0LB_---1RE_1LB1RA_0LC0RA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 70): nonhalting. Files: `PR70Mapped.v`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RD_1RC0LF_1LA0LB_HHH1RE_1LB1RA_0LC0RA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/NonHalt/M_1RB0RD_1RC0LF_1LA0LB_HHH1RE_1LB1RA_0LC0RA.lean) (main at `b4d84c3`): proof that it never halts.

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 700](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L700): proved to halt together with `1LB1RE_1RC0LD_1LE0LB_0LC0RE_1RB0RF_---1RA`
- [verify/Eqv_v2.v, line 3690](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L3690): proved to halt together with `1LB0LC_1RC0RE_1RA0LD_0LA0RB_---1RF_1LC1RB`
- [verify/PR70Mapped.v, line 10](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR70Mapped.v#L10): `map_halts:  halts tm c -> halts PR69Shared.tm (config c)`

## Wiki and community tracker

- Tracker class: Bell-like.
- Newer tracker: Labelled Bell-like, but no clear Bell events up to 3e8 steps. No rule found at 1e9.
- Tracker: simulated to: 1.0e79 steps
