# What others know about 1RB0RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_0RD---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 80): nonhalting. Files: `PR80Search.v`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_0RDHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/NonHalt/M_1RB0RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_0RDHHH.lean) (main at `b4d84c3`): proof that it never halts.

### Their description

> 1RB0RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_0RD---
> (E1 mirror sibling of 797:`1RB1RE_1LC0RA_1LA0LD_1LB0LF_0RB0LE_0LA---` `1RB1RE_1LC0RA_1LA0LD_1LB0LF_0RB0LE_0LA---`).
>
> Stage-1 pure-kernel non-halting proof via mirror-isomorphism transport (`isoCfg`: state swap
> `A ↔ D` + tape reversal `L ↔ R`) to the E1 sibling `tm239`, combined with the symbolic
> 4-stage closed attractor (`InvM m z c k`: `k ≤ 5 ∧ 1 ≤ z ∧ 33 ≤ m ∧ 9 * m ≤ c ∧ 2100 ≤ c`),
> entered from blank tape at symbolic macro step `t = 2638` (`m = 91, z = 1, c = 2200, k = 2`).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/PR80Search.v, line 151](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR80Search.v#L151): `nonhalt:  ~ halts tm c0`

## Wiki and community tracker

- Tracker class: Quadratic Mess.
- Newer tracker: One table, two starts. Gap and word laws proved in Rocq. Word patterns alone look insufficient, because tapes with short tails halt, so an invariant seems to need a linear bound.
- Tracker: simulated to: 9.2e79 steps
