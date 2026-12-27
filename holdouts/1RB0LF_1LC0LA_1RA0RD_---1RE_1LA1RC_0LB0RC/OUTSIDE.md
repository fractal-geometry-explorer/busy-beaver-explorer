# What others know about 1RB0LF_1LC0LA_1RA0RD_---1RE_1LA1RC_0LB0RC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 69): nonhalting. Files: `PR69Shared.v`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LF_1LC0LA_1RA0RD_HHH1RE_1LA1RC_0LB0RC.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/NonHalt/M_1RB0LF_1LC0LA_1RA0RD_HHH1RE_1LA1RC_0LB0RC.lean) (main at `b4d84c3`): proof that it never halts.

### Their description

> ### Purely Nonnegative Symbolic Interpreter & Unconditional Soundness

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.
- [verify/PR69Shared.v, line 9](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR69Shared.v#L9): `template_nonhalt:  forallb (ok tm C TP 147) TP = true -> mem TP t = true -> Nat.leb 147 (k + j) = true -> ~ halts tm (D C (k, j) t)`

## Wiki and community tracker

- Tracker class: Bell-like.
- Newer tracker: Labelled Bell-like, but no clear Bell events up to 3e8 steps. No rule found at 1e9.
- Tracker: simulated to: 3.5e79 steps
