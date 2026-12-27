# What others know about 1RB0LF_1LC0LA_---1RD_1RF1RE_1LF1RD_1LB0RE

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 115): nonhalting. Files: `PR115_119Dispatch.v`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LF_1LC0LA_HHH1RD_1RF1RE_1LF1RD_1LB0RE.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/NonHalt/M_1RB0LF_1LC0LA_HHH1RD_1RF1RE_1LF1RD_1LB0RE.lean) (main at `b4d84c3`): proof that it never halts.

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/PR115_119Dispatch.v, line 6202](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR115_119Dispatch.v#L6202): `init_reaches_start_local:  c0 -[ tm ]->+ interpret (mkCfg581 BL0 [1; 0] [(0, false)])`

## Wiki and community tracker

- Tracker class: Bouncer + Chaotic Edge.
- Newer tracker: A regular bouncer with an irregular edge that does not repeat.
- Tracker: simulated to: 1.0e17 steps
