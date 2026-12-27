# What others know about 1RB0LA_1LC1RF_---1LD_1RE0LA_1RA0RB_1RE0RF

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 110): nonhalting. Files: .

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LA_1LC1RF_HHH1LD_1RE0LA_1RA0RB_1RE0RF.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/NonHalt/M_1RB0LA_1LC1RF_HHH1LD_1RE0LA_1RA0RB_1RE0RF.lean) (main at `b4d84c3`): proof that it never halts.

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.
- [verify/IndBECv1.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/IndBECv1.v): the same table started in another state.
- [verify/M_1RB0LA_1LC1RF_HHH1LD_1RE0LA_1RA0RB_1RE0RF.v, line 12](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB0LA_1LC1RF_HHH1LD_1RE0LA_1RA0RB_1RE0RF.v#L12): `init_reaches_era6:  c0 -[ tm ]->* hA 0inf (w1 ^^ 6 *> w0 *> wE *> 0inf)`

## Wiki and community tracker

- Tracker class: Bell eats counter.
- Newer tracker: A Bell that eats a binary counter, left over after the maintainer's proofs of this class.
- Tracker: simulated to: 1.5e16 steps
