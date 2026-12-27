# What others know about 1RB1LF_1RC1RB_1RD0RB_0LE0LF_---1LD_0LE1LA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 68): nonhalting. Files: .

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LF_1RC1RB_1RD0RB_0LE0LF_HHH1LD_0LE1LA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/NonHalt/M_1RB1LF_1RC1RB_1RD0RB_0LE0LF_HHH1LD_0LE1LA.lean) (main at `b4d84c3`): proof that it never halts.

### Their description

> ### 4. Structural Well-Formedness, Weights `W0`/`Wd`/`W_rv`, Shield `S_rv`, and Measures

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/M_1RB1LF_1RC1RB_1RD0RB_0LE0LF_HHH1LD_0LE1LA.v, line 1](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB1LF_1RC1RB_1RD0RB_0LE0LF_HHH1LD_0LE1LA.v#L1): `init_to_era0:  c0 -->* eraCfg ([S0; S1] *> 0inf)`
- [verify/M_1RB1LF_1RC1RB_1RD0RB_0LE0LF_HHH1LD_0LE1LA.v, line 11](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB1LF_1RC1RB_1RD0RB_0LE0LF_HHH1LD_0LE1LA.v#L11): `init_to_era0:  c0 -->* eraCfg ([S0; S1] *> 0inf)`

## Wiki and community tracker

- Tracker class: Chaotic Fractal Others.
- Newer tracker: Halting depends on avoiding its own orbit.
- Tracker: simulated to: 1.0e17 steps
