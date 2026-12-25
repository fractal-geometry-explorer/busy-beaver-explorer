# What others know about 1RB0RA_1RC0RD_1RD0LC_1LE1RA_---1LF_1RB0LC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 110): nonhalting. Files: .

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RA_1RC0RD_1RD0LC_1LE1RA_HHH1LF_1RB0LC.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/NonHalt/M_1RB0RA_1RC0RD_1RD0LC_1LE1RA_HHH1LF_1RB0LC.lean) (main at `b4d84c3`): proof that it never halts.

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 18270](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L18270): proved to halt together with `1RB0LC_1RC0RD_1RD0LC_1LE1RF_---1LA_1RB0RF`
- [verify/IndBECv1.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/IndBECv1.v): the same table started in another state.
- [verify/M_1RB0RA_1RC0RD_1RD0LC_1LE1RA_HHH1LF_1RB0LC.v, line 14](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB0RA_1RC0RD_1RD0LC_1LE1RA_HHH1LF_1RB0LC.v#L14): `init_reaches_era18:  c0 -[ tm ]->* (0inf <{{C}} (w1 ^^ 18 *> w0 *> wE *> w2 *> 0inf))`

## Wiki and community tracker

- Tracker class: Bell eats counter.
- Newer tracker: A Bell that eats a binary counter, left over after the maintainer's proofs of this class.
- Tracker: simulated to: 1.5e16 steps
