# What others know about 1RB0RA_0RC0LD_1LA1RF_1LE1LD_1LB1RE_---1RA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 50): nonhalting. Files: .

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RA_0RC0LD_1LA1RF_1LE1LD_1LB1RE_HHH1RA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/NonHalt/M_1RB0RA_0RC0LD_1LA1RF_1LE1LD_1LB1RE_HHH1RA.lean) (main at `b4d84c3`): proof that it never halts.

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/M_1RB0RA_0RC0LD_1LA1RF_1LE1LD_1LB1RE_HHH1RA.v, line 1](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB0RA_0RC0LD_1LA1RF_1LE1LD_1LB1RE_HHH1RA.v#L1): `reduce_evstep:  config} {n : nat} : c -->* d -> halts_in tm c n -> exists m, m <= n /\ halts_in tm d m`
- [verify/M_1RB0RA_0RC0LD_1LA1RF_1LE1LD_1LB1RE_HHH1RA.v, line 14](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB0RA_0RC0LD_1LA1RF_1LE1LD_1LB1RE_HHH1RA.v#L14): `reduce_evstep:  config} {n : nat} : c -->* d -> halts_in tm c n -> exists m, m <= n /\ halts_in tm d m`

## Wiki and community tracker

- Tracker class: Counter Class 3.
- Newer tracker: Open PR 50, by Dahoas, proves that it never halts. Not merged yet.
