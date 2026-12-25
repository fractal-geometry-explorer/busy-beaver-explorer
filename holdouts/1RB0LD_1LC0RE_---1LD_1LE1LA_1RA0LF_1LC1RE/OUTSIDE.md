# What others know about 1RB0LD_1LC0RE_---1LD_1LE1LA_1RA0LF_1LC1RE

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 123): nonhalting. Files: `M_1RB0LD_1LC0RE_HHH1LD_1LE1LA_1RA0LF_1LC1RE.v`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LD_1LC0RE_HHH1LD_1LE1LA_1RA0LF_1LC1RE.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/NonHalt/M_1RB0LD_1LC0RE_HHH1LD_1LE1LA_1RA0LF_1LC1RE.lean) (main at `b4d84c3`): proof that it never halts.

### Their description

> ### Reflected Symbolic Verifier over the 132-Checkpoint Period-87 CPS Graph

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/FARv1.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/FARv1.v): the same table started in another state.
- [verify/M_1RB0LD_1LC0RE_HHH1LD_1LE1LA_1RA0LF_1LC1RE.v, line 10](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB0LD_1LC0RE_HHH1LD_1LE1LA_1RA0LF_1LC1RE.v#L10): `nonhalt:  ~halts tm c0`
- [verify/M_1RB0LD_1LC0RE_HHH1LD_1LE1LA_1RA0LF_1LC1RE.v, line 11](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB0LD_1LC0RE_HHH1LD_1LE1LA_1RA0LF_1LC1RE.v#L11): `nonhalt:  ~halts tm c0`
- [verify/NG_v1.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/NG_v1.v): the same table started in another state.

## Wiki and community tracker

- Tracker class: Spaghetti.
- Newer tracker: Tangled, chaotic tape. No structure that helps a proof yet.
- Tracker: simulated to: 5.4e12 steps
