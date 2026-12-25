# What others know about 1RB1LE_0LC1RE_---1LD_0RD1LA_0RF1RF_1RA0LB

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 75): halts. Files: `M_1RB1LE_0LC1RE_HHH1LD_0RD1LA_0RF1RF_1RA0LB.v`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LE_0LC1RE_HHH1LD_0RD1LA_0RF1RF_1RA0LB.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Halt/M_1RB1LE_0LC1RE_HHH1LD_0RD1LA_0RF1RF_1RA0LB.lean) (main at `b4d84c3`): proof that it halts.

### Their description

> ### Part 1: Concrete Phase `init [] ⊢* bs_4444` (Era 1 + Era-1 Wrap, 27,168,468 raw TM steps)

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v3.v, line 8739](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L8739): proved to halt together with `1RB1LF_0LC1RD_---1LA_0RE1RE_1RF0LB_1RB1LD`
- [verify/M_1RB1LE_0LC1RE_HHH1LD_0RD1LA_0RF1RF_1RA0LB.v, line 1](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB1LE_0LC1RE_HHH1LD_0RD1LA_0RF1RF_1RA0LB.v#L1): `frontH_HC:  HC Y -> halts tm ((fH *> Y) {{A}}> const 0)`
- [verify/M_1RB1LE_0LC1RE_HHH1LD_0RD1LA_0RF1RF_1RA0LB.v, line 30](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB1LE_0LC1RE_HHH1LD_0RD1LA_0RF1RF_1RA0LB.v#L30): `frontH_HC:  HC Y -> halts tm ((fH *> Y) {{A}}> const 0)`
- [verify/M_1RB1LE_0LC1RE_HHH1LD_0RD1LA_0RF1RF_1RA0LB.v, line 36](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB1LE_0LC1RE_HHH1LD_0RD1LA_0RF1RF_1RA0LB.v#L36): `frontH_HC:  HC Y -> halts tm ((fH *> Y) {{A}}> const 0)`
- [verify/RWLAccHaltv1.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/RWLAccHaltv1.v): the same table started in another state.

## Wiki and community tracker

- Tracker class: Shift-overflow structural counter.
- Tracker note: Possibly tetrational machine
- Newer tracker: Nested shift-overflow counters on 2-cell units with base-4 levels. The first overflow freezes the old tape.
- Tracker: simulated to: 1.0e17 steps
