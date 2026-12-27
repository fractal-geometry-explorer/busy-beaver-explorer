# smtinv on the 45 Lean counter maps (23 December 2026)

Companion table of [`smt-invariants.md`](smt-invariants.md). Z3 5.5.0, 45 s per question, 300 states of each
orbit as samples. "export ok" means the program built from the Lean definition reproduces the first 300 states of
the map's own run. A bad case is one branch of the map that halts, is stuck or is not covered; "excluded" means
the best inductive invariant found contains no state of that branch. Raw results (one JSON per map, with the
invariant): project files `smtinv-batch/out/`. Follow-up, walking back from the cases that are left:
[`smt-backward-walk.md`](smt-backward-walk.md) (nothing closes).

| machine | Lean map | export | halting question | domain lemma (halts go to a sink) |
|---|---|---|---|---|
| 1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD | `Map.lean` `next` | ok | none: time limit in the fixpoint | - |
| 1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD | `MapThm.lean` `mstep` | ok | none: 1 of 2 bad cases excluded; none up to K=2, B=3 | - |
| 1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB | `DMMap.lean` `next` | ok | none: 0 of 3 bad cases excluded; none up to K=2, B=3 | - |
| 1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA | `Map.lean` `next` | ok | none: 4 of 5 bad cases excluded; time limit at K=2, B=2 | **invariant** (53 classes, 201 ineq., 11 s) |
| 1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA | `DeepMindMap.lean` `next` | ok | none: 0 of 1 bad cases excluded; time limit at K=2, B=1 | - |
| 1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE | `Map.lean` `next` | ok | none: time limit in the fixpoint | none: time limit in the fixpoint |
| 1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA | `DeepMindMap.lean` `next` | ok | none: 2 of 4 bad cases excluded; time limit at K=2, B=1 | - |
| 1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE | `Macro.lean` `mstep` | ok | none: 0 of 1 bad cases excluded; time limit at K=2, B=2 | - |
| 1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RB--- | `DeepMindMap.lean` `next` | ok | none: 0 of 3 bad cases excluded; time limit at K=2, B=1 | - |
| 1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RB--- | `Reduce.lean` `next` | ok | none: 0 of 2 bad cases excluded; time limit at K=2, B=1 | - |
| 1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RC--- | `DMMap.lean` `next` | ok | none: 0 of 1 bad cases excluded; time limit at K=2, B=1 | - |
| 1RB0LF_1RC1RA_0RD0RB_1LE---_0LA1LE_1RD1LA | `Map.lean` `F` | ok | none: 0 of 1 bad cases excluded; time limit at K=2, B=3 | - |
| 1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB | `Map.lean` `f` | ok | none: 0 of 1 bad cases excluded; time limit at K=2, B=1 | - |
| 1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC | `Map.lean` `f` | ok | none: 0 of 1 bad cases excluded; time limit at K=2, B=2 | - |
| 1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD | `Phases.lean` `next` | ok | none: time limit in the fixpoint | - |
| 1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA | `Map.lean` `next` | ok | none: 1 of 2 bad cases excluded; none up to K=2, B=3 | - |
| 1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB | `Macro.lean` `next` | ok | none: 0 of 1 bad cases excluded; time limit at K=2, B=3 | - |
| 1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB | `Macro.lean` `f` | error: Unsupported('residue modulus 1024 too large') | - | - |
| 1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE | `Reduction.lean` `F` | ok | none: 0 of 1 bad cases excluded; none up to K=2, B=3 | - |
| 1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA | `Reset.lean` `next` | ok | none: 0 of 3 bad cases excluded; none up to K=2, B=3 | - |
| 1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC | `Phases.lean` `next` | ok | none: 0 of 3 bad cases excluded; none up to K=2, B=3 | - |
| 1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC | `Rules.lean` `op` | ok | none: 0 of 1 bad cases excluded; none up to K=2, B=3 | - |
| 1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD | `Model.lean` `nxt` | ok | none: time limit in the fixpoint | - |
| 1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC | `Round.lean` `next` | ok | none: 0 of 1 bad cases excluded; time limit at K=2, B=1 | - |
| 1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE | `DMMap.lean` `next` | ok | none: 0 of 1 bad cases excluded; time limit at K=2, B=1 | - |
| 1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD | `DMMap.lean` `next` | ok | none: 4 of 6 bad cases excluded; time limit at K=2, B=1 | - |
| 1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC | `DMMap.lean` `next` | ok | none: 0 of 1 bad cases excluded; none up to K=2, B=3 | - |
| 1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE | `Phases.lean` `next` | ok | none: 1 of 2 bad cases excluded; none up to K=2, B=3 | - |
| 1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA | `Map.lean` `mapc` | ok | none: 3 of 5 bad cases excluded; none up to K=2, B=3 | **invariant** (5 classes, 15 ineq., 0 s) |
| 1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE | `Doubling.lean` `op` | ok | none: 0 of 1 bad cases excluded; none up to K=2, B=3 | - |
| 1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_---1LC | `Doubling.lean` `op` | ok | none: 0 of 1 bad cases excluded; none up to K=2, B=3 | - |
| 1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA | `Macro.lean` `nxt` | ok | none: 0 of 1 bad cases excluded; time limit at K=2, B=3 | - |
| 1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC | `DMMap.lean` `next` | ok | none: time limit in the fixpoint | - |
| 1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE | `Round.lean` `next` | ok | none: 0 of 4 bad cases excluded; none up to K=2, B=3 | - |
| 1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD | `Macro.lean` `next` | ok | none: 0 of 4 bad cases excluded; none up to K=2, B=3 | - |
| 1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA | `Macro.lean` `next` | ok | none: 0 of 1 bad cases excluded; time limit at K=2, B=1 | - |
| 1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE | `Phases.lean` `next` | ok | none: 1 of 2 bad cases excluded; time limit before K=2, B=3 | - |
| 1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE | `Phases.lean` `next` | ok | none: 1 of 2 bad cases excluded; time limit at K=2, B=2 | - |
| 1RB1RD_0LC1RA_1RA1LC_0RB1LE_1RF0LD_---0RE | `Phases.lean` `next` | ok | none: 1 of 2 bad cases excluded; time limit at K=2, B=2 | - |
| 1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC | `DMMap.lean` `next` | error: Unsupported('residue modulus 1296 too large') | - | - |
| 1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE | `Map.lean` `f` | ok | none: 0 of 1 bad cases excluded; none up to K=2, B=3 | - |
| 1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE | `Phases.lean` `next` | ok | none: time limit in the fixpoint | - |
| 1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB | `Map.lean` `emap` | ok | none: 1 of 2 bad cases excluded; none up to K=2, B=3 | - |
| 1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC | `EvState.lean` `next` | ok | none: time limit in the fixpoint | - |
| 1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD | `Phases.lean` `next` | ok | none: 7 of 8 bad cases excluded; none up to K=2, B=3 | - |
