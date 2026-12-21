# ARMC FAR generator at larger sizes over all open machines (lead 30 of leads-50-20261206), 6 to 7 December 2026

Tool: busy-beaver-explorer `tools/far/armc.cpp` (landed in #837), unchanged. Driver: `armcsweep.py` from the 5 Dec gate,
with the state cap raised to 3e6. Longrun jobs `armc-big-open-s0..s3` (DONE), about 70 core-hours.

## Question
The 5 Dec run (notes/armc-20261205.md) closed 0 of 76 decided non-halters at K <= 3, D <= 16, 60 s, so the open
machines were never swept. Lead 30 asked whether larger automata close anything.

## Setup
- Machines: the 496 not-decided machines of holdouts/ at main b5c58517 (442 open, 53 cryptids, 1 awaiting review),
  from build_overview.rows_by_machine(), status not in {here, computed, outside}. List: jobs/armc-big-open-s0/src/open496.txt.
- Two configurations per machine (stop at the first closure): K=0 with predicate ladder D = 12,16,20, unmirrored;
  K=4 with D = 8,12,16,20, mirrored. 300 s each (was 60 s), 1e6 iterations, state cap 3e6 (was 1e6),
  seeded with 300 configurations of the first 1e6 steps.
- Pilot first, on 8 of the 76 benchmark non-halters, K = 0, 3 (backward), 4, 5 at 200 s: 0 of 26 runs closed.

## Result
**0 of 496 machines close.** Per-run failure modes (992 runs):

| config | halt-cut | time | cap | timeout | crash / cap-bad |
|---|---|---|---|---|---|
| K=0, D<=20 | 248 | 150 | 37 | 44 | 12 / 5 |
| K=4, D<=20 | 67 | 351 | 65 | 13 | 0 |

Most common pairs: (halt-cut, time) 168 machines, (time, time) 116, (halt-cut, halt-cut) 58.
Per-machine output lines: notes/armc-big-open-20261207-results.txt. Pilot lines: notes/armc-big-pilot-20261206.txt.

## Reading
- Bigger sizes do not help. With coarse merging (K=0) half the runs hit halt-cut: the abstraction admits configurations
  that halt more than 20 steps later. With finer merging (K=4) the automata keep growing until the 300 s limit.
- D cannot be raised much further with this construction: B_D grows about 1.42x per step and its build overflows a
  3e6-state determinisation around D = 22 (seen on 1RB---_1LC1RF_0LE0RD_0RB0LC_1RD0LD_0RC0RA).
- This matches the 5 Dec reading: generic predicate abstraction with a halting-depth ladder does not find the
  invariants these machines need. The next step, if anyone takes it, is counterexample-guided refinement (predicates
  from the spurious trace) or a per-machine abstraction from a known emergent rule. Not more compute on this tool.
