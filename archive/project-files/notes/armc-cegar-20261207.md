# ARMC with counterexample-guided refinement (lead 34 of leads-50-20261207), 7 December 2026

Tool: busy-beaver-explorer `tools/far/armc.cpp`, new mode letter `c`. Longrun jobs `armc-cegar-gate-s0..s3` (DONE,
about 6.3 core-hours). Per-run lines: notes/armc-cegar-20261207-results.txt.

## Question
The 6-7 Dec sweep (notes/armc-big-open-20261207.md) ended half its K=0 runs in halt-cut: the B_D ladder only rules out
halts within D steps, and the abstraction keeps re-adding configurations a little farther from a halt. Lead 34: refine
from each spurious trace instead of raising D.

## Method (mode c)
- Bad = B_d, configurations that halt within d steps (`CEG_D0`, default 4); it is also the first predicate.
- Abstract run L_0 = alpha(seed), L_{i+1} = alpha(L_i u step L_i), every L_i stored. alpha = merge by words of length <= K
  plus intersection pattern with every predicate language (Bouajjani et al.; this keeps alpha(S) disjoint from a
  predicate disjoint from S, checked at run time).
- When step(L_n) meets Bad, X = that part is replayed backwards: X_i = L_i n (X_{i+1} u pre(X_{i+1})), up to blank
  padding. The first empty X_i makes padClose(X_{i+1}) a new predicate; restart from the seed. If the trace reaches a
  real seeded configuration it is a real halt (never happened).
- `CEG_GEN=k`: replace X_{i+1} by its coarsest j-merge (j <= k) that still misses the concrete step set, to get more
  general predicates.

## Results
| run | result |
|---|---|
| 20 random 6-state machines not halting in 20k steps | 20 close (18 with 0 refinements) |
| pilot, 4 benchmark non-halters, K=0, plain predicates, 400 s | 0 close (53 to 92 refinements) |
| pilot, same 4, CEG_GEN=3, 200 s | 0 close |
| 1RB0LC_0LA1RD_1LA0RE_1RE0RF_1LF---_1LB1RF (has a known 296-state FAR table), 4 configs K=0/2, both mirrors, 500 s | 0 close (48 to 138 refinements, automata up to 75k states) |
| **gate: 76 decided non-halters, K=0, CEG_GEN=3, unseeded, 300 s** | **0 close**: time 73, cap 3; refinements median 74, max 179 |

Halt-cut is gone as a failure mode (0 of 76, against 168 of 456 runs on 5 Dec), so refinement does what it should
locally. But the predicates are tied to individual traces (each separates one more spurious path a few steps longer
than the last), the abstract sets grow toward the exact reachable prefix, and nothing converges. Seeding with 300 real
configurations costs about 23 s to build and did not change this in the pilot.

**Gate failed, so per the benchmark rule the 248 halt-cut machines of the open sweep were not run.**

## Reading
Both refinement directions are now tried: depth ladders (too coarse: halt-cut) and trace predicates (too specific:
time/cap). Generic regular abstraction does not find these invariants even on a machine where a 296-state one is
known to exist, which says the obstacle is the search, not only the invariant class. Remaining options are the ones
the earlier notes named: import a machine's known emergent rule as the abstraction (per machine), or the rule-level
closed sets of lead 35. Not more compute on armc.
