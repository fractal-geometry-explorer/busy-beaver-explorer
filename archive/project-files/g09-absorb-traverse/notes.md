# G09 absorb/traverse pair: closed-set search with free counts (closure2)

Machine M1 = 1RB0RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_0RD--- (M2 = its mirror with A<->D, 1RB1RE_1LC0RA_1LA0LD_1LB0LF_0RB0LE_0LA---).
Code: holdouts/<M1>/py/closure2/ (search.py), on top of py/accel.py (symbolic block simulator).

## Design (13 Nov)
- Node = shape of the tape at a checkpoint (state, side, literal cells, block words) + per block either a small
  constant or "free, >= t". Big counts are never tracked beyond the threshold (no residues, no ratios).
- Lemma A = a period: found when a shape recurs with a constant change of counts, then re-run from the generalised
  node (fresh variable + threshold per changing/free block; thresholds raised one by one until the symbolic run needs
  no further copy). Holds for all counts >= thresholds.
- Lemma B = from "some shrinking block is below its threshold" (cases: which block, which leftover value) one
  symbolic run to the next node.
- Every assumption is a case split (free count = 0 / >= 1; free count below a node threshold = each constant), never
  a guess. A halt in any branch is recorded.

## Log of problems found while building it
1. closure.py (old) looped: a free block consumed 11 per period was re-split by 32 forever because the period was
   verified with thresholds capped by the current constant part. Fixed: thresholds are raised to what the period
   needs and the branch is split on "count below threshold".
2. Counts that are sums of two free variables (two free blocks merged) blocked the split. Fixed: such a count is
   replaced by one fresh variable when its variables occur nowhere else (same set; a superset if a coefficient > 1).
3. Long constant blocks (created from literals and growing) made the parse of the tape differ between the branch
   and the generalised node. Fixed: a constant block of >= 24 copies becomes free (>= its value).
4. Parse drift: the same tape is written with different blocks, e.g. `(101)^a 1 0 (100)^20` = `(101)^(a+1) 0 0 (100)^19`,
   `1 0 (110110100)^v` = `(101) (101101001)^(v-1) ...`. A canonical parse would depend on thresholds, so instead the
   period lemma follows the drift: node := the configuration after one period, re-generalised, up to 3 times.

## Result 1: does any class reach the halting transition? (all-counts-free search)

Run: `TMAX=540 python3 py/closure2/search.py <M1> 50000` from the blank tape, every long block a free
count (>= threshold), nodes = (block shape, small constants, thresholds).
- 125,453 branches explored, 1,394 nodes, 495 block shapes, in 540 s; an earlier variant explored 275k branches.
- **Halting branches: 0.** No (node, remainder) class reached the F-on-1 transition.
- 3 nodes are "forever" nodes (a period with no shrinking block).
- The search did NOT close: queue still ~44k, node count still rising slowly. The new nodes are almost all
  absorb-phase nodes (delta 4,-2) in which middle blocks have small constant sizes 3..23. These are spurious:
  in the real run those blocks are huge at that moment. With all counts free the relation between blocks is
  lost, so the search must consider every block being small at every junction.
- So "no class halts" is true for everything explored, but it is not a closed-set proof.

## Log of problems (continued)

5. Parse alternates with period 2 (`(100)^4` -> `(100)^3` -> back): `_chain` looks for the shape to come back
   within MULT=3 periods and follows a drifting parse for DRIFT=3 stages.
6. Left-greedy canonical parse (accel.GREEDY) caused merge ping-pong; left in accel.py but switched off.

## Variant 2: "huge" tags (explicit size assumptions)

Counts get a tag: `H` = huge (assumed >= HMIN copies), `v` = free (>= threshold, all small cases split off).
Assumptions, each counted when used:
- huge_small: a huge block is never below a period threshold (no small cases for it);
- huge_zero: a huge block is not empty when the head needs one more copy (at most HMIN-MAXT copies peeled);
- huge_kept (ratio type): when one shrinking block of a phase runs out, the other shrinking huge blocks are
  still huge (in the drain phase: 18*Y < 11*X, the final block ends before the first block);
- huge_grown: a block that grows during a phase that uses up a huge block ends the phase huge.
These are extra invariants that would have to be proved; they are NOT proved.
Start: the exact run at step 211338013153481599020, blocks >= 1000 copies made huge.
First attempt with HMIN=200 stopped in a drain phase: 29 copies are peeled per period before the period is
recognised, budget 40 was too small. HMIN raised to 1000.
(The container restarted during the HMIN=1000 run; the search now checkpoints.)

## Log of problems (continued, after the restart)

7. Checkpointing: `CKPT=file` makes search.py pickle its whole state every 60 s and at the end; the same command
   continues from the file. A branch the search cannot follow is recorded as "stuck" (not fatal).
8. HMIN=1000 run (before fixes 9-11): 228k branches, 1,313 nodes, 0 halting branches, not finished, 61 stuck
   branches "a huge block is eaten copy by copy". Cause: phases in which the head zig-zags between two interior
   blocks and never reaches the tape end produced no events, so no period was ever looked for.
9. Fix: in the search the crossing of a block with a free count is an event (accel.CROSS_EVENTS, CROSS_MIN).
   The interior zig-zag is then found as a period of its own: delta (-1,+1,+1,-1) per 4 events.
10. The number of events per period depends on which blocks have free counts, so the period lemma now runs
    "until the shape comes back" instead of a fixed number of events.
11. Failed period attempts are tried once per shape and skipped for one cycle in the branch (they cost ~0.3 s).

## Result 2: huge-tag search without ratio rules (after fixes 9-11)

`START=1e20 TMAX=500`: 316,711 branches, 2,209 nodes, 1,276 shapes, queue 4,110 and rising; **0 halting branches**,
0 stuck, 1 forever node. Does NOT close. 1,522 of the nodes are absorb nodes (4,-2); nodes with up to 8 long
blocks appear, and phase signatures that the real run never shows: (-6,6,12,-12,1), (90,-54,36,-11),
(-18,54,-11), (-36,18,18,36,-11), (-1,1,1,-1), ... Cause: when two huge blocks shrink in the same phase the
search follows both "this one runs out first" alternatives; only one happens in the real run.

## Witness: which block runs out first in the real run (closure2/witness.py, to 1.2e300, 81 s)

Jumps of >= 1000 periods:
| signature | jumps | shrinking blocks | first to run out | least slack | long blocks |
| 4,-2 | 593 | 1 | - | - | <= 5 |
| -6,6,1 | 399 | 1 | - | - | <= 5 |
| -18,18,36,-11 | 396 | 2 | always the final block (-11) | 6.47 | <= 4 |
| 30,-18,1 | 195 | 1 | - | - | <= 3 |
| -12,6,6,1 | 105 | 1 | - | - | <= 5 |
| -12,12,-6,6,1 | 35 | 2 | always the -6 block | 1.40 | <= 5 |
slack = (periods the other shrinking block would have lasted) / (periods done). So exactly two ratio
assumptions are needed: R1 (drain) 18*Y < 11*X with factor >= 6.4 to spare in the run; R2 (double cross
-12,12,-6,6,1) the -6 block ends before the -12 block, with only a factor 1.40 to spare. These are extra
invariants; they are observed, NOT proved.
Variant 3 (running): `RATIO=witness_1e300.json` restricts the huge alternatives to the observed one.

## Result 3: the search CLOSES under stated assumptions (variant 3)

Command: `RATIO=py/closure2/witness_1e300.json START=1e20 python3 py/closure2/search.py <M1> 50000 out.json`
-> **CLOSED: 261 nodes, 38,902 branches, 54 s, 0 halting branches, 0 stuck branches, 0 forever nodes.**
Node signatures: (4,-2) 156, (30,-18,1) 36, (-6,6,1) 31, (-12,6,6,1) 24, (-18,18,36,-11) 12, (-12,12,-6,6,1) 2
- exactly the six phases of the real run; nodes have 2..5 huge blocks.
(The search holds one phase as several nodes: the same cycle recognised at different points of its period.)

Assumptions used (count = how often the search relied on it):
- A1 huge_small 2,132 / huge_zero 37,323: a block tagged huge has at least HMIN=1000 copies whenever the
  head needs one more copy or a period lemma needs its threshold (thresholds <= 160; at most 840 copies peeled).
- A2 huge_grown 852: a block that grows in a phase that uses up a huge block is huge afterwards.
- A3 huge_kept 144: when one shrinking block runs out, the other huge shrinking blocks are still huge.
- R1 / R2 ratio_first 14: in the drain (-18,18,36,-11) the final block runs out first; in the double cross
  (-12,12,-6,6,1) the -6 block runs out first.
All remainders of the block that runs out, and all small values (below threshold) and zero of every free
(non-huge) block, are followed exhaustively. A1-A3, R1, R2 are NOT proved; together they say "the long blocks
stay long and keep their order of size", an invariant on the affine round maps that is still missing.

## Validation against the real run (closure2/validate.py, 177 s)

Exact run from the blank tape to 1.2e300, walk through the node graph from step 2.1e20 on:
node visits 19,607; steps along edges 1,726; same phase at another point 5,484; in passing 308;
235 of 261 nodes visited; **all 1,658 long jumps (>= 1000 periods) happen inside a node with the same delta**;
smallest block that a node calls huge: 384,854,155 copies. VALIDATION OK.
Problems met on the way: (12) node shapes are also met by chance during transients -> the walk only moves along
edges; (13) the exact run jumps before the node's point of the period is reached -> a phase is checked when the
next long jump starts; (14) the same phase exists as several nodes -> alias set; (15) after a jump the
shrinking block is nearly used up -> HMIN is not required of the shrinking blocks of the node's phase.

## Transition table of the closed node set (phase level; 261 nodes, 1,579 edges, file py/closure2/nodes.json)

| from phase | to phase (number of edges) |
| start (exact run, step 2.1e20) | cross -6,6,1 (1) |
| drain -18,18,36,-11 | cross -6,6,1 (120), double cross -12,12,-6,6,1 (12) |
| cross -6,6,1 | absorb 4,-2 (162), cross -12,6,6,1 (20), cross -6,6,1 (4) |
| double cross -12,12,-6,6,1 | cross -12,6,6,1 (12) |
| cross -12,6,6,1 | absorb 4,-2 (288) |
| absorb 4,-2 | absorb (102), drain (114), feed 30,-18,1 (72), cross -6,6,1 (24) |
| feed 30,-18,1 | drain (432), absorb (216) |
No edge leads to the halting transition. Every edge is one symbolic run "the block that runs out has r copies
left (r below the period threshold)" -> next node, with the other counts free. Largest threshold in a node: 19.
Block kinds in nodes: 2-5 huge blocks, 0-2 free blocks (the two blocks growing in a drain, or the first block
of the start), 0-3 small constant blocks.

## Mutation test (closure2/mutate.py -> closure2/mutation_results.txt; each = search + validation to 1.2e300)

| defect planted | search | validation | detected |
| drop_remainder (one remainder class of every phase end dropped) | closes with 63 nodes | 655 of 1,658 long jumps outside the graph | yes |
| flip_ratio (drain: first block runs out first) | does not close (1,108 nodes at 240 s) | 1,271 jumps outside | yes |
| no_ratio (both alternatives) | does not close (707 nodes at 240 s) | 592 jumps outside (the unfinished graph) | yes |
| first_shrink_only | identical to the baseline | OK | no - equivalent: with the ratio rules no node has two alternatives |
| no_zero_case, no_small_cases | identical to the baseline | OK | no - equivalent: in the closed run no free count is ever tested for zero or for a threshold (free blocks only grow, or are the block that runs out) |
| grow_threshold (growing blocks credited one period too many) | same 261 nodes, 27,516 branches | OK | NO - a real blind spot: the validation does not see wrong thresholds on huge blocks, because the real blocks are far above any threshold |
So the validation detects missing remainder classes and wrong ratio rules; it cannot detect errors that only
matter for small values of blocks the search calls huge. That part rests on the search code alone.

## A2 cannot be dropped

`GROWN=0` (grown blocks stay free, all their small cases followed): 793 nodes and queue 26,071 after 300 s, not
closed. The entries "Y=63..74" in rounds_1e300.log are not a separate short drain: they are the last periods of
the same drain (the exact run re-learns the rule after a junction change), so they do not contradict A2.

## What closed and what did not

- Closed: the finite part. Under A1-A3, R1, R2 the 261 nodes are closed under "run the phase until a block
  runs out, any remainder", and no class reaches the halting transition. The real run follows this graph from
  2.1e20 to 1.2e300 steps.
- Not closed: A1-A3, R1, R2 themselves. They need an invariant on the sizes: each edge is an affine map of the
  counts (with a floor for the number of periods); one needs a cone (inequalities between the long blocks) that
  every edge map preserves and that implies R1, R2 and "huge". R2 has only a factor 1.40 to spare in the run,
  so the cone must be fairly exact. Nothing of this is proved.
- Also not closed: the all-free search (no size assumptions) - it cannot close, see result 1.

(Final state: check_accel 0 mismatches after the accel.py changes; lean/check.sh ALL CHECKED in 2m32; status.json builds; nothing committed.)
