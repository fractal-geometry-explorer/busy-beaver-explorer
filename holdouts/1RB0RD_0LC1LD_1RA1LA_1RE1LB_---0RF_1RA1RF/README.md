# 1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF

bbchallenge id 8646. One of the six-state holdouts whose halting from blank tape is open (group G13). Family: **two-ended sweeper over an irregular block word**.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RD |
| B | 0LC | 1LD |
| C | 1RA | 1LA |
| D | 1RE | 1LB |
| E | --- | 0RF |
| F | 1RA | 1RF |

## What it does

The tape is a word of short blocks of 1s, each followed by a single 0, for example (step 93,864,904, from the left) 1 0 1^7 0 1^3 0 1 0 1 0 1 0 1^3 0 1 0 1^2 0 1 0 1^5 0 &hellip;. Long stretches are 1 0 1 0 &hellip;, the longer blocks have up to about 20 ones.

The head sweeps the whole word: in the first 108 steps it reaches the right end in state F 6,291 times and the left end in state B 3,656 times and in D 3,589 times. Most of the word is unchanged from one sweep to the next; the changes are near the two ends. The visited width roughly doubles each time the step count quadruples (2,000 cells at 1.5*106 steps, 4,000 at 5.9*106, 8,000 at 2.1*107, 16,000 at 8.4*107), so it grows like the square root of the time, as for a bouncer whose sweeps get longer by a constant.

### Halting

The machine halts when it reads a 0 in state E (E0 is the halting transition). E is entered from D on a 0 (D0 = 1RE); so a halt needs D>0 0, the head in D moving right onto two 0s in a row. In ten snapshots of the tape, one every 107 steps up to 108, there are no two adjacent 0s anywhere between the ends, so such a halt would have to happen at an end of the tape.

## Phase 2 results

`lean/Rules.lean` (`py/gen_rules.py`, symtm) proves two shift rules for every n: A over `(1010)^n` leaves `(0101)^n`,
F over `(0101)^n` leaves `(1010)^n`. No exact sweep map was found.

## A halt needs the regular stretch to run out, in Lean (25 December 2026)

`lean/WallProof.lean` (`native_decide`): `halts_needs_short_end`, if the machine halts from blank tape, then at some time after step
300,000 the head has at most 15 written cells to its right and the situation is not one of 69 listed turns. In each of these turns
6 cells of the regular stretch (period 1) lie at most 10 cells to the left of the head (`turns_regular`, kernel). So the statement that a halt needs the block of 1s at the right end to be used up, argued by hand until now, is a theorem.
The machine stays open: nothing here says that the stretch cannot run out.

The certificate is two automata of 143 and 57 states, one reading each half of the tape from its far end; their closed set has 13,523
situations, 234 of them exits. In the run all 69 turns occur, and no other situation that close to the end occurs from step
12,044 to step 3·10^9 (`tools/c/short_end.cpp`, a direct count). Both Lean files are written by
`python3 tools/py/dfapair_exit.py 1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF R 1 6 8 5 10 3e5 2e7 holdouts/1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF/lean`.

## Status

Open. Lean: no halt in 10^13 steps (`lean/LongRun.lean`, `native_decide`). C++: no halt in 1.5·10^15 steps (`c/runmap.cpp`). A halt looks very unlikely: see the last section. `lean/Blank.lean` has the halting configurations. Lean (`lean/Rules.lean`, kernel): the shift rules `shiftA` (A over `(1010)^n` leaves `(0101)^n`) and `shiftF` (F over `(0101)^n` leaves `(1010)^n`), for every n and any surrounding tapes. The sweep map is observed, not proved.

## Later

1. Find the rule by which one sweep changes the two ends (sample at the F-right and D-left events, compare consecutive words).
2. Check whether the inside of the word ever changes; if not, the ends are two separate counters and the machine may reduce to a pair of counters.
3. Try `bbtools.ctl` with a larger window only if the words near the ends turn out to be regular.

## Deciders tried (F11, 13 November 2026)

None closes. Each reaches a halting configuration in its abstraction, which says nothing about halting.

- n-gram CPS (`tools/c/ngramcps.c`), equal widths on both sides: a halting local configuration is reached with plain up to width 18, history 1 up to width 18, history 2 up to width 13, history 3 up to width 12, LRU history up to width 3 (larger widths ran out of the 150 s or 60 million configuration budget).
- n-gram CPS with every cell tagged by its position mod p: fails for p = 2 up to width 16, p = 3 up to width 16, p = 4 up to width 16, p = 6 up to width 12.
- n-gram CPS where each side also carries the state of a small automaton that has read that side from the far end (every automaton with up to 3 states on both sides, or 4 states on one side), with position mod 1..4 and widths 4, 6, 8: no closed set without a halt in all 120 parameter sets.
- Run-length windows (the K nearest runs of equal macro cells on each side, run lengths kept exactly below T and mod M above): fails for all 72 parameter sets (cells of 1 to 4 bits, K = 2, 4, 6, T = 2, 4, M = 1, 2, 4).
- Two-automaton closed tape language by SAT (a deterministic automaton reading each side inward, n states each, CaDiCaL): no solution for n = 2..10; n = 11 not finished in 150 s.

## Where a halt can come from

`lean/Route.lean` (kernel, written by `py/route.py`): `halt_route`, two steps before any halt the machine is in one
of: A with 1 under the head, 0 right, 0 two right.

## Longer plain run (4 December 2026, stack-ladder worker)

No halt in the first 1.5*10^11 steps (`tools/c/tmrun.c`, 12 minutes; 1,274,245 ones at the end). `rleaccel` is no
use here (best probe setting reaches 10^7.35 steps in 2 s: the swept word is irregular), and DeepMind's stack
reduction (modes BR, FL, AR, FL_0 over 1-runs separated by single 0s) moves one block per step, without era rules.
No closed-form era of its sweeps has been found yet.

## Pages

- [`pages/holdouts/1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF/explainer.html`](../../pages/holdouts/1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF/explainer.html)
- [`pages/holdouts/1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF/proof-status.html`](../../pages/holdouts/1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF/lean/check.sh
```

## Sweep rules (24 December 2026)

`TRANSDUCERS.md` (written by `tools/sweep-transducer/report.py`) cuts the run into sweeps and gives each direction
as a finite transducer over crossing sequences; `lean/Transducers.lean` (written by `leangen.py`, checked by
`lean/check.sh`) proves every transition, every path and the block rewrites of every cycle. These are the first
proved sweep rules of this machine. Hand reading of the same sweeps on 1-runs separated by single 0s: F runs over a 1-run and `F> 0 -> 1 A>`; `A> 1 1` writes 0 and hands to C one cell left; `A> 1 0 1 -> 0 1 0 F>`; `A> 1 0 0` halts; C zigzags left over `11 -> 01`, or fills a single 0 and lets B and D walk left. So a halt needs `F> 1^a 0 1 0 0` (argued by hand, not proved). The right end carries one large block (about 630 ones at 1.6e7 steps) with a tail alternating between run sizes `N 1 4` and `N+1 3 1 2`; the interior is rewritten on every sweep and was not decoded.

## A complete table of moves on runs of 1s, and the right wall (24 December 2026, evening)

`py/runsim.py` states the machine as twelve moves between the states A, B, C, D and F (E never stands alone):
F run, F fill, A 11, A 101, A 01, A 00, C fill, C zigzag, C bridge, B walk, D walk, B gap, D gap. Replayed side by
side with the plain machine, the table gives the same tape, head and state after every move for 2e7 steps
(8.6 million moves). `lean/Rules.lean` proves each move for every tape (19 theorems with the two older shift
rules; `zigzag` and `walk` for runs of any length).

Read with the table:

- **Where a halt can happen.** The only halting move is A on `1 0 0`. Going through the table move by move, two
  0s in a row inside the visited tape exist only directly at the head (F standing on the second, or C on the
  first), provided A always has a 1 on its left and D a 1 on its right, which the moves keep. `runsim.py zeros`
  finds exactly these two cases in 1e8 steps. So A can read `1 0 0` only when the second 0 is the blank tape
  right of the tape: a halt needs **F or C to hand over to A on a single 1 that is the last 1 of the tape**.
  This is argued by hand from the table, not in Lean.
- **The right wall.** At rest the right end is a block of N ones, then `0 1 0 1111`. `wallEven` and `wallOdd`
  (Lean, all N): when F enters the block, the tape grows by 4 cells (N even: block N + 4, B leaves) or by 8
  (N odd: two visits, block N + 7 counted from where F entered), and the tail is the same afterwards. The
  interior takes one cell off the block each time it comes to the gap left of it (move A 11 or A 101).
- **Measured.** At the 1,459 extensions of the tape in 4e7 steps the tails are always `N 1 5` and `N+1 3 1 2`,
  and N never decreased from one to the next (53 to 1,253; changes 0, 1, 2 or 3). From random interiors with a
  block of 20 or more, no halt in 120 runs of 1.5e6 steps; with a block of 2 to 4, most runs halt within 2e5
  steps. So the machine halts only if the interior eats the block faster than the wall rebuilds it, and nothing
  proved bounds that. The interior is not decoded.

## What protects the block at the right end (24 December 2026, night)

`py/budget.py` follows the block between two visits of the right wall (tape ending `N 1 5`). In 1e8 steps there
are 3,079 visits, and between two of them the block **gains exactly 4 cells and loses 1, 2, 3 or 4**, never more
(in longer runs up to 7, see the last section):

| cells lost, in order | visits | N changes by |
|---|---|---|
| bounce, bounce, bounce, pass | 1,751 | 0 |
| bounce, pass | 1,290 | +2 |
| bounce, bounce, pass | 19 | +1 |
| D gap (odd block, `wallOdd`) | 19 | +3 |

So N never decreases at a visit (2,709 at the end), and the block is in no danger as long as this table is all
that can happen. The mechanism, read off the move table and now in `lean/Rules.lean` (25 theorems):

- **Bounce** (`bounce`): F fills the gap left of a run of two or more, A takes the run's first cell, C turns back.
  The gap moves one cell to the right.
- **Pass** (`pass`): if a single 1 stands before the run, F fills the gap before the single 1, A moves the single 1
  one cell to the right, the run loses its first cell and F goes on through the run. With two single 1s (`hop2`)
  both move and F bounces. So whether F gets through to the wall is decided by whether the number of single 1s
  directly before the block is odd.
- **A whole visit** (`passWall`): pass, then `wallEven`: from a single 1 and a block of 2n + 1 to a block of
  2n + 4 with B on the gap between them.
- After a bounce C zigzags over the run it stands on (length L) and leaves single 1s: (L - 1) / 2 of them if L is
  odd (the first cell joins the run on the left), (L - 2) / 2 if L is even. After a pass the single 1 is still
  there, so the next arrival passes again; the visit ends at the wall, and on the way back B joins the single 1 to
  the run on its left. This is why a visit costs one pass and one to three bounces in every case seen.

Not proved: that three bounces are the most. The head makes long trips to the left between two arrivals (3,000
steps in one case at step 12,000), and the bound needs the fact that such a trip leaves the cells from the single
1s to the wall alone and comes back as F at their left gap. A proof along these lines: a closed set of
configurations made of an arbitrary left part without `00`, the last few runs written out, and the block as
`N >= bound, parity`, with the bound moving down by one per bounce or pass and up by four per visit. An earlier
closure test without the count of bounces failed, as it must.

## The closure test for the block bound does not close, and why (24 December 2026, late)

`py/closure.py` is the test proposed above: any left part without `00`, the cells near the head and the six cells
left of the block written out, the block as a lower bound with its parity. From the real run at step 208,006
(block 64) it stops after 21,784 abstract tapes with a path on which the block loses cell after cell without a
wall visit. The reason is real, not only the abstraction: **with an arbitrary left part one visit can cost more
than four cells.** `py/visit_loss.py` starts B on the gap right after a wall visit on every small tape without
`00` (left parts of up to 20 cells, 17,710 tapes): the loss before the head is back at the wall is 1 to 4 on
99.6% of them and 5 to 9 on the rest (32 of the 6,764 tapes with a single 1 before the gap, 32 of the others).
The examples printed for each such loss end in the runs `5 2 1` before the gap, as in `1101010101111101101`
(or `5 1 2`). No tape halted or failed to come back.

So the bound of four rests on what the left part looks like after a visit. Measured on the real run (3,061 visits
that end with B on the gap, 1e8 steps): the run before the gap is a single 1 in all but 19, the run before that
is 3 (1,211 times), 1, 4, 7, 5 or 9 (about 300 to 500 each), rarely 2, 6 or 8, and after `1 2` the next run was
always 1, never 5. Only 23 different triples of runs occur. At every bounce the run that F has just filled into
is odd (3, 5, 7, 9 or more; rarely 1 or 6), which is what makes the single 1s
left by the zigzag come out right.

What a proof now needs: a description of the left part that is closed under the machine and excludes `5 2 1`
before the gap at the end of a visit. The parity of the runs near the block is the place to look; a plain
"no 00" left part is too weak, and so is any argument that treats the trips to the left as arbitrary.

## A left part described by cell patterns is not enough either (24 December 2026, later)

- **The bound of four is exact on the real run for 10^9 steps** (it fails at 2.09·10^9, see the last section): `py/budget.py 1e9` gives 21,383 visits, each
  gaining 4 cells and losing 1 (163 visits), 2 (9,016), 3 (163) or 4 (12,041). The block is 18,737 at the end.
- **What the real left part never contains** (1,015 visits in 3e7 steps, runs clipped at 9): half of all runs are
  single 1s; two long runs are almost never neighbours (the pairs 4 8, 5 9, 6 8, 6 9, 7 8, 7 9, 8 8, 8 9, 9 8
  and 9 9 never occur, and 3 6, 4 7, 5 6 fewer than 20 times in a million pairs); a run of 4 or more is never
  followed by 2 and then 1. Of the 377 possible 12-cell
  patterns without `00` it uses 328, of the 2,584 possible 16-cell patterns 1,654.
- **But those patterns do not protect the block.** `py/random_left.py` builds random left parts from the real
  16-cell patterns, ending in one of the 23 real endings, and starts a visit on them: 12 of 11,743 lose 5 to 8
  cells (0.1%). At that rate the real run would have shown about 21 such visits and shows none, so what protects
  it is of longer range than 16 cells.
- `py/closure_ngram.py` is the closure test with the left part learned as N-cell patterns. It works (N = 6 runs
  to a failure in a minute, as it must) but is too slow in Python for N = 12 and 14, and by the test above it
  would most likely not close there either.

So the next description to try is not a pattern language. Two leads from the traces: a visit costs an extra
bounce when a trip to the left comes back through an even number of single 1s, and the trips are long chains of
the same four moves (bridge, D gap, pass, bounce) that carry a gap or a single 1 across many runs. A statement
about how many single 1s such a chain can deliver to the block, by parity, is what is missing.

## The cost of a visit is read off the run left of the single 1, unless the head travels (24 December 2026, evening)

When a visit ends, B stands on the gap left of the block, a single 1 is on its left and a run of x ones left of
that. Worked through with the move table:

- B joins the single 1 to the run (x + 2 cells) and walks back over it. **If x is odd** it arrives at the far gap
  as D, moves that gap one cell to the right and F returns at once: bounce, with an odd run of x + 2 behind it.
  The zigzag leaves (x + 1) / 2 single 1s. If that number is odd F passes next time: the visit costs 2. If it is
  even F hops over them and bounces, and two more moves (bridge, D gap) give a third bounce that leaves exactly
  one single 1 and a run of 3: the visit costs 4, and **x = 3 reproduces itself**, which is why the block stands
  still for long stretches. No trip to the left is involved.
- **If x is even** B arrives as B, steps onto the next run and the head goes on a trip to the left, the same
  step repeated run by run for as long as the parities allow: a carry chain. What comes back decides the cost.

`py/budget.py 3e8` (8,508 visits) agrees: x = 1, 5, 9, ... costs 2 in all 2,503 visits; x = 3, 7, 11, ... costs 4
in 4,646 of 4,654 (8 visits cost 2); x even costs 2, 3 or 4 (x = 4: 834 and 87 visits at cost 2 and 4).

A correction to the section above. The random left parts that lose 5 to 8 cells are not evidence against a
pattern description: every one of 21 such tapes has an ending (the runs before the gap) that the real run never
has in 10^9 steps, 13 of them within four runs (`1 2 1 2`, `2 1 1 2`), all within eight. And 1,101 random tapes
whose last eight runs are a real ending all lose 4 or less (a one-off comparison, script not kept). So the
closure may well succeed if the cells written out before the block reach 20 to 25 cells and the left part is
learned at 12 to 16 cells; that needs the checker of `py/closure_ngram.py` in a compiled language (the Python
one stops at 4 million abstract tapes). That is the next step, with the carry-chain reading above as the thing
to prove by hand if it fails.

## The compiled pattern closure does not scale; the trip to the left for even x (24 December 2026, night)

**Compiled checker.** `c/closure_ngram.cpp` is `py/closure_ngram.py` in C++ (round by round the same number of
abstract tapes on N = 6, W = 6, P = 6: 40,644, 132,652, 209,961, ...; 20 times faster). With 10-cell patterns
and 16 cells written out before the block (`./closure_ngram 10 10 16 10 30000000`) it passes 30 million abstract
tapes in the first round, in 90 s, with 187 patterns and 819 right ends, and no end in sight. The cost is the
window around the head: soundness needs as many cells written out on each side of the head as the patterns are
long, so the tapes multiply as (left half) x (right half). 12 to 16 cells with 20 to 25 before the block, the
sizes the random test asks for, are out of reach this way. No answer either way.

**The trip for even x**, from the move table. After the visit B joins the single 1 to the run (x + 2 cells) and
arrives at its left gap as B. Then, run by run to the left, with y the next run and y' the one after it:

- y = 1: C bridges it to y' (a run of y' + 2) and B walks on; it arrives at the next gap as D if y' is odd.
- y odd, 3 or more: C zigzags over y, leaves (y - 1) / 2 single 1s, bridges the first cell to y' and B walks on
  (D at the next gap if y' is odd).
- y even: C zigzags, leaves (y - 2) / 2 single 1s, fills two cells (a run of y' + 3) and B walks on (D at the
  next gap if y' is even).
- B at a gap repeats the step one run further left. D at a gap moves that gap one cell to the right and F turns
  back: it bounces off or passes whatever the way down left behind, and each bounce sends C down again.

So the depth of a trip is set by the parities of the runs, one binary choice per run, like a carry. The cost of
the visit is not a function of a few runs: on 3,183 real visits with even x (10^9 steps; cost 2: 2,533, cost 3:
155, cost 4: 495), knowing x alone misjudges 616, knowing three runs exactly 162, five runs 58, six runs 54.

**Where this leaves the proof.** The bound of four holds on 21,383 real visits and fails on 0.1% of random tapes,
and it depends on the parities of runs arbitrarily far to the left. A cell-level pattern closure cannot hold
that at a feasible size. The description that fits is at the level of runs: an alphabet of run lengths (small
ones exact, long ones by parity or mod 4), the twelve moves as the step relation (they are Lean theorems
already), and the same closure with the block as a bound. That engine is not written.

## The closure at the level of runs fills up (24 December 2026, late night)

`py/closure_runs.py` is the engine proposed above: runs of more than K ones are one token with a parity, the left
part is any list of runs whose every N consecutive run classes are in a learned set, the block is a bound, and
the steps are plain machine steps (long runs are crossed by F in one move and by B and D by parity). It runs, and
it does not close: with K = 4 or K = 6 and patterns of N = 3 runs it passes 1.5 million abstract tapes in the
first round, and by then the learned set contains **every** triple of run classes (216 of 216, 512 of 512). The
left part has become "any runs", which the first closure test already showed is too weak. The cause is a
feedback: an abstract tape that is not a real one leaves its own patterns in the set when the head moves on,
and those allow more tapes that are not real.

For comparison, the real left part at wall visits uses 335 of the 729 triples of runs clipped at 9. So a set
that small is not what a closure of this kind finds on its own, and longer patterns only postpone the filling
up while the number of abstract tapes grows.

**Where this leaves the machine.** Three closure engines (any left part, cell patterns, run patterns) all fail
for the same reason: the bound of four cells per visit depends on parities along the whole trip to the left,
and these engines forget what the trip did as soon as it is a few runs away. What is known and checked:
the twelve moves and the wall rules (Lean), a halt only behind the block (hand argument), gain 4 and loss 1 to 4
on 21,383 visits (10^9 steps), and the exact cost rule for odd x. What a proof still needs is a statement about
the trip itself: for instance that the tape left of the block is always a tape a trip has just rebuilt, in a
form small enough to state. I do not have that statement.

## What a visit leaves behind: a set of tapes that is almost closed under one visit (24 December 2026, after midnight)

Seen from one wall visit to the next the machine is a counter with carries: the tape left of the block has about
650 runs at step 3e6, and a visit rewrites the last 6 to 40 of them in most cases and 100 to 400 now and then
(visits 302 to 310: 6, 39, 14, 10, 6, 14, 8, 22, 77 runs; visit 326: 428).

`py/visit_language.py` takes the 21,201 tapes at the ends of the visits of a 10^9-step run, read as runs clipped
at 12: S = the 743 triples of consecutive runs that occur, E = the 178 endings (last four runs before the gap).
It then builds random tapes whose triples are all in S and whose ending is in E, and runs one whole visit on
each:

- **Cost:** in seven rounds of about 2,400 visits (16,800 in all) none costs more than 4 cells, none halts, none
  fails to end. (With real cell patterns and a 3-run ending, the earlier test, 0.1% did.) Over the nine
  combinations of 3, 4, 5 runs and endings of 4, 6, 8 runs there was one costly visit in 17,000.
- **Closure:** the tape after the visit has all its triples in S in 99.6% of cases and its ending in E in 98.7%.
  Adding what leaks out and repeating, the sets grow slowly and have not settled after seven rounds: 743 to 776
  triples (of 1,728 possible), 178 to 216 endings.

So here is a statement of the kind the proof needs, as a conjecture: **at the end of every visit the runs left
of the block lie in a set given by its triples of runs and its four-run endings, of roughly these sizes, and
from every tape in that set the next visit costs at most four cells and ends in the set.** What is missing for
a proof: the sets are not yet closed (the leak is small but has not stopped), and "from every tape" needs an
exhaustive check of one visit over an abstract tape, for which `py/closure_runs.py` would have to run with this
set fixed for the untouched part instead of a learned one.

## Correction: the visit-end set does not close (24 December 2026, after midnight, later)

The section above called the set "almost closed". Followed up properly it is not. `py/visit_closure.py` draws
the random tapes uniformly instead of by frequency, keeps long runs by parity, and follows every new pattern or
ending with tapes that contain it:

| patterns of | start | after | possible | costly visits |
|---|---|---|---|---|
| 3 runs, endings of 4 | 829 | 2,053, no longer growing | 2,744 | 19 of 99,352 |
| 4 runs, endings of 6 | 3,422 | 16,550 after 280 s, still growing | 38,416 | 12 of 78,804 |
| 5 runs, endings of 6 | 12,038 | 46,366 after 280 s, still growing | 537,824 | 5 of 91,071 |

So the triples close only when three quarters of all triples are allowed, and then a visit can cost more than
four cells (6 in the examples; endings such as `7 7 1 2 1 2 1` and `7 1 6 1`); with longer patterns the set keeps
growing. The earlier test looked closed because drawing by frequency keeps to typical tapes. No halts and no
visits that fail to end in any of these runs.

**Summary of the search for the invariant.** Every description by local patterns, of cells or of runs, at all
times or only at the ends of visits, either fails to close or closes on a set that admits costly visits. The
real run's bound of four (21,383 visits) is a property of where the run actually goes, not of a pattern
language of these sizes. What a costly visit would mean for halting is also open: one visit costing 5 to 9
cells does not halt the machine; the block would have to be used up, and it is 18,737 after 10^9 steps and has
never shrunk.

## Where it can halt (24 December 2026)

`lean/Untouched.lean` (kernel, written by `tools/haltside/lean_cert.py`): `halt_untouched`, if the run from blank tape halts, the
head is then on a cell it has never visited, with untouched tape all the way to the right. How often the head reaches that end is in
[HALT_SIDE.md](../HALT_SIDE.md).

## Do the runs of ones have a limit? (25 December 2026): open

The longest inner run of ones in the real tape is 27, 24, 30, 35 and 37 in the decades ending at step 10^6 to 10^10. Bad left parts, found by a hill climb, give at most 47 with 240 cells, and no pair of repeated words of up to 6 cells gives growing runs. No limit is proved.
Computed with `tools/c/run_growth.cpp`; details in [WALL_SCREEN.md](../WALL_SCREEN.md).

## The block can lose any number of cells to a bad left part (26 December 2026)

`py/rows_lose.py` puts a row of `111101011` to the left of the block, at a visit to the right end. The block then loses 9, 22, 48, 100 and 204
cells for rows of 13, 26, 52, 104 and 208 copies (blocks of 401 and 403 cells; with 400 and 402 it loses nothing). In all five cases that is the number of copies minus 4.

So, as far as these rows show, no argument can work that allows every left part or long rows of this word. This is why the method that decided
[`1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA`](../1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA/) does not carry over as it stands. A proof must first show that the machine's own left part
has no such rows, or that a row costs its own length to build.

## A bound in step with the length of the left part would not be enough (26 December 2026)

Computed, not proved; the machine stays open.

- **How much a bad left part takes.** A hill climb over left parts without `00` (`c/worst_left_part.cpp`) finds losses of the block of 8, 15 and 23
  cells for left parts of 20, 40 and 80 cells. These are lower limits for the worst case: about 0.3 to 0.4 cells per cell of the left part.
- **What the machine has.** Its block is 0.15, 0.20, 0.25, 0.26 and 0.27 times as long as the part left of it at steps 5.9·10^7, 1.8·10^8, 5.3·10^8,
  1.6·10^9 and 4.8·10^9 (52,204 cells against 193,871). So even a proof that a left part of n cells never takes more than about 0.3 n cells would not
  protect the block. A proof has to use what the left part looks like, not only how long it is.
- **Prices for short pieces do not help at all.** `py/window_prices.py K` looks for a price of 0 or more for each group of K + 1 neighbouring cells, and a
  number for each local situation, that together pay for every cell the block loses. For K = 4 to 8 the best prices leave every lost cell unpaid, the same as
  no prices.

      g++ -O3 -march=native -o worst_left_part c/worst_left_part.cpp && ./worst_left_part 80 3e4 55 1500 8     # 1 minute
      python3 py/window_prices.py 8                                                                         # seconds, needs scipy

## The run on lists of numbers, to 10^13 steps in Lean (27 December 2026)

`lean/RunMap.lean` is the table of moves as a program on two lists: the lengths of the runs of 1s left and right of the head, a
stretch of single 1s as one entry. A visit to the block of N ones then costs a few moves, not N. `next_spec`
(`lean/RunMapProof.lean`) proves that each move is a run of the machine, and `no_halt_1e13` (`lean/LongRun.lean`, `native_decide`,
about 9 minutes with `lean/check_long.sh`) that there is **no halt in the first 10^13 steps**. The kernel alone checks 10^6 steps.
`c/runmap.cpp` is the same program with exact step counts, about 8·10^7 moves a second: no halt in 1.5·10^15 steps.

## A visit can take more than four cells (27 December 2026)

This corrects the bound of four above. In 41,468,800 visits (1.5·10^15 steps) the block, which gains 4 cells a visit, lost

| cells | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|
| visits | 326,517 | 17,393,325 | 326,449 | 23,419,442 | 43 | 3,023 | 1 |

The first loss of 6 is visit 35,310, at step 2.09·10^9; the earlier counts stopped at 10^9. The block grows by 0.87 cells a visit
and has 3.6·10^7 cells.

**How likely is a halt?** `./runmap losses K ...` makes one visit on left parts of 150 runs drawn from the real tape, each run by the
K runs next to it. For K = 1, 1,500,000 visits took 5, 6, 7, 8, 9, 10, 11, 12 and 14 cells 346, 269, 76, 27, 13, 4, 2, 1 and 1 times.
For K = 2 and 3, 5,000,000 visits took at most 8 cells (6 times). So each further cell is about 2 to 4 times rarer, and if that goes
on, the block is never used up: below 10^-1,000,000. It is a statement about typical tapes. Rows of `111101011` do take any number
of cells, so a proof must show that the machine does not build them.

    g++ -O2 -march=native -o runmap holdouts/1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF/c/runmap.cpp
    ./runmap check 30000000; ./runmap run 60; ./runmap losses 1 200000 20000 7 150

Next: what stands left of the block before the visits that take 6 cells, and how the machine builds it.

## One bound that would settle the machine (27 December 2026)

Count all cells that a left part takes from the block over all later visits together (gains of 4 a visit taken off).

- **What would be enough** (`lean/LossBound.lean`, `lean/LossBoundRun.lean`): `never_halts_of_loss_bound` proves that if a left part of n
  cells without `00` never takes more than 3n/11 + 1000 cells, the machine never halts from blank tape. The left part may be any
  tape, so nothing about the real run has to be shown: at step 2.2·10^10 the block has 124,737 cells and the left part 453,692.
  The ratio is 0.244, 0.268, 0.276 and 0.277 at visits 12,800, 51,200, 204,800 and 819,200, and 0.278 at 1.5·10^15 steps. **The
  bound (`LossBound`) is not proved.**
- **What was found** (`c/total_loss.cpp`). All left parts of up to 30 cells: at most 7 cells lost. Repeated words of up to 28 cells
  (70,959 words): at most 3 cells for each 17 (runs `1 2 3 1 5`, 3k - 1 cells for k copies). Irregular tapes, by random search: 19 from 60
  (`3 5 3 5 2 2 1 2 6 2 2 3 6 2 1`), 22 from 70 (`4 2 1 3 1 1 1 1 1 1 1 1 2 2 5 2 4 2 3 1 5 2 1`), 32 from 160, 42 from 240. All are
  within n/4 + 5. The search is weak for long tapes: for 240 cells it only reaches what repeated words of the best kind give.
- **What failed.** A search that builds the tape as the head reaches it does not get past 24 cells lost: the head first runs down the
  whole new part and the losses come afterwards, so good beginnings cannot be told from bad ones. An exact rule by an automaton
  that reads the far part: the far parts of up to 16 cells (1,597) already behave in 538 different ways in front of 300 near
  parts, and the number grows by about 1.4 a cell.

An earlier section says that a bound in step with the length would not be enough, from losses of 0.3 to 0.4 cells a cell. Those were
tapes of 20 to 80 cells, where a constant part of about 5 cells counts for much.

    g++ -O2 -march=native -o total_loss holdouts/1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF/c/total_loss.cpp
    ./total_loss all 24; ./total_loss words 18; ./total_loss ratio 50

Next: prove `LossBound`, or find a family of tapes that takes more than 3 cells in 11.

## Prices from finite automata do not prove the bound either (27 December 2026)

Tried: prove `LossBound` by a weighted automaton. One automaton reads the tape left of the head from its far end, one reads the tape right of
the head from the block. Each cell has a price of 0 or more given by its automaton state and symbol, and each situation at the head has a
number. If every move raises the total by no more than the block grows, the largest price bounds the loss per cell of tape. Whether such
prices exist is a linear program. Moves off the blank left end are left out, so the test is easier than what a proof needs.

- **No prices exist** when both automata remember the last 2 to 7 cells, nor for 14 pairs of growing automata, the last with 213 and 293
  remembered words of up to 13 and 15 cells and 46,303 situations. The verdicts are exact: for each pair the program finds a combination of moves,
  counted in whole numbers, that uses up no kind of cell, returns to where it started and still takes cells from the block.
- **What a finer automaton gains.** The best such combination takes one cell from the block per 16, 18, 18.5, 56, 60.2 and 62.3 moves for 2 to 7 cells,
  and per 93.7 for the largest pair. The number grows but gives no sign of a limit at which prices appear.
- **What this does not say.** The combinations live in the finite description. They need not be the run of any tape, and if `LossBound` holds they
  are not. So the bound may be true; this kind of proof fails for every automaton that remembers no more than the ones tried.
- 843,826 steps of the real run (up to step 1,200,000, more than 25 cells from the left end and well before the block) use only listed moves.

      python3 py/automaton_prices.py window 6       # 5 s, needs scipy
      python3 py/automaton_prices.py refine 45      # 1 minute

## Keeping only tapes the machine really makes does not help such prices (27 December 2026)

The search above allows every left part without `00`. A smaller set of tapes that contains the real run allows fewer moves, so prices might
exist there. Tested from below: `c/real_moves.cpp` records the local moves that the run from blank tape really makes in 10^9 steps, the left
end included, and `py/real_prices.py` asks for prices that pay for those moves alone. Every set that contains the run allows at least these.

| cells remembered on each side | kinds of move in the run | moves per lost cell |
|---|---|---|
| 4 | 972 | 18.0 |
| 6 | 4,509 | 55.0 |
| 8 | 19,818 | 63.5 |
| 9 | 40,959 | 116.4 |
| 10 | 83,629 | 133.7 |
| 11 | 167,498 | 174.8 |
| 6, and parities | 54,085 | 74.9 |
| 8, and parities | 241,041 | 82.4 |

- **No prices exist in any row**, each time with a combination of moves in whole numbers as the reason. The parities are those of the number of
  1s and of the number of places where a 0 follows a 1, counted from the far end on the left and from the block on the right.
- So **no choice of a set of tapes helps** while the price of a cell and the number of a situation depend on this much memory only. The set
  itself could only help by giving the numbers a longer memory.
- **A short run misleads.** With 10 cells and only 3·10^8 steps prices do exist (80,415 kinds of move). New kinds of move still turn up at the
  end of the run of 10^9 steps, so prices found this way for a longer memory would prove nothing by themselves.
- `LossBound` stays open. The combinations put together moves from different times of the run, so they do not show that the bound is false.

      g++ -O2 -march=native -o real_moves c/real_moves.cpp
      ./real_moves 9 1e9 moves.txt && python3 py/real_prices.py moves.txt             # 20 s, needs scipy
      ./real_moves 6 1e9 moves.txt parity && python3 py/real_prices.py moves.txt      # 20 s

Next: a price that depends on more than the cells near by, for example on how often the head still has to pass a place.
