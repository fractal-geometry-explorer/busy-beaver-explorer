# The twin runs differ only at the right end (25 December 2026)

X is `1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE`, Y is `1RB1LB_1LC0LD_---1LD_1RE0LA_0RF1RD_1RA1RE`: one table, two start states. States below are X's.

**Proved (Lean, kernel only, [`../lean/Twin.lean`](../lean/Twin.lean)).** After 1,598 steps of X and 447 steps of Y both heads are at the
left end in the same state, and the tapes agree except for the last cells at the right end. That pair of ends is one of
six (`rows`). When the head enters such an end from the left in the expected state (A for four of them, F for two),
both machines come out over the same cell in the same state and leave the next pair of the cycle (`visit_ok`). Hence

* `halts_iff_of_good`: **if** X always enters its right end in the expected state (`GoodArrivals`), X halts from blank
  tape if and only if Y does;
* `halts_iff_or_bad`: with no condition, the two halt together or X has a wrong arrival.

**Not proved: `GoodArrivals`.** It speaks of X's run alone. So the pair is not yet known to be one question.

**Computed (trusted C++, `joint.cpp`).** One joint run of 2·10^10 steps outside the ends (X at step 20,007,859,238, Y at
20,002,123,127): no halt, 55,860 arrivals, all in the expected state, 9,310 for each of the six ends. Start file: the two lines
`1598 01111111110111111100101001010010100101001010111111101111111011111011111111` and
`447 01111111110111111100101001010010111111`.

**Control.** Agreement of visit depths alone means little: with the last 1,000 of 3,692 cells replaced by random ones, X's own run still matches
depth and state in 93% of the next 600 left-end visits, as well as the true pair does (same score to three decimals for up to
300 cells). What only the true pair does is keep the *whole* tapes equal up to the last 60 cells, at 600 of 600 visits;
with random ends that is about 6% at best, because the difference spreads inward. Tapes with the same tokens shuffled match 24% to 34% of visits.

**Why it holds in the runs.** Next to the right end the tape is a clean zone, periodic with period exactly 41 cells (seen with the head to its left).
The end adds 16 cells per cycle of six arrivals, and the zone grew from about 1,270 to 4,060 cells in the first 2,100 arrivals counted. A sweep that
crosses the zone always arrived in the right state in these tests, so only the zone's left edge matters.

**Tried and failed: a finite argument at the zone's edge** (an adversary may send the head in from the left in any way).

* Keeping only the last e cells left of the zone: for e = 8, 12, 14, 15 every one of the 205·2^e edge states is reachable or was allowed, and the adversary
  eats about 2 clean cells per visit without limit (exhaustive value iteration, 160 visits).
* Beam search for larger e (not exhaustive, 480 visits): losses keep growing for e up to 40, slowly at e = 60 (46 cells), and stop at 30 cells for e = 100.
  So the proof has to remember about 50 cells or more (but see the next section).
* For e = 6 to 12 no two edge states behave alike (bisimulation quotient = all states), so merging states does not shrink the list.
* Window closures (left 4 to 12, right 4 to 16 cells) and a pushdown closure with the right part exact and a left window of 2 to 10
  cells all reach a wrong arrival.


## Which signals can the left part send? (trusted computation)

Cut the tape at a fixed cell. A *signal* is a pair (state in which the head leaves over the cut, state in which it comes back).

* **The signals form a small regular language.** Take d cells with any content, and let anything happen further left. The signal sequences seen
  at the right edge of these d cells are accepted by a minimal automaton that is the same for d = 3 and every larger d: 5 states, 75 edges
  (`signals.cpp`; each step uses only the previous automaton, so two equal ones in a row settle all larger d).
* **This language alone cannot protect the zone.** A beam search with full memory right of the cut finds allowed sequences that lead to a wrong arrival:
  50 signals for a clean zone of 50 cells, 266 for 60, 2,629 for 80, 4,899 for 100. So a proof that treats the left part as "any allowed signals" is impossible at least up to 100 clean cells,
  and longer zones only took longer. This replaces the edge argument above: it does not fail for lack of memory alone.
* **No real tape sending one was found.** A layer-by-layer construction (fewest visits for each next cell) multiplies the number of signals by about 1.5 per cell and runs away. This says nothing about the
  sequences: the same construction runs away for the single signal `BA`, which real tapes do send. (An earlier version of this page read it as a cost.)
* **Real left tapes did little harm in the searches.** With the left cells chosen when first read and nothing free, beam searches took at most 37 cells from a zone of 60 and 28 from a zone of 90.
  A zone of 40 was broken, by a left part with many 0s in a row, which X's run never has. These searches are not exhaustive and often got stuck early.

## Weights on several signals at once (trusted computation)

The hope was a weight on signals whose sum grows by a factor above 1 for each cell further left, up to a bounded potential. That would bound what a finite tape can send.

* **No useful weight.** With weights on 1 or 2 consecutive signals (75 and 352 weights) the program gives the zone-breaking sequence for 80 cells and the normal signals of the clean zone no positive weight, for every factor tried from
  0.7 to 1.3; for 3 consecutive signals (4,915 weights) the same at factor 1.02. What is left (0.0008 per signal) is a boundary effect of a sequence of 2,609 signals.
* **The threshold is about 0.6823** for 1 and for 2 signals (measured on a random allowed sequence, weights on 3 signals not measured). This is 1/1.4656. It matches a count: with nothing further left, the longest signal sequence d cells can send is
  1, 3, 6, 11, 19, 30, 46, ..., 10,786, 15,810 for d = 1..22 (`realtape.cpp`), and the last ratio is 1.4658. So visits may shrink by a third per cell to the left, and a bound on the number of signals is
  exponential in the number of cells.
* **Short rules do not help.** The smallest set of rules on m consecutive signals that contains a silent left part and is closed under adding a cell is, for m = 1 to 4, every word the 5-state automaton allows. m = 5 and 6 were not finished.
* **Deeper tapes send more.** Of the allowed words of n = 1, 2, 3, 4 signals, tapes of 10 cells send 80%, 33%, 9%, 2% and tapes of 21 cells 95%, 61%, 25%, 9%, still rising. This suggests, without proving it, that deep enough tapes send every allowed word,
  zone-breaking ones included. The zone-breaking sequence for 50 cells fails after 4 of its 50 signals on every tape of up to 30 cells.
* **The rule that no 0 0 occurs left of the head changes nothing**: with it, the automaton again has 5 states and 75 edges and still accepts all three zone-breaking sequences tested.

If deep tapes do send every allowed word, no argument that holds for all left parts can prove `GoodArrivals`: it would have to use the actual tape of the run.
