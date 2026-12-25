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
  So the zone seems safe against every left part, but the proof has to remember about 50 cells or more.
* For e = 6 to 12 no two edge states behave alike (bisimulation quotient = all states), so merging states does not shrink the list.
* Window closures (left 4 to 12, right 4 to 16 cells) and a pushdown closure with the right part exact and a left window of 2 to 10
  cells all reach a wrong arrival.

What a proof needs is a restriction on which arrivals the left part can send, not a longer window.
