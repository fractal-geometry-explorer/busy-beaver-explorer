# 1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---

bbchallenge id 32883. Open. An exact **ternary counter**, least significant digit at the left end, whose digits are
pairs of long runs of alternating cells; each trip of the head from the left end and back adds one. The increment is
proved in Lean for every carry depth (kernel). When a run that the counter keeps shrinking runs out, a *transfer*
moves a long run to the right end, two cells per shuttle of the head; the shuttle is proved in Lean for every tail
and any number of shuttles (kernel), and so are the events at a run boundary. Not proved: the transfer as a whole
(it nests) and an invariant. Tapes with the residues of a real configuration but short runs do halt, so the
invariant must bound lengths from below; see "Why the gap does not close yet".

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RA |
| B | 1LC | 0RE |
| C | 0LD | 0LB |
| D | 1LA | 1LF |
| E | 1RA | 0LF |
| F | 1LC | --- |

## The tape as runs

Cut the tape into maximal runs of alternating cells (`0101...` or `1010...`): two neighbouring runs meet at a
doubled cell, `00` or `11`. So the tape is a list of run lengths, and the cells follow from the lengths (the first run
starts with 0). At the start of a trip (A at the left end of the visited tape) name the runs

    r0 r1 | x1 y1 | x2 y2 | x3 y3 | ...

Digit 0 is (r0, r1), digit k is (x_k, y_k). Its value is read from the lengths **mod 4**:

| value | digit 0 (r0, r1) | digit k (x_k, y_k) |
|---|---|---|
| 0 | (0, 3) | (2, 3), or (3, 3) while a decrement is pending |
| 1 | (2, 2) | (0, 2), or (1, 2) pending |
| 2 | (3, 1) | (1, 1), or (2, 1) pending |

("Pending": after digit k changes, x_k is one cell longer than the reading until digit k-1 next goes from 0 to 1,
which takes that cell; see the last row of the next table.) For example at step 10,000,025,550 (trip 30,932) the runs
are `82476 16507 | 82426 3897 | 36473 2653 | 33442 423 | ...`: digits 0, 2 (pending), 2, 0. Three trips later
(step 10,000,951,218) digit 0 has gone 0, 1, 2 and carried; the carry passed digits 1 and 2 and stopped at digit 3:
`82484 16511 | 82423 3899 | 36471 2655 | 33441 426 | 74 75 | ...`.

## One trip

Going right, A flips every cell it passes (`a_right`, `01 01` -> `10 10`); going left, B and C carry the pattern
one cell along (`b_left`, `c_left`). Every trip adds one to the counter:

| digit | change | runs |
|---|---|---|
| 0 | 0 -> 1 | r0 + 2, r1 + 3, x1 - 1 |
| 0 | 1 -> 2 | r0 + 5, r1 - 1 |
| 0 | 2 -> 0, carry | r0 + 1, r1 + 2 |
| k | 2 -> 0, carry | x_k - 2, y_k + 2 |
| k | 1 -> 2 | x_k + 2, y_k - 1 |
| k | 0 -> 1 | x_k - 1, y_k + 3, x_(k+1) - 1 (this is the pending decrement) |

A carry is a bounce: B meets the `00` at the start of x_k, goes back over y_(k-1) to the end of x_(k-1), turns
(B on a 1) and runs on through digit k. Where the carry stops the head turns and goes home; the left end grows by 4
cells per trip. The run lengths change by small steps, so the digit values stay readable; over one cycle of digit k
(3^(k+1) trips) x_k loses 4 cells and y_k gains 4; r0 gains 8 and r1 gains 4 every 3 trips.

## What is proved (Lean, kernel only, `lean/Counter.lean`)

The pieces of a trip, each for all lengths and every tape around it (`py/counter.py` writes them from
`tools/py/bbtools/symtm.py`):

| theorem | what | steps |
|---|---|---|
| `inc0` | digit 0 from 0 to 1: `0^inf A> (0101)^a+1 (1010)^b+1 101 10 R` | 8a+8b+26 |
| `inc1` | digit 0 from 1 to 2: `0^inf A> (0101)^a+1 01 (1010)^b+1 10 R` | 8a+16 |
| `out0` | digit 0 at 2, the carry leaves it | 4a+4b+12 |
| `carry` | the carry passes a digit at 2, `(0101)^c+2 0 (0101)^d+1 0` (e: the previous digit's d) | 4c+4d+8e+26 |
| `absorb1` | the carry stops at a digit at 1, `(0101)^c+1 (1010)^d+1 10` | 8c+12e+26 |
| `absorb0` | the carry stops at a digit at 0, `(0101)^c+1 01 (1010)^d+1 101`, next digit `10...` | 8c+8d+12e+44 |
| `home` | going home over a passed digit | 4c+4e+14 |
| `home0` | going home over digit 0; the left end grows by 4 | 4a+10 |

and chained by induction over the list of digits the carry passes: `carry_chain`, `home_chain`, and the whole trip
for **every carry depth** at once, `trip_stop1` (the carry stops at a digit at 1) and `trip_stop0` (at a digit at 0).
With `inc0` and `inc1` that is every kind of trip in the regular regime, with the exact tape after it and the exact
step count. The run-length table above is read off these statements (checked for random parameters by direct
expansion).

The minimum lengths these theorems need: r0 >= 7 and r1 >= 5 (or as in `inc0`, `inc1`), x_k >= 9 and y_k >= 5 for a
digit the carry passes, x >= 4, y >= 6 (stop at 1) or x >= 6, y >= 7 and the next digit starting `1 0` (stop at 0).

## How much of the run that covers

`py/rsim.py` is the machine on a run-length tape with the three proved sweep moves; it agrees with a plain cell
simulator on the step of all 17,669 trip starts in the first 4·10^9 steps. Classifying every trip start in the first
3·10^12 steps (726,270 trips): 725,254 (99.86%) are one of the four proved kinds (242,079 `inc0`, 242,079 `inc1`,
120,552 stop at 0, 120,544 stop at 1; `py/classify.py`). The other 1,016: the carry reaches the right end (98), a
run is too short for the theorems (269), or a digit has residues outside the table (648), and one is the first trip.
They belong to the irregular events of the next two sections.

## The events at a run boundary (Lean, kernel, `lean/Transfer.lean`)

Both passes flip every cell they cross (going right A0→1, B1→0, E0→1, A1→0; going left B0→1, C1→0), so the list of
runs changes only where the head turns or crosses a boundary going left. Write e for the number of cells of a run
that A crosses starting on a 0 (the run's length, minus one if the run starts with a 1, which A just erases). For
every surrounding tape:

| theorem | going | case | what happens |
|---|---|---|---|
| `loc_pass0` | right | e = 0 mod 4 | A takes the first cell (a 1) of the next run and goes on |
| `loc_pass3` | right | e = 3 mod 4 | A starts afresh on the first cell (a 0) of the next run |
| `loc_turn1` | right | e = 1 mod 4 | the head turns; the run is 1 longer, the next run 1 shorter |
| `loc_turn2` | right | e = 2 mod 4 | the head turns; the next run loses its first cell |
| `loc_cross` | left | B on a 0 with `0 1 0 1 0` to its left | the head goes on; the doubled cell moves 2 cells left |
| `loc_bounce` | left | C on a 1 with a 1 to its left | the head turns right (this is the carry's bounce); the left run loses its last cell |
| `loc_halt`, `loc_halt_stops` | left | B on a 0 with `1 1 0` to its left | F reads a 1 three steps later: **halt** |

The last line is the only way to halt: a run `1 0` of length exactly 2 between a `11` and a `00`, met from the right.
(Left runs of length 1 and 3 before a `00` behave differently again and are not in the table.)

## Transfers

x_k loses 4 cells per cycle of its digit, so it runs out. When a carry arrives at a digit whose x-run is down to 2
cells, the bounce does not go through: the head **shuttles** between the right end of y_(k-1) and the right end of
the tape. Example, the trip that starts at step 22,430 with `187 97 2 31 25 7 7` (`py/runs.py trace "187 97 2 31
25 7 7"` prints every turn):

    186 97 1 [A] 33 24  7  7        first shuttle: A enters the tail on a 1, i.e. with the phase shifted by one
    186 95 1 [A] 36 23  7  7        each shuttle takes 2 cells from the run 97 ...
    186 93 1 [A] 36 26  6  7        ... and turns at the first run of the tail that is not yet "saturated"
    186 91 1 [A] 36 29  5  7
    186 89 1 [A] 36 29  5  7  7     the right end makes a new run
    186 87 1 [A] 36 29  5 10  6
    186 85 1 [A] 36 29  5 13  5
    186 83 1 [A] 36 29  5 13  9     saturated: from here on only the last run changes, + 4 per shuttle
    ...
    186  1 1 [A] 36 29  5 13 173
    186 43 27 5 13 177               next trip start: the run 97 is gone, the digits are paired anew

(`[A]` stands for the head's cell, a 1, which is the first cell of the run written after it; the `1` before it is
a single 0 cell.) A run of the tail is
**saturated** when it starts with a 1 and its length is 1 mod 4 (`1 (0101)^a`): by `loc_pass0` A crosses it and
arrives at the next run in the same way. A run that starts with 1 and has length 2 mod 4 turns the shuttle once
(`loc_turn1`) and is then saturated (length + 3, the next run − 1); length 3 mod 4 takes two shuttles. At the right
end `7` becomes `7 7`, `10 6`, `13 5`, `13 9`, and then grows by 4.

**The shuttle lemma (Lean, kernel).** For every list of saturated runs `1 (0101)^(a_i+1)` (each at least 5 cells),
every last run `1 (0101)^z`, every m and every tape L to the left:

    L (10)^m 0 A> 1(0101)^(a_1+1) ... 1(0101)^(a_n+1) 1(0101)^z 0^inf
      -->  L 0 A> 1(0101)^(a_1+1) ... 1(0101)^(a_n+1) 1(0101)^(z+m) 0^inf

in exactly m (2S + 8z + 8) + 4m(m − 1) steps, S the total length of the n runs: 2m cells leave the moved run, 4m
arrive at the right end, nothing in between changes. `shuttle` is one shuttle (pieces `sh_right`, `sh_end`,
`sh_left`, `sh_turn`, chained by induction over the list in `right_chain`, `left_chain`, with the re-bracketing
`back_runs`); `shuttles` is the induction over m and `scst_eq` the step count. `py/transfer.py` writes the file.
Against a plain cell simulator: 200 of 200 random cases; five mutated statements (wrong z, step count, m, a longer
run, an unsaturated run) fail in 40 of 40 cases each (`py/validate.py`); in the real run the shuttle from step 1948
to 2156 of the trip above (runs 37 29 5 13, z = 4) takes 2·84 + 32 + 8 = 208 steps.

What is **not** a theorem: the shuttles before saturation as one rule for an arbitrary tail, the first and the last
shuttle (how the transfer is entered and how the digits are paired afterwards), and these complications, all seen
in the real run:

* **Transfers nest.** A shuttle of an outer transfer can turn at an inner run and become a complete inner
  transfer. Trip 2,225,395 (it ends at step 23,871,965,983,406) starts `... 93 109 2 31 21614 4 13 2824993`: the
  outer transfer moves the run 109 (about 55 shuttles); after five of them an inner transfer moves all of 21614
  (10,807 shuttles); then the outer one finishes, its last 44 shuttles saturated.
* **Merges.** A carry that arrives at an x-run of 1 cell joins three runs: `340 39 1 201 9 217` → `342 243 9 217`.
* After a transfer the pairs (x_k, y_k) have residues outside the table above (`186 43 | 27 5 | 13 177`) and return to
  it within a few carries. Over the first 10^14 steps the pairs take 14 of the 16 residue classes mod 4, and digit 0
  is at (2,3) or (3,2) for 16 trips each.

**The right end is the same counter one level deeper** (observed). The runs after a freshly deposited run go
through exactly the states the whole tape went through from the start: after trip 143 (`378 239 519`) the runs after
position 3 are `7`, `7 7`, `6 7`, `11 5`, ..., the first 125 states of the runs after position 1 from trip 1 on;
the same holds after position 5 from trip 571 (69 states) and after position 9 from trip 7,088 (35 states), three
times slower per level. So there is no separate right-end mechanism to describe; what is missing is the transfer.

## Do nearby tapes halt? Yes

The method of the sibling proofs (keep long counts free, track remainders, close the set) starts with this test.
`py/runs.py` builds a trip start from a list of run lengths (checked against the real run: 14,387 consecutive trip
starts, same next list and step count).

| change to a real trip start | tapes that halt |
|---|---|
| one run ± 2 (not the last two runs) | 90 of 2,510 (3.6%) |
| one run ± 1 (shifts the phase of everything to its right) | 74 of 1,698 (4.4%) |
| one run ± 4, ± 8, − 12, ± 40 | 1 of about 10,000 (a run of 5 cells cut to 1) |
| every run ≥ 8 replaced by a random length of the same residue mod 4, 8 to 56 | 0 of 1,834 |
| every run ≥ 4 replaced by the *smallest* length ≥ 4 of its residue | 20 of 2,692 |
| the same with 5 / with 6 (first 6,000 trips) | 13 of 3,114 / 2 of 3,463 |
| the same with 6 / 8 / 10 / 12 / 16 (all 14,388 trips of the first 10^9 steps, `py/minimal_test.py`) | 3 of 7,119 / 0 of 9,155 / 0 of 9,908 / 0 of 10,513 / 0 of 11,209 |

(Each tape is run for 20,000 to 100,000 moves of the run-length simulator, a move being a step or a whole sweep
of a run; "does not halt" means within that budget.) So the residues mod 4 are essential, and the lengths are
almost, but not quite, free: tapes with exactly the residues of a real trip start halt when several runs are at
their smallest values at once. With every long run at 8 to 11 cells none halted. Two examples, confirmed step by step on
a plain simulator (`py/validate.py`):

* `6 6 4 6 5 5 5 5 6 7` (the real `3106 1606 56 506 429 93 5 29 26 7` shortened) halts at step 5,943 after 27
  trips. Several x-runs are down to their minimum together, so transfers at different levels follow each other
  closely; one of them moves a run of only 13 cells, ends before the tail is saturated and leaves a last run of 5
  cells; later carries shrink it to 2, and the next transfer meets `... 18 2` and halts.
* `6 6 2 7 9 6 6 7 7 7 5` (the start of the real transfer at trip 2,205, `5870 1790 2 511 3425 326 110 39 23 11 5`,
  shortened) halts at step 1,005. With the real lengths elsewhere it halts only if the moved run 1790 **and** the
  run 326 are both cut to 6 cells; 10 cells for either is enough to avoid it.

A tape built from the digit table above alone can halt as well (`py/small_halts.py`: 56 of 3,456 two-digit tapes
at short lengths, the smallest `4 7 1 6 2 7`, which has an x-run of a single cell; none of 729 one-digit tapes).

## Why the gap does not close yet

1. **No invariant on residues alone.** A closed set of the kind "these residue patterns, all long runs free" does
   not exist in the simple form: the shortened tapes above have the residues of real trip starts and halt. An
   invariant has to bound lengths from below, and the bound is not a constant per run: in a transfer the moved run
   must outlast the saturation of the tail, and the number of shuttles that takes grows with the tail (up to 2 per
   run, plus whole inner transfers).
2. **A regular invariant did not stabilise.** Abstracting each run to its length if shorter than 8 and to its
   residue mod 4 otherwise, the set of windows of 3 consecutive runs at trip starts has 263 members after 10^14
   steps; new ones still appear at 1.4·10^12, 1.6·10^12 and 3.9·10^13 steps, each time a transfer happens in a new
   phase. A closed-tape-language search on windows of K runs (`py/closure/runcps.py`; the automaton format of
   `tools/lean/TM/CTL.lean`) reaches a halting abstract configuration for K = 2, 3 (thresholds 4 to 8) and
   exceeds 3 million configurations for K = 4: windows of runs forget which phase the far part of the tape is in.
3. **What holds in the real run** (`py/monitor.py`, every trip of the first 10^14 steps, 3,153,668 trips, 7
   minutes): no halt; D reads a 1 with a stretch of 2 cells 218 times and of 3 cells 21 times, never of 1; there
   are 168 transfers or nested levels of transfers with at least 3 shuttles, and every one ends with saturated
   shuttles (condition Q: at least 6, in the 84 replays of the first transfer `31 17 2 7`, which has 9 shuttles; at
   most 20 unsaturated shuttles in a level, 60 in one level that contains two inner transfers). Heuristically the moved
   runs are long because a y-run gains 4 cells per cycle of its digit while the x-run to its right, three times
   slower, has to lose all of its cells before the transfer happens.
4. **What a proof needs.** (a) The transfer as a rule: the shuttles before saturation are a second counter-like
   action on the tail (each shuttle changes one run by the `loc_` rules above), including nesting and merges, and the
   entry and exit; (b) the regular trips for the residue classes that occur after a transfer (the 648 trips above);
   (c) an invariant that says which lists occur, with the lower bound of point 1 in it, i.e. a statement that
   relates the length of each y-run to the size of the tail behind it; (d) its preservation by all of these. The
   self-similarity of the tail suggests an induction over levels. None of (a) to (d) is done; the smallest
   counterexamples show that (c) cannot be dropped.

Can the real run reach one of the halting tapes above? Not by anything seen: they need two or more long runs at
5 to 13 cells at the same time, while in the real run the moved run of every transfer of the first 10^14 steps is at
least 2·(unsaturated shuttles) + 12 cells long and the larger ones are thousands of cells long. That is evidence,
not a proof.

## A much deeper exact run, and which tapes are safe (27 December 2026)

**No halt in the first 10^79 steps** (`c/deep.cpp`, 900 seconds; before: 1.25·10^15). When the head steps left onto a long
run, everything to its left is one call: the program works it out once with the lengths of the long runs as symbols and
keeps the answer as a linear map on the lengths, with the lower bounds under which it holds. Repeats inside a call are
replayed on symbols and jumped only as far as the bounds allow. Nothing is estimated. At the end the tape has 152 runs.
Checks: its points up to 2·10^11 steps are those of `py/rsim.py` (all 1,358), and on random tapes it halts at the same
step as `py/rsim.py`, or neither halts (`py/deep_check.py`: 3,000 of 3,000, 445 of them halting).

**Forgetting the long lengths** (`c/resample.cpp`). Every run of at least L cells gets a new random length with the same
remainder mod 4, again at every single move, as short as L itself half of the time. Runs shorter than L stay exact.

| L | random tapes (all runs at least L), 10,000 each, 60 trips | from blank tape, 20,000 tapes, 100 trips |
|---|---|---|
| 8 | 61 halt | |
| 10 | 10 halt | |
| 12 | 1 halts | 0 halt |
| 14 | 0 halt | |
| 16 | 0 halt (also 0 of 1,500 over 2,000 trips) | 0 halt |

These are random choices. With the worst choices a halt is reachable from blank tape for L = 8, 12 and 16, so this
description does not suffice for a proof: see "Remainders of long lengths are not enough" below.

**What has to be remembered** (`c/places.cpp`). Give each run of the list a *place*: the state of one fixed 39-state automaton
that has read the remainders mod 4 of the runs before it, and the next K runs. Collect the places seen in 160,000 trips from
random long tapes, then build random lists using only places that were seen. With K = 1, 19 of 36,835 such lists halt,
with K = 2, 3 of 36,353, and with K = 3 none of 39,200.

**The search for a closed set.** `c/both_sides.cpp` looks for a set of tapes that is closed under the machine and has no
halt: the nearest run on each side of the head is kept, the runs beyond only as the state of an automaton, and a halt in
the set yields a new test that splits a state. Later versions, not kept here, learned several thousand tests and passed 90 million
cases in a round. None closed. The next section says why.

## Remainders of long lengths are not enough (27 December 2026)

`c/reach.cpp` lists all tapes that can be reached from blank tape when a run of T or more cells is known only by its
remainder mod M, as long as the tape has at most R runs (counted at trip starts and wherever a run has a choice). At every move such a run may have any length of at least T with
that remainder, so it can also become short at any moment. Nothing is merged and nothing is random.

| T | M | R | result |
|---|---|---|---|
| 8 | 4 | 10 | 53,588 tapes, no halt |
| 8 | 4 | 11 | **halt** |
| 12 | 4 | 12 | 1,664,855 tapes, no halt |
| 12 | 4 | 13 | **halt** |
| 16 | 4 | 14 | 59,058,309 tapes, no halt |
| 16 | 4 | 15 | **halt** |
| 20 | 4 | 17 | out of memory, not decided |
| 8 | 8 | 12 | **halt** |
| 12 | 12 | 14 | **halt** |

For the first four halts the program wrote down a way there (2,168, 8,079, 49,687 and, for M = 8, 40,339 tapes), and
`py/way_check.py` checked every step of it with the plain simulator `py/rsim.py`. The row M = 12 rests on `c/reach.cpp` alone.
From the start states of the three companion machines the count for T = 8 is the same up to 4 tapes, with the same 13 halts.

**What this rules out.** A set of tapes that contains the blank tape, is closed under the machine, and sees a length of T or
more only through its remainder mod M contains a halting tape, for the pairs (T, M) in bold and for every smaller T and
every divisor of M. A finite automaton sees every length in this way for some T and M. So no automaton with T and M in this
range proves that the machine never halts. The number of runs needed grows by 2 when T grows by 4, which
suggests that a halt is reachable for every T, and that no finite automaton works at all. That is a guess from three values.

It does not say that the machine halts. The real run has one fixed length at a time, and these ways change lengths about
once every few moves.

**Where the halts come from.** In the three ways for M = 4 the last trip starts with an x-run down to 2 cells, so a transfer starts, and with the last run of the
tape at 2 cells too. The length of the moved run is not what decides. The next section has halting
tapes in which it can be as long as one likes, as far as tested.

## A bound that grows with the number of runs behind (27 December 2026)

Can the remainders be repaired by a bound that grows? `c/trips.cpp` lets a run with c runs to its right count as long
only from T(c) = P c + Q cells (rounded up to a multiple of 4, at least 8), and keeps the remainder mod 4 of a long run. Lengths are chosen
anew before each trip, not at every move: every long run gets 100 extra cells, except at most one, which gets the shortest length
allowed. All these choices are tried, for tapes with at most R runs at trip starts.

| T(c) | R | result |
|---|---|---|
| 8 | 9 | **halt** |
| 12 | 11 | 225,063 tapes, no halt |
| 12 | 12 | **halt** |
| c + 4 | 10 | 24,727 tapes, no halt |
| c + 4 | 11 | **halt** |
| c + 8 | 13 | 4,118,106 tapes, no halt |
| 1.5 c + 4 | 16 | **halt** |
| 2 c + 4 | 15 | 71,533,122 tapes, no halt |
| 2 c + 4 | 18 | stopped after 85,000,000 tapes, no halt so far |
| 2 c + 8 | 12 | 1,129,802 tapes, no halt |
| 2 c + 8 | 18 | stopped after 85,000,000 tapes, no halt so far |
| 3 c + 8 | 11 | 1,691,328 tapes, no halt |

`py/trip_check.py` replays the ways to all four halts (228, 1,956, 412 and 42,159 trips) on the plain simulator `py/runs.py`.

**What it says.** Bounds c + 4 and 1.5 c + 4 are too weak: a proof that knows no more than them fails. For 2 c + 4 the
search is complete up to 15 runs and finds nothing. That is not a proof: the number of runs grows without end, the real tape has 16 runs after 400,000 trips,
and the slower bounds also failed only at 11 and 16 runs. So a steeper bound may only fail later.

**Why the bound helps at all.** The three halts with T = 8, T = 12 and T = 1.5 c + 4 come from the runs `111 109 2 111 110 2`,
`115 113 2 115 115 115 114 2` and `119 117 2 11 113 109 109 110 2`. Each halts within that trip for every length of the moved run
(the second) with the same remainder from 5, 9 and 17 cells up to 137. So these tapes are lost because of
the remainders, whatever the lengths. An invariant has to exclude such tapes, remainders included. A bound on the lengths does so only by making the runs count down for longer.

**A property that fails alone.** In the first 400,000 trips the sum of two neighbouring runs is always at least 4 c + 9, where c is the number of runs
behind the pair (the first run is left out). Random tapes with this property still halt in 5 to 7% of the cases
within 400 trips, and most lose the property.

## Short runs at the same time: a better rule (27 December 2026)

**Steeper bounds.** `c/hunt.cpp` makes the same choices as `c/trips.cpp` but follows tapes with a short last run first.
It finds a halt for the fixed bound T = 20 (tapes of at most 19 runs, 46,968 trips) and for T(c) = 1.75 c + 4 (at most 22 runs, 84,451
trips); both ways were replayed by `py/trip_check.py`. For 2 c + 4 it found none in about 350 million tapes with up to 27 runs allowed.
Each slower bound failed once the tapes were long enough, so 2 c + 4 may fail too.

**The rule.** The halting tapes have several short runs inside at the same time, and the real tape hardly ever has. Call a run
*inner* if at least 4 runs lie to its right and it is not the leftmost one. Rule S: when an inner run gets below 8 cells, no
other inner run below 8 cells is less than 4 places away. Runs near the right end are free.

| allowed | R | result |
|---|---|---|
| T = 8, rule S | 17 | 5,556,118 tapes, **all seen, no halt** (`FULL=1`) |
| T = 8, rule S | 24 | stopped after 7,402,755 tapes (`FULL=1`) and 30,376,797 tapes (`FULL=0`), no halt so far |
| T = 12, at most 1 inner run short | 21 | 64,896,721 tapes, all seen, no halt (`FULL=0`) |
| T = 8, at most 2 inner runs short | 13 | **halt** |
| T = 8, at most 1 short run with 5 or more behind it, the others free | 13 | **halt** |

Under rule S the last run never gets below 4 cells. In the way to most halts found it counts down to 2.

**How complete the lists are.** A halt found is a real one. "No halt" is weaker: `c/trips.cpp` and `FULL=0` try for each trip only one
long run at its shortest length and all others 100 cells longer. `FULL=1` also tries lengths 4, 8 and 12 cells above the
shortest and two runs at their shortest at once, and reaches more tapes (84,136 instead of 66,253 for rule S and R = 12).
`FULL=2` adds three runs at once and more offsets, and reaches 85,729. So even `FULL=1` misses a few tapes, and the
"no halt" rows of the previous section, all with one run at its shortest, are lower bounds of the same kind.

**The real run.** `c/inner_short.cpp` followed it for 1,340,669,952 trips (28 runs). 168 times an inner run got below 8 cells in a trip that keeps
the number of runs, and rule S held each time. The closest case is a distance
of 4, once: `176515 63525 66753 19569 31249 7877 31701 1785 9 513 2374 115 3 23 7 195 5`. "At most one" does not hold, the
same tape breaks it. With 12 cells in place of 8, rule S fails (distance 2). After a trip that added a run, two short
inner runs once stood 2 places apart (`... 611 7 67 3 199 12040245 7 7`). The 3 has just become inner there, because a new run was
added behind it. The search allows this too, since it asks for the rule only when a run gets short.

**What this is worth.** It suggests to split the question in two. (1) No tape that can be reached under rule S halts, for any
number of runs and any lengths. This speaks of remainders and short runs only, so
a finite automaton may prove it. It is checked here up to 17 runs, for the lengths tried, and not proved. (2) The real run keeps rule S. This is a statement about
exact lengths. It is only observed. The runs grow with the depth, so close pairs should get rarer, but no proof is in sight.
Both together would show that the machine never halts.

## Where a run gets short: a tighter rule, and the search for an automaton (27 December 2026)

**Which lengths matter.** `c/short_contexts.cpp` followed the real run for 16.2 million trips and repeated each trip with
one run made 400 cells longer. The outcome changed only for runs of 8 cells (10 times), 9 cells (146 times) and 11 cells (twice), never for
12 to 63 cells and never for the leftmost run. So whether a run gets short in a trip was decided only by lengths of at most 11.

**The places.** The program also notes the neighbours of a run that gets short. An inner run did so only in 3 surroundings if one looks
at the direct neighbours, 11 with two runs on each side, and 19 with three. Runs near the right end add 13, 21 and 22 more. The lists
are **not complete**: the real run later used at least two more places (see the next section).

**The tighter rule.** A run of 8 or more cells may get short only in one of the listed surroundings (`data/ctx2`, `data/ctx3`). Otherwise lengths of 8 or more are
free up to their remainder mod 4. With `CTX=2 FULL=2` and `CTX=3 FULL=2`, `c/hunt.cpp` found **no halt** in 16.4 and 27.4 million
tapes with up to 22 runs, and the last run never got below 4 cells.

**An automaton.** The aim is a finite description of all tapes under this rule that no trip leaves and that holds no
halting tape. `c/rule_set.cpp` looks for one. Right of the head the tape is kept exactly, as a stack; left of it only a
class is kept, and the classes are learned from false alarms. Two things made it harder than expected:

- A halt can lie many trips after the mistake that causes it. The search now asks for more, that no trip starts with a last run of 3 cells or less.
- The front of the tape counts in base 3, so a run k digits deep is touched only after about 3^k trips. The tests now
  jump over whole cycles of this counter (compared with plain simulation on 26,402 tapes, no difference).

**No closed set yet.** After the jumps were added, the search had learned about 320 tests and 240 classes (two runs on each side) and 240 tests
and 180 classes (three runs) by 14:00 UTC, with 0.6 to 6 million cases per attempt. The number of classes still grows with every round.

**What a closed set would prove.** That the machine never halts from a tape that keeps the rule for ever. That the real run
keeps it is only observed, and would need its own proof.

## A simple rule for runs that get short (27 December 2026)

**Result first:** the rule of this section looked like a reason for never halting, but it is not. A halt under it exists, see "The rule does not exclude a halt" below.

**The lists were not complete.** The real run got a run short in a place outside `data/ctx2` in trips 22,746,719 and
164,442,593 (9 cells, two long runs on its left, a long run and then one of 5 cells on its right), and in another one in trip 22,858,256
(8 cells, second to last, right neighbour 6). A list of places seen so far can always miss the next one, so the rule should not be a list.

**The neighbour rule.** In a trip, a run of 8 or more cells gets short only if

1. its left neighbour is long (8 cells or more), and
2. its right neighbour does not have exactly 2 cells.

The leftmost run never gets short. Otherwise lengths of 8 or more are free up to their remainder mod 4, as before. All places seen in the real run obey this rule.

| allowed (`NEXT` of `c/hunt.cpp`) | result |
|---|---|
| both parts (`NEXT=1`), at most 12 runs, `FULL=2` | 134,096 tapes, **all seen, no halt** |
| both parts, at most 20 runs, `FULL=1` | stopped after 2,881,082 tapes, no halt |
| both parts, at most 30 runs, `FULL=0` | stopped after 12,256,835 tapes with up to 22 runs, no halt |
| only part 1 (`NEXT=2`) | **halt** after 273 trips, at most 10 runs |
| only part 2 (`NEXT=3`) | **halt** after 5,404 trips, at most 18 runs |

With both parts the last run never got below 4 cells (`LOW=1` would stop there). So neither part can be dropped. The halts were
replayed by `py/trip_check.py` (one with part 1, three with part 2).

**The real run keeps it so far.** `c/short_contexts.cpp` with a second argument tests every run of 8 to 255 cells that the rule does not allow
to get short: the trip is repeated with this run 400 cells longer and must end the same way. In the first 538,836,992 trips (30 runs)
121,711,241 such runs were tested and none changed the outcome.

**An automaton for a list, not yet for the rule.** The tapes were generated and a finite automaton was learned from them (Angluin's
method, words read from the right end) instead of being built from false alarms.

- For the first list (`data/ctx2`) this gave 151 states (`data/tapes151`). `py/tape_set_check.py` runs the trips cell by cell from tapes the automaton accepts: all 46,323
  with up to 11 runs, and 35,000 random ones with up to 50 runs. No trip left the set and none ended with a last run of 3 cells or less. This is a test, not a proof. The real run does leave this set, because the list was not complete.
- "Long" has to mean more than 8 cells there: a run that may not get short needs about 3 cells for every run behind it.
  With 2 c + 60 cells (c runs behind) one tape with 49 runs left the set, with 3 c + 20 it did not. The check uses 4 c + 60.
- For the neighbour rule an automaton with 363 states is closed for all tapes with up to 11 runs that it accepts. For up to 13 runs it already
  needs about 770 states and is not closed yet, so it is open whether a finite one exists.

### Is the rule an invariant? (27 December 2026)

**Not as stated.** `c/long_starts.cpp` takes 1,000 trip starts of the real run, replaces every long run by a random length (at least 16, 20, 24 or 28 cells) with the same
remainder mod 4, and follows each tape for 8,000 trips. In 254,993 tapes a run got short 5.0 million times. The rule was broken 16 times,
always near the right end: the left neighbour had 5 cells (14 times) or 6 cells (twice), as in `28001 5 [8] 1341`. No tape halted. So a tape with
only long runs can break the rule later, and a proof by induction cannot start from this version of it.

**A looser rule.** The left neighbour has at least 5 cells, and the right neighbour does not have exactly 2. All 5.0 million cases fit. `c/hunt.cpp` with
`NEXT=1 LEFT=N` asks for at least N cells on the left (`LOW=1`: a last run of 3 cells or less counts as a failure):

| left neighbour at least | result |
|---|---|
| 5 | no failure: 142,299 tapes with at most 12 runs, all seen (`FULL=2`); 1,486,823 tapes (`FULL=1`); 7,094,306 tapes with up to 22 runs (`FULL=0`) |
| 4 | no failure in 2,117,575 tapes with up to 19 runs (`FULL=1`) |
| 3 | no failure in 2,102,316 tapes with up to 19 runs (`FULL=1`) |
| 2 | the last run gets below 4 cells after 5,788 and after 6,817 trips (`FULL=1`, two searches) |

These searches are too shallow, see the next section.

**How close the real run comes.** In its first 192 million trips a run got short 253 times. The left neighbour had at least 13 cells each time.

One easy invariant holds, the number of runs of even length is odd, but it only says that the last cell of the tape is a 1.

### The rule does not exclude a halt (27 December 2026)

**There is a way to a halt that keeps the rule.** It starts at the first trip start of the real run, has 4,297,848 trips and tapes of at most 26 runs,
and a run gets short 11 times, in 9 trips. It keeps even the first, stricter form of the rule: each time the left
neighbour has 8 or more cells and the right neighbour does not have 2. All searches above stopped too early to see it.

`data/halt_way` lists the 9 trips and the short runs. `c/halt_way.c` replays the way cell by cell in 20 seconds: before every
trip each run of 8 or more cells gets the length 68 to 71 with its remainder mod 4, and the listed runs get 8 to 11. It checks the rule and ends in the halt. The
same happens with 80 or 100 in place of the added 60 cells.

**What it means.** The way changes lengths between trips, so it is not a run of the machine and does not show that the machine halts. It shows
that remainders mod 4 together with this rule cannot prove that it never halts. A proof has to use how long the runs really are. It also shows how
few coincidences a halt needs: 11 runs that get short at the right moments.

**How it was found.** The automaton of the previous section was repaired step by step until it had 134 states (`data/tapes134`). It is closed for all 263,894 tapes with at most 11 runs that it
accepts, and earlier versions held the real run for 219 million trips. A test with random long tapes then met an
accepted tape of 22 runs that halts in one trip, `db2dcbac4ccd3dbc5b4cbc` (a to d: a long run with remainder 0 to 3). To see whether such a tape can occur, a search
built it up from its right end. It used an observation: if a tape occurs, the same tape usually occurs one level deeper,
behind two new runs and with its first run 2 cells shorter. Each such jump was then replaced by real trips, which takes about three times as many trips per jump.

## Halting

The only halting transition is F on a 1. F comes from E on a 1 (after B wrote a 0 just left of it, so F reads that 0)
or from D on a 1, and D only from C on a 0. So the machine halts exactly if D reads a 1 whose left neighbour is a 1:
C, moving left, meets `1 1 0` (`loc_halt`). Call k the length of the alternating stretch that ends at D's cell; a
halt needs k = 1. In the first 10^14 steps D read a 1 63,281,275 times: k = 2 218 times, k = 3 21 times, never
k = 1. The regular trips cannot halt: the theorems above give their whole run.

## Status

Open. Kernel: halting configurations, 10,000 steps, the sweep moves (`lean/Rules.lean`), the counter's increment
for every carry depth (`lean/Counter.lean`), the run-boundary events and the shuttle lemma for every list of
saturated runs and every number of shuttles (`lean/Transfer.lean`). Native: 10^7 steps. Trusted: no halt in the
first 10^79 steps (`c/deep.cpp`) and, by a plainer program, in the first 10^14 (3,153,668 trips, 23,850,932 cells, `py/rsim.py`); nearby tapes that halt (`py/validate.py`).
Heuristic: the counter reading, the description of transfers, nesting, merges, the self-similar right end,
condition Q.

## For later

* The saturation phase as a rule: a transducer over the list of runs (per run: residue and first bit decide 0, 1 or
  2 turning shuttles and what the next run loses), with the nested case, then entry and exit of a transfer.
* The regular trips for the residue classes that follow a transfer (same generator as `py/counter.py`).
* The invariant of point 4(c). A bound on lengths is not enough by itself, the remainders have to come in (see "A bound
  that grows" above); a first step is to measure, per level, the moved run against the number of runs and
  the inner moved runs behind it over a long run (`py/monitor.py` has the per-level numbers).
* The closed-language search with a sharper abstraction (keep the phase of the far tape, e.g. the last state that
  crossed each run): real tapes with every long run cut to 8 to 11 cells never halted in the test above, so a
  regular invariant with "long" meaning 8 or more is not excluded. (December: it is excluded for 8, 12 and 16, see above.)

Working notes with every step and number: `/mnt/project-files/g09-ternary/notes.md` (outside the repository).

## First look

Growth class **sqrt/sqrt** (left: sqrt, exponent 0.554; right: sqrt,
exponent 0.389). After 1,000,000,000 steps: 76,685 cells visited (39,628 left of the
start, 15,538 right), 38,338 ones.

- left, step 976,307,423: `B>0 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 `
- left, step 991,943,199: `B>0 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 `
- right, step 929,547,037: `1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 `
- right, step 976,138,013: `1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 `

## Family screen (F09, 13 November 2026)

The 22 machines of family F09 were screened in one way, to decide which family each belongs to. `holdouts/1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---/screen/screen.py`
runs the machine from blank tape for 2·10^10 steps and, at the first new leftmost and rightmost cell after each
threshold 10^6·4^k, compresses the tape twice: repeats of a word of at most 40 cells (level 1), then repeats of
groups of such tokens (level 2). A bounded description keeps the number of level-2 tokens bounded while the tape
grows. The long runs use the macro simulator `holdouts/1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA/c/msim.c`, sampled at one record per leading digit of the step count.
Everything in this section is observed in one run; none of it is proved.

| record | step | visited cells | cells in no repeat | repeats | level-2 tokens | largest repeat / tape |
|---|---|---|---|---|---|---|
| left | 256,006,223 | 39,174 | 12 | 11 | 23 | 0.53 |
| right | 265,795,225 | 39,814 | 9 | 12 | 21 | 0.53 |
| left | 1,024,016,481 | 77,665 | 9 | 11 | 20 | 0.50 |
| right | 1,041,212,414 | 78,337 | 11 | 11 | 22 | 0.50 |
| right | 4,096,159,323 | 149,238 | 13 | 11 | 21 | 0.59 |
| left | 4,418,528,067 | 152,708 | 14 | 9 | 20 | 0.57 |
| left | 16,384,274,375 | 335,797 | 9 | 15 | 24 | 0.39 |
| right | 16,609,519,102 | 337,953 | 15 | 15 | 27 | 0.40 |

**Proposed family: F06, block-list counters** (blocks of pairs with a base-3 counter, as in 1RB1RF_1LC0LB… (same table)).

The description grows slowly: 20 to 27 level-2 tokens at every record from 2.6·10^8 to 1.7·10^10 steps, and 12 to 47 runs in the macro simulator (blocks of 4 cells) at the sampled records up to 2·10^16 steps.

The machine shares its table with 1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1RE--- (states renamed, some of the four mirrored; `related.json`), started in another state. On the screen the four runs show the same list of blocks at the same moments. For example near step 6.4·10^7 all four tapes read (mirrored) blocks of 3, 1,546, 39, 1,753, 117, 1,467 and 997 pairs `01` and then a last block, of 4,405 pairs in 1RB1RF_1LC0LB… and of 4,407 pairs here. The four last blocks differ by 2, 4 and 6 pairs and the records come at slightly different steps. This is an observation at the sampled records: it is not a proof that the runs correspond, and nothing about halting is carried over.

For 1RB1RF_1LC0LB… the right end is proved in Lean to be a base-3 counter on the separators of such a list (`bb6-1RB1RF_1LC0LB/lean/Counter.lean`). Those theorems are about that machine's table with its own state names; they apply here only after the renaming is carried through, which has not been done. A list of blocks with a base-3 counter is F06.

Next step: Carry the renaming through, so that the counter theorems of 1RB1RF_1LC0LB… become theorems about this machine, and state exactly how the two tapes differ (the last block and the left end).

## One run for four machines (F09, 13 November 2026)

Four holdouts have the same table up to renaming the states and mirroring the tape (`holdouts/related.json`), started in
four different states. Written in the states of 32883 (`1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---`):

| machine | id | start state in the table of 32883 | mirrored | first aligned trip: step, runs | first run |
|---|---|---|---|---|---|
| `1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---` | 32883 | A | no | 6, `[6]` | r + 4 |
| `1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1RE---` | 40600 | D | yes | 1, `[2]` | r |
| `1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RB---` | 103746 | B | yes | 17, `[10]` | r + 8 |
| `1RB0LF_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LD---` | 131976 | E | no | 37, `[14]` | r + 12 |

A trip starts when the head, in state A of that table, steps onto a new leftmost cell; the tape is then a list of runs of
alternating cells, written as their lengths. `py/lockstep.py` simulates two of the four runs and compares the
run lists trip by trip.

**Observed: the four runs are one run, shifted.** At every one of the first 527,004 trips, up to 2·10^12 steps, the four
tapes have the same run lengths except for the first run, and the first runs differ by constants: r for 40600, r + 4 for
32883, r + 8 for 103746 and r + 12 for 131976 (the last two need one trip more to get going, so their trip k + 1 is
compared with trip k of the others). No mismatch occurred. Output: `py/lockstep_2e12.txt`.

### What is proved, and what is missing

The four tapes differ only in the length of the first run, so the question is whether the machine can ever see that
length other than mod 4. The head touches the first run only by entering it from the right: it steps onto the last
cell of the run in one of the five states a left move leads to (A, B, C, D, F), and that cell is 0 or 1. That makes
ten entries. Each either bounces (the head looks at no more than the last 2 cells of the run and comes back out),
sweeps (the head goes to the left end, turns and comes back, and the outcome depends on the length mod 4), or halts
at once (F on a 1).

**Proved in Lean (kernel), `lean/Shift4.lean`, 24 theorems generated by `py/shift4.py`:** for every entry, the
outcome for a first run of n + 4 cells is the outcome for n cells with one more copy of a 4-cell word in the run:
same exit state, same cells left between the run and the head, same change of the run length. The bounces are
proved for any tape to the left of the cells they touch, the sweeps for every n of the form 4a + 5, 4a + 6, 4a + 7,
4a + 8. `py/shift4.py check` compares n with n + 4 by simulation for every n from 1 to 300: the outcomes agree for
every entry and every n of at least 3, and differ only for n = 1 and n = 2.

**What follows.** While the head is outside the first run, two tapes that differ only in that run make the same steps.
So the four runs stay shifted copies of each other, and the four machines halt together or not at all, **provided**
the first run of the shortest tape (the run of 40600) has at least 3 cells every time the head enters it (with at
least 5 cells every step of the argument is a Lean theorem; for 3 and 4 cells the sweeps rest on the script). That
proviso is the only thing missing. It is observed, not proved: `py/entries.py` finds that in the first 2·10^10 steps
the head enters the first run 57,701 times in the run of 40600, with at least 5 cells each time (5 at step 7, 7 at
step 16, 8 or more afterwards; `py/entries_2e10.txt`), and the first run gains 8 cells every three ordinary trips.

Why the proviso is not a local fact: a bounce takes 1 or 2 cells off the right end of the first run, and nothing in
the ten entries limits how many bounces can happen between two sweeps. In the real run there is at most one bounce per
ordinary trip (the carry at digit 1), so the run grows, but showing that for every trip needs the theory of the
transfers, which is not complete (section "Why the gap does not close yet" of the README of 32883). So the statement
"the four machines halt together" is not proved, and no page claims it.

The rules proved for one of the four tables hold for the other three after renaming, because rules do not depend on
the start.

Reproduce (from the folder of 32883, about 12 minutes each):

    python3 py/lockstep.py 0 3 2e12    # start A against start D
    python3 py/lockstep.py 4 1 2e12    # start E against start B
    python3 py/lockstep.py 0 4 2e12    # start A against start E
    python3 py/shift4.py check 300     # every entry, n against n + 4
    python3 py/entries.py 3 2e10       # first-run length at every entry, run of 40600 (5 minutes)

### In Lean: one halting question, given one condition (16 November 2026)

`lean/Lockstep.lean` (kernel only: `propext` and `Quot.sound`; its generated part is
`lean/FarEnd.lean`, written by `py/farend.py`) proves the shared run as one theorem about the four machines from blank
tape. It does not need the ten entries above. It compares two tapes that differ only by k periods `1010` inserted at
the left end, just left of the leftmost 1 (`Rel k`). Every step keeps that relation except a step onto the leftmost
1, and there the head is in one of the five states a left move leads to:

| state on the leftmost 1 | both tapes |
|---|---|
| C | the head crosses the k extra periods and comes back out in B with the same cells as without them (`far_C`, every k) |
| D | the same, out in A (`far_D`) |
| F | both halt at once |
| A or B | the tapes are told apart: **the excluded case** (`Bad`) |

After 2, 11, 26 and 50 steps the table started in D, A, B and E is at `0^inf 1 B>1`, with 0, 1, 2 and 3 periods
`1010` more on the left (`at_D`, `at_A`, `at_B`, `at_E`, by evaluation). The renamings and the mirror are proved too
(`halts_40600`, `halts_103746`, `halts_131976`). So:

* **`one_question`**: if in the run of 1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1RE--- from blank tape the head never reads
  a 1 in state B or C with only 0s to its right (`Good40600`), then 1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---,
  1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RB--- and 1RB0LF_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LD--- each halt from blank tape
  if and only if 1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1RE--- does.
* **`three_questions`**: if in the run of 1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC--- the head never reads a 1 in state
  A or B with only 0s to its left, then 1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RB--- and
  1RB0LF_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LD--- each halt if and only if it does.

**What the condition says.** The only moves to the right from a 0 are A0 and E0, and both write a 1, so an excluded
configuration can only be reached by a move to the left: D on a 0, or C on a 1, just right of the leftmost 1. In the
table of 32883 that is a doubled cell `00` or `11` within three cells of the left end, a first run of at most 3 cells.
A sweep reaches the leftmost 1 in C, which is harmless. So the condition is the old proviso in an exact form: the
first run of 1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1RE--- (of 1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC--- for the second
theorem) never gets shorter than 4 cells.

**Checked, not proved.** The condition holds in the first 10^11 steps on a plain cell simulator (`c/good.c`) and in
the first 10^14 steps on the run-length simulator (`py/goodrun.py`), for both runs. Both runs are 23,850,930 and 23,850,932 cells wide after 10^14 steps (start D, start A). Along the accelerated run of 1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1RE--- (`bb6-1RB1RF_1LC0LB/py/accel.py`) it holds for the first 1.0·10^30 steps (3.8·10^14 trips; `bb6-1RB1RF_1LC0LB/py/good.py`, 54 minutes): every macro step at the right end of a concrete trip is replayed cell by cell, no cycle jump moves a count near the right end, and the counter trips done in closed form leave the right end as the checked trips do (the argument is in the script). Proving it needs the
same theory of the transfers as the halting question itself: in the run, the first run loses a cell at a bounce and is
always swept (and lengthened) before the next one, except at the end of a transfer that moves the second run, and
nothing local rules out a tail that sends the head back sooner (a game against an arbitrary tail drains it).

### The condition Good40600: reduced, then parked (9 December 2026)

Scripts in `py/good/` (they use `py/rsim.py`). Orientation of this machine, table started in D; r0 is the first run,
then r1, x1, y1, ... as above. Good40600 says r0 never gets shorter than 4 cells.

**Measured** (`trip2.py 1e14`, `trip2_1e14.txt`, 3,153,668 trips): the left end does one of 9 things per trip and r0
changes by +5, +2, +1 (digit 0 going 0→1, 1→2, carry) or by −1; the −1 happens only in the 14 trips that end a
transfer of r1, at least 17 trips apart. r0 is about 8/3 times the trip count.

**Why no local proof.** An arbitrary tape right of r1 can drain r0 (returns in state A, then C, repeated). But a long
run of alternating cells can only be crossed leftwards in the sweep phase (every other left-moving state turns right
or joins the sweep within 3 cells), so the tape beyond the first long run can only send the head back by a sweep, or
shorten that run from the right. `absgame.py`, `absgame2.py`, `absgame3.py` turn this into finite games: the window is
r0 (its change is the weight), r1, short runs, and the first long run after them (the wall); long runs are kept as
residue mod 4 and simulated at two huge lengths, which must agree; a negative cycle (Bellman–Ford) is a way to drain r0.

* Wall = r1, no shortening: 6 states, +8 per 3 trips. While r1 is long, nothing beyond it can drain r0.
* Every transfer of r1 is exactly `[r0, r1, 2, y1, x2, y2, …] → [r0−1, y1+12, x2+2, y2+3, …]` (`trans.py`, 13 of 13
  to 10^14 steps), and each time r1 first drops below 8 cells the window is r0 ≡ 2 · 7 · 1 · (long, ≡ 0) with the head
  far right (`reveal.py`, `reveal_1e14.txt`). With that shape as the only way r1 is shortened: 15 states, no
  negative cycle, r0 dips at most 3 cells (`absgame2.py 20000 2 8 3 1 0 0 0 0 1`). With any other remnant the
  opponent drains r0.
* Window to both ends of r1 (`CAP=1 absgame3.py 20000 none 7`): 1,166 states, no negative cycle, dip at most 3. Every
  one of the 501,619 trip starts and exits of trips 20,000 to 284,510 (10^12 steps, three transfers of r1) is a state
  of this game (`validate3b.py 1e12 20000 40`, after running absgame3.py in the same folder).

So from trip 20,000 on (r0 = 53,320 there) Good40600 follows from three facts about the tape beyond r1: the first
long run after r1 (≥ 12 cells) is never cut below 12 cells from the right; when it has 12 to 15 cells, a run of
≥ 16 cells follows it, directly or after one short run; at trip starts and exits there is at most one short run
between r1 and it. In counter terms: x1 and x2 never run out together. That holds to 10^12 steps (x1 and x2 are both
below 40 at a trip start 28 times, all before trip 2,000; `xtiming.py`), but it cannot simply be dropped: with two
short runs allowed the game drains r0 through `r0 · 1 · 11 · long`.

**Parked.** Whether two neighbouring levels of the counter can run out at the same moment is a question about the
counter's exact values over all time, of the same kind as this machine's halting question (does a run of exactly 2
cells meet the head at the wrong moment). Heuristically the chance at each transfer of r1 is about 12/(length of x2),
so a coincidence after trip 2,000 is very unlikely; that is not a proof. The T63 lockstep stays conditional.

## Pages

- [`pages/holdouts/1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---/explainer.html`](../../pages/holdouts/1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---/explainer.html)
- [`pages/holdouts/1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---/proof-status.html`](../../pages/holdouts/1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---/lean/check.sh
python3 holdouts/1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---/py/counter.py > /tmp/Counter.lean   # regenerates lean/Counter.lean
python3 holdouts/1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---/py/transfer.py > /tmp/Transfer.lean   # regenerates lean/Transfer.lean
python3 holdouts/1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---/py/validate.py                      # 2 minutes: tools vs the real run, mutations, halting tapes
python3 holdouts/1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---/py/runs.py trace "187 97 2 31 25 7 7"   # a transfer, turn by turn
python3 holdouts/1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---/py/monitor.py 1e14 /tmp/mon.json     # 7 minutes: transfers, windows, D reads
python3 holdouts/1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---/py/minimal_test.py 1e9 30000 6 8    # 8 minutes: shortened real tapes
python3 holdouts/1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---/py/small_halts.py 2                  # tapes from the digit table
python3 holdouts/1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---/py/closure/runcps.py 3 6            # closed-language search on windows of runs
python3 holdouts/1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---/py/rsim.py 1e12 100000
python3 holdouts/1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---/py/classify.py 3e12   # about a minute
python3 holdouts/1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---/py/farend.py check                     # the far-end runs of lean/FarEnd.lean, simulated for k = 0..3
python3 holdouts/1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---/py/farend.py > /tmp/FarEnd.lean        # regenerates lean/FarEnd.lean
gcc -O2 -o good holdouts/1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---/c/good.c && ./good 3 1e11       # the condition of Lockstep.lean, 10^11 steps (0 for start A)
python3 holdouts/1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---/py/goodrun.py 1e14 3                    # the same, run-length simulator, about 7 minutes (0 for start A)
gcc -O2 -o ev holdouts/1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---/c/ev.c && ./ev 1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC--- 2000000000 L B 1 100000 12 | awk 'NR%100==0'
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1RE---`](../../bb6-1RB1RF_1LC0LB/README.md): rename A→B, B→C, C→E, D→A, E→D, F→F and exchange left and right; it is this table started in state D, in a mirror
- [`1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RB---`](../1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RB---/README.md): rename A→D, B→A, C→B, D→C, E→E, F→F and exchange left and right; it is this table started in state B, in a mirror
- [`1RB0LF_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LD---`](../1RB0LF_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LD---/README.md): rename A→B, B→C, C→D, D→E, E→A, F→F; it is this table started in state E

<!-- end of related machines -->
