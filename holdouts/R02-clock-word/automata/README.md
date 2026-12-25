# Automaton search on the clock-and-word maps (21 December 2026)

Item 6 of the 21 December brainstorm: the word maps of the R02 machines are proved in Lean (`lean/PhaseMap.lean`
for T45, T65 and the T14 pair; `lean/Round.lean` for the T20 quartet), so look for a regular-language invariant
with automaton (closed-set) searches that might close several machines at once. The eight targets:

| table | machines |
|---|---|
| T45 | `1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE` |
| T65 | `1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---` |
| T14 | `1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF`, `1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD` |
| T20 | `1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---`, `1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---`, `1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---`, `1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB---` |

**Outcome: no machine is decided.** The bulk searches find no invariant. The one positive result is a candidate
word language for the T14 pair, small and simple, that every observed word lies in and that P keeps, with no halting
trip, on every word of up to 40 cells. A proof of that trip lemma for all lengths is still missing: the trips contain
whole inner clocks, and the automata tried so far lose track of them.

## 1. Finite-automata reduction from blank tape, in bulk

`../far/farcheck.cpp` now has `BLANK=1`: the run from blank tape (before, it only started from an arbitrary word).
One side is a given DFA, the other side is the least automaton that makes the set closed (as in
bbchallenge's FAR decider). `../far/sweep.sh` runs it on both sides of the tape.

- **Window and run-length DFAs** (`../far/dfa_window.py` K M: the last K cells and the position mod M, K ≤ 12,
  M in {1, 2, 3, 4, 6}; `../far/rundfa.py` R C M: the last R runs, lengths exact below C and then mod M, R ≤ 4,
  C ≤ 6, M in {1, 2, 3, 4, 6}). 2,419 runs over the eight machines, both sides (all 185 DFAs for T45, those with at
  most 2,000 states for the others): 2,389 allow a halt, 30 hit the time limit, none closes (`out/far_sweep.txt`).
- **DFAs learned from the real run** (`../far/learn.cpp`): a run-length DFA with only the transitions the machine's
  own left (or right) half uses in its first 3·10^8 steps; every other transition goes to a dead state. Ten
  parameter sets per machine, both sides, all eight machines: 160 runs, every one allows a halt
  (`out/far_learned.txt`).

These automata are much larger than those of the earlier `satctl` search (DFAs of up to 11 states per side), and
the result is the same. The reason shows in the next section: a trip into the word can
halt, so any invariant must say which words occur, and those words are not described by windows or run windows.

## 2. Trips do halt: the word cannot be forgotten

A trip (one P-step) from `plc Z> prc W`, run plainly, the head confined right of the region (`c/texh.c`, every
word of n cells; `py/trip.py` in Python, checked against `Clock.P` of `clock.py` on 3,000 random words):

| machine | random words, 8 to 30 cells | every word of 24 cells |
|---|---|---|
| T45 | 13 to 18% of trips halt | |
| T65 | 1 to 5% halt | |
| T14 pair (same trip) | 0 of 6,000 halt | 863 of 2^24 halt |

So the T14 trips are almost safe but not quite, and on T45 a random word halts often. An invariant must describe the
words.

## 3. The T14 word language L1

> **Correction, 25 December 2026.** The trip lemma for L1 stated below is false: the first word of L1 on which a trip
> halts has 47 cells, just beyond the 40 checked here. See "Halting words in L1".

All 61,993 words the two T14 machines' P-steps see along the first 40 to 45 tick starts of the phase-map orbit
(`py/collect.py`, from `../py/cwmodel.py`) lie in

> **L1** = runs of 1s whose lengths are 1 or 2 mod 4, separated by single 0s, the last run 2 mod 4.

(A DFA with 11 states, `py/langs.py`.) Evidence that P keeps L1 and never halts on it:

- **Exhaustive:** every word of L1 with at most 40 cells (2,326,828 words): no trip halts, and every returning trip
  leaves a word of L1 again (`py/closeL1.py`, `out/closeL1.txt`; the two T14 machines have the same trip).
- **Random iteration:** 4,000 random words of L1 (blocks up to 4·3 + 2 long), P applied up to 200 times each: no
  halt, every word reached is in L1 (`py/iterP.py`).
- The words with a run of 2 mod 4 inside are the blocks of inner clocks: a trip into a word that holds such a block
  runs a whole clock of its own (as for `1RB0LE_0LC0RB_1RD1LD_1RA1LF_0LB1LE_---1LB`, see `../README.md`).

On T45 the analogous guess (odd runs, single 0s) is wrong: 548 of 1,000 random such words reach a halting trip
within 200 P-steps. Its words are the binary counter and period-8 front gadget described in the machine's README, a
much finer language.

**The trip lemma for L1, attempted proofs.** For every word w in L1, the trip from `plc Z> prc w` never halts and
every return leaves a word of L1. Three formulations, none closed yet:

- `c/tripchk.cpp`: explicit abstract search. The unvisited word side is exact up to a buffer of B cells and then a
  state of L1's DFA (so unvisited cells stay in L1). The visited side is exact up to B cells and then a run-length
  state learned as a least fixpoint. With B = 8 to 16 and 3 runs of memory it finds abstract halts. The halting paths
  inspected go wrong where the head walks back over the visited part: the run window has forgotten the older runs
  and unfolds them into combinations the real trips do not make. With 5 runs it passes 8·10^7 states.
- `py/satctl_trip.py`: SAT with a wall at the region and the word side fixed to L1 × the last 4 cells (35 states).
  No left automaton with up to 24 states works. A left automaton alone cannot repair the right side: the right side
  of a trip also holds rewritten cells, which are not in L1.
- `py/satctl_trip2.py`: SAT with labelled cells. Unvisited word cells are tracked exactly by L1, visited cells on
  each side by an unknown DFA. UNSAT for 3×3 and 5×5; 8×8 gave no answer in 15 minutes (`out/sat_trip.txt`).

**All four T14 machines (25 December 2026).** `py/collect.py` on `1RB1RE_1LC1RD_1LA1LC_0RA0RB_1RF0LE_1RA---` (25,558 words) and
`1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---` (8,109 words): every word lies in L1 too. The phase map of `Starts.lean` is the
same for all four, so the two lemmas below would settle all four.

**What would finish T14** (both lemmas are false for the whole of L1, see "Halting words in L1"). Two lemmas, each a finite-state question once L1 is fixed: (a) the trip lemma above;
(b) after a failed tick, the plain run from any stack and any word of L1 on which P fails reaches the next tick start
with its word again in L1 and never halts. (The machines' READMEs already report that no stack and no random front
of 30 cells ever halts there.) With (a) and (b), `halts_iff` of `PhaseMap.lean` and the clock theorem would give
non-halting. The trips' inner clocks suggest proving (a) by induction on the nesting, as `Nest.lean` does for T88,
instead of with one flat automaton.

## The second-regime tick and the tick-level search (21 December 2026)

**The second-regime tick is proved** for both T14 machines, on the mirror images, for every level and every word:

- `1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF`, `lean/MirrorTick2.lean`, `tick2`: `L 0 0 0 0 1 1 E> 1^(6+4n) 0 W`
  reaches `L 1 1 E> 1^(10+4n) 0 W'` in E + 56·2^n − 4 steps when W reaches W' by 2^(n+1) P-steps of total cost E
  (the sweep `rule_sweep2`, one P-step, then the ordinary ticks 0..n).
- `1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD`, `lean/MirrorTick2.lean`, `tick2`: `L 0 0 0 0 1 1 D> 1^(5+4n) 0 W`
  reaches `L 1 1 D> 1^(9+4n) 0 W'` in E + 102·2^n − 4 steps (`rule_sweep2`, the counter `cnt (n+1)`, `rule_fin2`).

This is the "zeros" step of the phase-map orbit in the second regime: `py/cwmodel.py` shows tick starts
`1 1 0^(4n+4) J(0)` with n+1 ordinary ticks each. In the mirror the block has `1 1` beside it and the `1 1` moves
four cells out per tick.

**Tick-level search.** `c/tripmac.cpp` is the trip checker with both ticks as single steps. When the head is at a
tick start of either kind inside a trip and the word beside the block is in L1, the tick is replaced by its two
outcomes. Either it completes (a longer block, any word of L1 beyond), or one of its P-steps fails, which is a new
trip on a word of L1 from a stack `(0 0 0 1 (0000)*)+ 0^6`. This is sound by induction on the trip length, since the
P-steps of an inner tick are shorter trips. Results on `1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF` (`out/tripmac.txt`):

- B = 4 or 6 cells, 3 runs of memory: abstract halts again (paths of 84 and 76 steps). The ticks fire hundreds of
  thousands of times, but the halting paths do not pass through a tick.
- B = 6 with 4 runs, or with run lengths exact up to 10: no halt and no closure within 3·10^7 states.

The obstacle is unchanged. When the head walks left over the visited part in the E/C zigzag (`E> 1 1` becomes
`1 0 1 0 ...`), the abstraction has to unfold runs it has forgotten, and it glues them into combinations the real
trips do not make. Making the ticks atomic removes only the configurations inside completed ticks. The head still
walks over most of the word outside ticks. In real trips on random L1 words of 30 to 220 cells, the head goes 35 to
55 cells deep on average outside ticks, and up to the whole word. So a regular invariant for T14 needs a precise
language for the visited side of a trip, not just for the words.

## The trip as a pushdown system, and what no automaton can certify (23 December 2026)

Item 8 of the 23 December brainstorm asked to describe a trip as a sweep transducer (the learner of
`tools/sweep-transducer`) and compose it with the two ticks. **Outcome: neither T14 machine is decided.** A trip is
not a sweep transducer, and the lemma "P keeps L1" is out of reach of every closed-set certificate, however large.
What is left for automata is plain non-halting, and the proof that P keeps L1 has to be structural (rules on digit
words with counters). Tools in `pds/`, raw output in `out/pds.txt`. Everything below is on the mirror images, where
the word is right of the head; the two machines have the same trip.

**1. No sweep transducer.** `pds/cross.c` counts how often the head crosses each cell boundary during a trip on a
random word of L1. With digits up to 2 the largest count is 112 and does not grow with the length of the word; with
digits up to 6 it reaches 815,740. An inner clock of level j crosses its part of the word 2^j times, so the crossing
sequences are unbounded and the Shepherdson construction gives no finite transducer.

**2. The unvisited side is easy.** `pds/rx.py`: in 2,000 random trips, at every step, the tape more than 4 cells
right of the head is a suffix of a word of L1 (runs of 1 or 2 mod 4, single 0s, last run 2 mod 4). All the difficulty
is left of the head.

**3. Wrong returns are clock states.** The 5,981 "wrong" returns among the words of at most 40 cells
(`out/closeL1.txt`) are `E> 1^(6+4j) 0 W'` with j > 0 and W' in L1 in the samples printed by `pds/wr.py`: the inner
clock ticked into the region. They are tick starts, not failures of the language.

**4. An exact check of the left side.** `pds/trippds.cpp` treats a trip as a pushdown system: the stack is the exact
tape left of the head, the control is the state, up to K known cells right of the head, and the state of the L1
automaton on the cells never read (read lazily, every predecessor). post* with summaries is exact for the left side,
so nothing is lost there, which was the weak point of `c/tripchk.cpp` and `c/tripmac.cpp`. Result: abstract halts for
every K (162 halting heads at K = 8, 768 at K = 12). They come from a long zigzag, which pushes more than K
rewritten cells out of the window; the L1 state then forgets what lay beyond. Keeping the last runs as well (classes
of 2 or 3 runs with repeat counts) makes the start set explode (10^7 heads) before it helps: the rewritten stretch
right of the head has no bounded description either (22,877 shapes in 1,500 trips, `0* 1 0* 3 0* ...`).

**5. Fooling sets: "returns stay in L1" has no finite certificate.** Take configurations (u, s, v) met inside real
trips (u left of the head, v from the head on). Two of them with the same state conflict if a swapped configuration
(u_i, s, v_j) or (u_j, s, v_i) is bad. Configurations that pairwise conflict must lie in pairwise different
rectangles L x {s} x R of any closed set, so the size of such a set is a lower bound on (left states) x (right
states) of any finite-automata-reduction or two-sided DFA certificate. `pds/rows.cpp` with `FOOL=n`:

| bad means | samples | largest pairwise-conflicting set found (by state A..F) |
|---|---|---|
| halts | 1,500 | 1, 2, 2, 2, 2, 3 |
| halts | 3,000 | 1, 3, 2, 2, 2, 3 |
| halts, or returns with a word outside L1 | 1,500 | 21, 39, 78, 43, 64, 44 |
| halts, or returns with a word outside L1 | 3,000 | 42, 74, 128, 77, 86, 110 |

The second kind doubles when the sample doubles: the lemma "every return is in L1" needs unboundedly many
rectangles (measured, not proved). This is why the SAT and explicit searches of the sections above, which all asked
for L1 at the return, found nothing. Non-halting alone shows no such obstruction, and neither does the real run from
blank tape (`pds/fool.cpp`, 400 configurations of the first 10^8 steps, swapped pairs run 20,000 steps: largest set
2, for both machines).

**6. Learning the automaton from halting behaviour.** `pds/rows.cpp` also counts the classes of right tapes under
the experiments "does u s> v halt": 20 classes among 20,000 right tapes with 256 left contexts, 68 with 1,024 (and
11,580 when the outcome includes the returned word). `pds/cegar.cpp` turns this into a search on the whole machine
from blank tape: the right DFA is the set of classes under a growing list of experiments, post* checks it exactly,
and an abstract halting path adds the experiments that separate the tapes it confused. It refines for 20 rounds
(278 classes) and then one experiment (`111101000001 D>`) splits the classes without end (more than 4,000). With the
clock side abstracted instead of the word side it diverges at round 12. The halting behaviour of arbitrary tapes is
too fine a congruence; a certificate would have to be coarser than it and finer than L1, and nothing here finds one.

**What this leaves.** (a) "P keeps L1" as an induction on digit words: the forward pass (`1^m B> 1^c 0 1^d 0`
becomes `1^(m-1) 0^(c-2) 1^(d+5) B>` for c >= 2), the zigzag (C and E alternate leftward, turning a block of n ones
into about n/2 digits 0), and the inner ticks, written as rules with counters in the style of the ticks. (b) Halting
inside a trip happens only when the zigzag ends with E on a 0 that has `1 0 1` to its left (hand analysis of the
table: B reads `1` behind `1 0` only after `E> 0`), so the safety half is a parity statement about the block the
zigzag runs over.

Files: `pds/trippds.cpp` (K as argument), `pds/rows.cpp`, `pds/fool.cpp`, `pds/cegar.cpp`, `pds/cross.c`,
`pds/sim.py`, `pds/rx.py`, `pds/wr.py`; `out/pds.txt`.

## The two-list machine of the T14 machines (25 December 2026)

This covers `1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF`, `1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD`,
`1RB1RE_1LC1RD_1LA1LC_0RA0RB_1RF0LE_1RA---` and `1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---`: one table, four start
states. **Outcome: all four stay open.** The two lemmas that were wanted (a trip into a word of L1 never halts and
comes back in L1; neither does the plain run after a failed tick) are not proved. Instead there is an exact and much
smaller machine for the whole run, a set of states it cannot halt from until one list runs out, and no halt found
beyond that. Everything here is computation, nothing is in Lean. State names are those of the mirror image of
`1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF`.

**The machine.** Look at the moments when the head is in state D on a 0 with a 1 on its left. The tape on the left is
a stack of frames `z:b` (z zeros, then b ones; the bottom frame has endless zeros), the tape from the head on is a
list of runs of ones, each after a single 0. One move looks at the top frame `z:b` and the first run a of the list
(n is the run after it, 0 if there is none):

| first run | move |
|---|---|
| a >= 3 | a new frame `a-2 : 4+n` goes on the stack, both runs are used up |
| a = 2 | b grows by 4+n, both runs are used up |
| a = 1, b = 2m | the frame becomes `z-1 : 1`, and 1 (m-1 times), 4+n go to the front of the list (for m = 1 the frame is `z-1 : 1` and only 4+n goes there) |
| a = 1, b = 2m+1 | the frame becomes `z-3 : 2`, and 1 (m times), 4+n go to the front |
| none, b = 2m | the frame becomes `z-3 : 2`, the list 1 (m times), 2 |
| none, b = 2m+1 | the frame becomes `z-1 : 1`, the list 1 (m times), 2 |

When this uses up all the zeros of a frame, the move goes on into the frame below. `two-list/twolist.py` has every
case. The only halt is the zigzag ending on a frame with one zero while the frame below it is `1:1`. The program
agrees with the machine on 6,000 random stacks and lists, 12 moves each, 15 of which halt.

**Tidy states.** Call a state tidy when every run of the list is 1 mod 4 except the last, which is 2 mod 4, every
frame below the top has z = 3 mod 4 and b odd, and the top is `3 mod 4 : odd` (not `3 mod 4 : 1` in front of a run of
1) or `0 mod 4 : 2` in front of a run of 1. In 300,000 random tidy states one move led to a tidy state again in every
case but one: when it emptied the list (`twolist.py`; tested, not proved). So a halt needs the list to run out
first. After that one irregular frame or run travels through the stack, and the list can run out again before it is
gone.

**No halt found after that.**

- 26,000,000 random tidy starts (some with more irregularities, `two-list/randstart.cpp` modes 0, 1, 2), 150 to 200
  moves each: no halt. With one frame of the stack spoiled at random, 610 of 3,000,000 starts halt, so the test can
  see halts.
- Every way out of the tidy states with the stack read lazily, up to 9 frames deep (`two-list/lazyleft.cpp`, frames
  with z = 3 or 7 and small b): 51,000,000 cases, no halt.

The left and right lists depend on each other. Replacing the end of the right list by another tidy end during the run
gives halts (52 of 300,000 runs). When a dangerous frame `1:1` is on the stack, the list always starts in one of a few
ways, most often with four runs of 1.

**No finite certificate yet.** `two-list/closure.cpp` starts from all tidy states at once, keeps the stack exactly and
gives the right list to a finite automaton that knows it exactly up to T runs and otherwise only its first F runs. If
it closed without a halt, all four machines would be settled (after the check that each run reaches a tidy state).

| runs of ones exact up to | T = F | result |
|---|---|---|
| 4 | 4 | possible halt after 2.2·10^6 configurations |
| 4 | 5 | possible halt after 5.9·10^6 |
| 4 | 6 | possible halt after 2.7·10^7 |
| 8 | 6 | possible halt after 4.1·10^7 |
| 12 | 8 | no halt in the first 4.5·10^8, stopped there by memory (12 GB) |

The possible halts that were read by hand use two different numbers merged by the automaton (for example 12 read as 8,
or a list with its end forgotten), so they are not runs of the machine. This does not show whether some larger
automaton closes. The fooling sets of the section above, where only a halt counts as bad, are small, so nothing rules
one out.

The last row stopped for lack of memory. `two-list/shared.cpp` does the same search with the states of a frame stored
once for all stacks below it (summaries by strongly connected components). It needs seconds where `closure.cpp` needs
half an hour. The last row then ends in a possible halt too (5.8 million nodes), and so does exact counting up to 16
with T = F = 10 (19 million nodes). Reading those paths showed why: a large block lets the clock run for a long time,
which rewrites the right list again and again, so its far end can be almost any word of L1. That led to the next
section.

## Halting words in L1 (25 December 2026)

**Both lemmas for L1 are false.** All words below lie in L1 (runs of 1s of length 1 or 2 mod 4, single 0s, the last run
2 mod 4). `two-list/l1halt.py` runs the machine itself on them, cell by cell:

| start | word (run lengths) | result |
|---|---|---|
| one trip, `0^6 F> 0 W`, head never left of the six zeros | 1 22 1 1 2 5 2 1 1 2 (47 cells) | halts after 937 steps |
| one trip | 1 22 1 1 2 13 1 2 (50 cells) | halts after 1,873 steps |
| tick start `E> 1^14 0 W` on blank tape, the first trip fails | 10 1 10 1 1 2 9 1 6 (49 cells) | halts after 1,800 steps |

The first line refutes the trip lemma. The third refutes its companion about the run after a failed tick. So no proof
can go through all of L1, and no larger automaton for "trips into L1 never halt" can exist.

- **The 47-cell word is the shortest** (`two-list/tripwords.cpp`): no trip halts on a word of L1 with 40 to 46 cells
  (21.5 million words, on the two-list machine), nor with up to 40 (section 3). With 47 cells exactly one word halts, with 48 again one.
- **Inner runs of length 2 mod 4** (2, 6, 10, ... before the last run) make halting likely: no halt with one such run
  in 16,000,000 random tick starts, 59 with two, 108 with three (up to 16,000,000 each). But one is enough: the tick
  start `E> 1^6 0 W` with W = 5 22 1 13 13 21 1 5 1 6 halts after 6,261 steps (`l1halt.py`). For a single trip, every
  word with at most one and at most 60 cells was tried: no halt.
- **The real runs have at most one so far.** `two-list/evens.py` on the phase-map orbits of all four machines (60 to
  150 map steps, trips included): about 131,000 words, never more than one inner run 2 mod 4. But this is not kept for
  ever as a rule: a trip can turn a word with one such run into a word with two (189,759 of the words tried above).
- **Longer test from tidy starts:** about 60 million random tidy states, each run for 3,000 or 20,000 moves of the two-list machine
  (`two-list/randstart.cpp`, modes 0 and 1, 28 minutes on four cores; about 4·10^11 moves in all, a number worked out
  from the measured speed): no halt. In a sample of 400 million such moves, 0.5% of the lists had two or three inner
  runs 2 mod 4. So runs from tidy states do meet such lists, yet none halted.

- **Neighbouring runs do not separate them** (`two-list/factors.cpp`). In lists that come from tidy states, neighbouring
  runs follow local rules (after a run 2 mod 4 the pair `1 1 2` was not seen, for example), and the first halting words
  break them. So the language of all lists whose K neighbouring runs are of a kind seen in such lists was tried, adding
  new kinds as they appear. K = 3 and 4 still allow halts (479 and more than 70 in some 6,000,000 random lists), K = 5
  allows one in 4,500,000 (the word with a single inner run above). K = 6 gave none in 3,750,000, but new kinds were
  still appearing.

**What this means.** Halting words are rare (about 4 in a million random words with two inner runs). The last test
suggests that words that come from tidy states avoid them, but no reason is known. A proof would need a
language that is smaller than L1, holds the real words, and is kept by trips and by failed ticks. If there is none,
the machines may halt after a very long time.

## Halt hunt on the real runs (25 December 2026)

Words of L1 can halt, so the four real runs were followed further, each from blank tape. **No halt.** A bounded run says
nothing about later steps.

| machine | start | no halt up to | before |
|---|---|---|---|
| `1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF` | `realstart/A.txt` | 10^280 | 2.39·10^248 |
| `1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD` | `realstart/F.txt` | 10^279 | 6.3·10^79 |
| `1RB1RE_1LC1RD_1LA1LC_0RA0RB_1RF0LE_1RA---` | `realstart/B.txt` | 10^278 | 1.27·10^139 |
| `1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---` | `realstart/D.txt` | 10^346 | about 10^38 |

**Method** (`two-list/realrun.cpp`). A block z:b pushed on the stack is later used up, and what happens until then
depends only on the runs of the list it reads. The program stores, for each block and each list front read, the new list
front, the way it ends and the number of steps. A clock tick of 2^k trips then costs only its new results. Lists are
stored as shared pieces, which cut the memory about sevenfold at 10^80 steps. The run halts exactly when the two-list machine does.

**Checks.** At nine moments of each run, up to 1.1 to 2.3 million steps, state and step count equal those of the Turing
machine run cell by cell. On 400 other starts (half random, half variants of the two halting tick starts above; 11 halt)
it agrees with `twolist.py`. Steps are exact up to 2^64 and rounded floating-point sums after that.

**What limits it.** Memory. One hour with all four at once and about 2 GB each, then one more hour with 4.5 GB each for
the last two in the table. With 2 GB one of them stood still at 10^213 for 24 minutes; with 4.5 GB it went on. Stored results
that fill the memory are dropped, and rebuilding them takes 10 to 35 minutes, so the runs were stopped here. The states
are kept in the longrun jobs `<machine>-two-list-hunt`.

**Near the halt.** At the moments when the stack is empty, the list had two inner runs 2 mod 4 only once on each of three machines, in
the first 40,000 steps, and never on the fourth (counted up to 10^109 steps or more). Otherwise it had at most one. The count in the section above is for the words at tick
starts and trips, a different moment.

## Files

- `c/texh.c`: every word of n cells, one trip each (returns, wrong returns, exits by state, halts).
  `py/texh_args.py MACHINE` prints its arguments.
- `c/tripchk.cpp`, `py/mkdfas.py`, `py/langs.py`: the explicit trip-lemma checker and its automata.
- `c/tripmac.cpp`, `py/mkrk.py`: the same with the two ticks as single steps (`out/tripmac.txt`).
- `py/satctl_trip.py`, `py/satctl_trip2.py` (with `py/l1dfa.py`): the two SAT encodings.
- `py/trip.py`, `py/closeL1.py`, `py/iterP.py`, `py/collect.py`: trips in Python, the exhaustive and random tests,
  the words of the orbit.
- `../far/farcheck.cpp` (`BLANK=1`), `../far/sweep.sh`, `../far/rundfa.py`, `../far/learn.cpp`: the bulk search.
- `two-list/twolist.py`, `two-list/randstart.cpp`, `two-list/lazyleft.cpp`, `two-list/closure.cpp`,
  `two-list/shared.cpp`: the two-list machine and the searches on it.
- `two-list/l1halt.py`, `two-list/tripwords.cpp`, `two-list/evens.py`,
  `two-list/factors.cpp`: halting words in L1.
- `two-list/realrun.cpp`, `two-list/realstart/`: the halt hunt and its four start states.
- `out/`: raw results.
