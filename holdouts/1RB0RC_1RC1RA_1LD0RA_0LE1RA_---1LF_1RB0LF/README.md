# 1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF

bbchallenge id 21851. One of the six-state holdouts whose halting from blank tape is open; analyzed by hand (group G02). The pages are built from [`status.json`](status.json).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RC |
| B | 1RC | 1RA |
| C | 1LD | 0RA |
| D | 0LE | 1RA |
| E | --- | 1LF |
| F | 1RB | 0LF |

## What it does

F sweeps left erasing 1s and turns at a 0; A, B and C sweep right. The head bounces between the two ends of the tape;
one bounce is a *round*. The tape has three parts:

- **Left end.** A fixed word `E = 111111011110011111101111111101111111111111101111` with blank beyond. Each round it
  moves 16 cells to the left, leaving 16 cells of block material behind it.
- **Middle.** Blocks of 11 cells, dense `1^10 0` (in the rotation `1^6 0 1^4` at the moment F starts its leftward
  crossing) left of the head and sparse `1 0 1 0^8` right of it: F turns dense blocks into sparse ones (19 steps a
  block), the right sweep turns them back (53 steps a block). The middle gains 7 blocks every 5 rounds.
- **Right end: a hierarchy of unary counters.** Runs of `b = 110` (both sweeps cross them unchanged: F in 11 steps
  per b, A in 14 steps per pair `110110`), separated by short words, mostly `S = 001010000`, `00` and `0000`. The
  right sweep crosses the counters up to the separator where the round's work is, turns, and the left sweep brings
  everything back to the sparse form. The right edge of the tape hardly moves (cell 164 after 9·10^35 steps); the
  counters grow to the left, into the middle.

### The counters

At step 1,018,027,141 (round 4,440) the tape is, exactly (direct simulation, `c/tapeat.c`):

    0^inf E (1^6 0 1^4)^6264  F>  1001010000 b^138 S b^157 S b^6 00 b^245 0000 b^2 S b^224 0000 b^2

Call the counters X (next to the middle), Y, Z, W, ... In the **drain phase**, every ten rounds the middle gains 14
blocks, X loses 6 b's and Y and Z gain 4 each (the junction word between the middle and X cycles through five forms
with period 5). Lean proves this for every value of the counters (below). When
X runs out, the cascade shifts: roughly the new X is the old Y plus 2, the new Y the old Z plus 4, a new small
counter appears after them, and the first slow counter W (after `00`) loses 2:

| round | X | Y | Z | W | V |
|---|---|---|---|---|---|
| 4,427 | 147 | 150 | 2 | 245 | 224 |
| 4,670 | 2 | 247 | 98 | 245 | 224 |
| 4,690 | 243 | 106 | 3 | 243 | 225 |
| 5,099 | 263 | 166 | 2 | 241 | 226 |

Each epoch (X draining) lasts about 5X/3 rounds; the counters grow roughly in proportion to the rounds, while the
slow counters move by one or two units per epoch. When a slow counter runs out
(W, from 247 at round 4,048 down to 0 near round 8·10^7) the structure is rebuilt one level deeper: by round
1.35·10^8 a new slow counter of 4,050,072 is in place, which has only reached 4,048,735 at round 1.3·10^17. At round
1.3·10^17 the tape right of the middle reads

    00 b^3 0000 b^1537070159362836 S b^1537070159362834 0000 b^4048735 S b^12671114534198626 S b^6461945595018136
       S b^4117004193896 S b^3376187244269571 0010100 b^7713387226 0000 b^2

So the machine is a counter machine with a hierarchy of time scales: fast counters drain into each other in a
Collatz-like way (the remainders mod 3 and the parities of the counters decide the details of each epoch), and each
slower counter ticks once per epoch of the faster ones.

### Long runs

`c/macro.cpp` is a run-length simulator for this machine: two stacks of (word, count) items; a run of a block word is
crossed in one move when one copy is crossed by a window simulation that never leaves the copy and a carried word of
up to 11 cells (the `cross_r`/`cross_l` shape of the Lean library); and with `JUMP=10`, cycle jumps: when the tape at
four round ends ten rounds apart has the same words and counts changing by the same amounts (and the step counts by
the same second difference), the ten-round cycle is applied k times at once, k chosen so that every decreasing count
stays above 64.

- Checked against direct simulation: the step of every new leftmost or rightmost cell agrees in the first 5.2·10^6
  steps, and the whole tape (hash), state and step agree at 770 checkpoints up to 3·10^8 steps; the run with jumps
  agrees with the run without jumps at round 225,361 (step 2,576,019,457,943).
- `JUMP=10 ./macro 4000000000` reaches round 4·10^9 (step 8.13·10^20) in under 30 seconds; a 9-minute run reaches
  round 258,644,570,606,619,664 at step 910,373,108,489,007,266,355,143,718,592,621,383 (9.1·10^35) with no halt.
- New local words: about 70 separator words appear by round 2,700, then five new ones in the level-2 rebuild (rounds
  6.0·10^7 to 1.64·10^8), and none after that up to round 2.6·10^17 (the jumps repeat cycles exactly, so they cannot
  hide one); the 51 junction words all appear before round 2,100.

### The halting configuration

The only halt is E reading a 0. E comes only from D reading a 0, and D only from C reading a 0; a C that reads a 0
goes left to D on the cell just written, which is a 0 only if the right sweep came into C from A reading a 1 (A1 =
0RC), and then E reads the cell before, which is a 0 only if A came from C reading a 1 (C1 = 0RA). So the machine
halts exactly when a right sweep makes the moves C1, A1, C0 in a row: C enters `1 1 0` (Lean: `halts_C_even`). In the
counter picture, the right sweep crosses every counter in state A (two b's at a time, `right_A_bb`), so a halt needs a
separator or junction word that hands the sweep to the first cell of a b-run in state C. None of the words met does,
and in the drain phase Lean proves the rounds run without halting.

## What Lean proves

- `lean/Rules.lean`: the shift rules for `(11)^n` and `halts_C_even` (C going right over `1^(2n+2) 0` halts).
- `lean/Macro.lean` (written by `py/gen_macro.py` with `bbtools.symtm`): the shift rules of the decode,
  `left_F_dense` (19 steps a block), `right_C_sparse` (53), `left_F_b` (11 a b) and `right_A_bb` (14 a pair), and
  `drain10`: ten rounds of the drain phase, for every middle length n, counters X = 2x+8, Y = 2y+3, Z = 2z+2 and every
  tape R right of Z, in 720n + 288x + 144y + 21782 steps.
- `lean/Game.lean`: the game above; `halts_iff`, `blank_halts_iff`, `blankB_halts_iff`, `row27_halts`.
- `lean/Drain.lean`: `cfgD n x y z R` (the drain-phase configuration), `drain10_cfg` (ten rounds from `cfgD n (x+3) y
  z R` to `cfgD (n+14) x (y+2) (z+2) R`) and `drain_iter` (k times: `cfgD n (x+3k) y z R` reaches `cfgD (n+14k) x
  (y+2k) (z+2k) R`). The run is at `cfgD 6259 65 77 2 R` at step 1,018,027,141 (computed), so Lean then carries it
  through the next 210 rounds.

## The machine is a game on two lists of numbers (27 December 2026)

`lean/Game.lean` (kernel): between two turns the head goes right, and it only ever turns in one way. So a tape is two
lists of numbers, and a run is a game on them.

* Left of the head: runs of 1s separated by single 0s; `t` is the length of the nearest one, the others are the list L.
* Right of the head: segments `j` = `0^j 101`, some with marks: `j'` = `1 0^j 101`, `j''` = `1 1 0^j 101`. Blank at the end is
  a segment `end` with j infinite.

A **turn to m** removes the nearest run, adds 1 to the run after it (a missing run counts as 0) and puts a new segment `m`
in front. The head then starts at the front (state B). Moves:

| B at the front segment | | A at a segment, no mark | | A at a marked one | |
|---|---|---|---|---|---|
| 0 | t + 3 | **0** | mark the next segment, turn to t - 1 | 0' | put 0, 2 on the left |
| 1 | t + 1, put 2 | 1 | t + 4 | j' (j >= 1) | leaves j - 1, turn to t - 1 |
| 2 | t + 1, put 0, 2 | 2 | t + 2, put 2 | **0''** | **halt** |
| m >= 3 | leaves m - 3, turn to t | 3 | t + 2, put 0, 2 | j'' (j >= 1) | put 0, 1; B at j - 1 |
| | | j >= 4 | leaves j - 4, turn to t + 1 | | |

("put 0, 2": the runs 0 and then 2 become the nearest ones.) After every move without a turn the head is in A at the next
segment, except for j''. Three marks or more are covered in Lean; they never came up.

* `sim`, `stop`, `halts_iff`: from every such tape the machine halts iff the game stops.
* `blank_halts_iff`: **this machine halts from blank tape iff the game stops from t = 1, segments `1 end`.**
* `blankB_halts_iff`: the twin `1RB1RD_1LC0RD_0LE1RD_1RA0RB_---1LF_1RA0LF` halts iff it stops from t = 1, segments `0 end`.

**What a halt needs.** Reading the moves: numbers on the left stay even apart from the nearest run, which is odd in B and even in A, and
every new front segment is odd. A segment gets its first mark only when an unmarked 0 stands before it, and its second
mark in the same way. In both halting rows below the end is the same: `0 1 0'`, then `m 1' 0'`, then `m 0 0'`, then `m 0''`. In the
run from blank tape a segment before a marked one is nearly always 2 when the head gets to it (`c/game.cpp`, 3*10^9 moves for each
machine):

| A arrives at | this machine | the twin |
|---|---|---|
| `2 0'` | 4,292 | 4,336 |
| `2 j'`, j >= 1 or the end | 21,713 | 21,812 |
| `0 2 2'` or `0 2 end'` (the 2 gets a mark: first link of the chain) | 1 | 2 |
| `0 2 0'` or `0 1 0'` (the same with the 0' that can halt) | 0 | 0 |

## The right end alone (27 December 2026)

In the game above the middle is 8 8 8 ... in the right list and 10 10 10 ... in the left one. The head always enters and leaves
it in the same way, so one round to the right end and back is a **map on a short list**: the right list after the 8s
(`c/rightend.cpp`). Counters are runs of 0 in it (a counter `b^c` is c - 1 zeros), so the list is short even when the counters are huge.
The map gave the lists of the full game in 650 rounds in a row for each of the two machines (computed, not proved). When a stretch of
rounds repeats with constant changes, it is applied many times at once (a *stage*); the lists agree with plain play over 2*10^7 rounds.

**The run from blank tape, past the slow counter.** Exact, with big integers, about half an hour:

| | this machine | the twin |
|---|---|---|
| stages | 1,540,000 | 38,569 |
| rounds | 10^33,726 | 10^842 (10^1390 by `accbig`, see its README) |
| halt | none | none |
| lists with `0 1 0'`, the pattern before both known halts | 0 (looked for in the first 23,058 stages, 10^508 rounds) | 0 |
| lists with `6 0 2` | 38, all before the first jump | 4, the last at stage 1,306 |

So the slow counter W, 4,048,735 at round 1.3*10^17, has run out (between stages 1,340,000 and 1,360,000, near round 10^29,500), and the machine
does not halt there. This was the event the odds below had been waiting for. The list at stage 1,540,000:

    6 0^60  2 4 0^[33,726 digits]  2 4 0^[33,725]  4 0^[29,538]  2 4 0^[33,726]  2 4 0^[33,726]  2 4 0^[33,725]  2 4 0^[33,726]
       2 4 0^[33,725]  2 4 0^[33,721]  2 4 0^[33,560]  2 4 0^[33,696]  2 4 0^[30,416]  2 4 0^[32,732]  4 0^7713387205
       2 4 0^[11,022]  2 4 0 2 4 0^[210]  4 0 end

The next slow counter, `4 0^[29,538 digits]`, loses 3 zeros a stage at best, so it lasts about 10^29,537 stages or more, out of reach for this program.
All 48.6 million times that a 0 marked a 0 on the way were of the two kinds already seen in the first few hundred rounds.

**What a halt needs, seen from the right end.** Halts from made-up lists come from a `6 0 2` near the end of the list, which turns
into `3 0 1 0'` or `8 0 1 0'` when the counter before it runs out; that word then waits for the front to reach it.

| made-up lists | tried | halts |
|---|---|---|
| numbers 2, 4, 6 and short runs of 0 (`random general`) | 100,000 lists, 1.9*10^6 stages | 24 |
| only words the runs use, counters below 44 (`random words`) | 300 lists, 2.9*10^5 stages | 0 |
| the two runs, every counter given a new length again and again (`shorten`, lengths up to 40 and up to 14) | 8*10^6 times | 0 |
| the late lists of the two runs, one slow counter about to run out (`runout`, six kinds) | 12,000 lists | 0 |

**The two runs are not special.** The first row of the table flatters the runs: most of its halts come before the first counter
has run out, from words that the map itself hardly ever makes. After the start, random lists and the lists of the runs cannot be told apart. How
often a 0 marks a 0, by the number next on the left, in 200,000 redraws each (`shorten`):

| next on the left | 0 | 4 | 6 | 8 | 10 | 12 | 14 | halts |
|---|---|---|---|---|---|---|---|---|
| the two runs | 9 | 781,898 | 3 | 23,312 | 29,886,622 | 4,823 | 1,322 | 0 |
| random lists (`any`) | 16 | 767,562 | 3 | 23,121 | 29,880,722 | 4,823 | 1,376 | 0 |

**The runs' own lists can halt when only counter lengths change, even when remainders are kept.** `py/chains.json` holds five chains. Each starts at
the list of a run from blank tape after 300 rounds; again and again it plays some rounds and then changes the lengths of some runs of 0, and
nothing else. The last list halts.

| run | changed lengths | changes by multiples of | number of changes | last list halts in round | the machine itself halts after |
|---|---|---|---|---|---|
| this machine | 6 or more | 1 | 20 | 384 | 20,112,001 steps |
| this machine | 12 or more | 12 | 27 | 430 | 23,565,343 steps |
| the twin | 12 or more | 12 | 25 | 413 | 22,152,276 steps |
| this machine | 32 or more | 32 | 37 | 1,045 | 90,684,804 steps |
| this machine | 35 or more | 35 | 22 | 1,743 | 212,472,760 steps |

`py/redraws.py` plays every move of these chains by the rules of `lean/Game.lean`, without shortcuts, checks every change, and in the end runs the
machine itself on the tape of the run with the last list as its right end (last column).

So **no proof that the machine runs forever can rest on a set of lists that knows the long counters only by their remainder** modulo a divisor of
12, 32 or 35 (so every modulus from 1 to 8 is out): a set that holds the run and is closed under the rules would hold the last list
of a chain too. A finite automaton that reads the list sees a long run of 0 in just this way, by a remainder, so this also explains why the searches for
closed sets failed. Other moduli were not reached: 60, 64 and 210 gave nothing in about 600,000 tries each, where counters take
long to run out and few new words turned up.

These halts are rare unless one looks for them. Random redraws gave none in 8 million. `rare`, which kept one list for each of 121,869 words met between
counters and redrew the counters of each 20 times, gave 2 in 2,437,380 lists. `search` always goes on from lists with words not met before; it finds
dozens a minute (12 at a time: 26 halts in 509,000 tries; 32: 26 in 1,026,000; 35: 183 in 1,115,000).

## A tape made of the words 00 and 101 can halt

The section after this one asks whether such a row can halt. It can (`row27_halts`, kernel): with T = 101 and . = 00

    TTT.TT.TT.T.TT.TT.TTT.TT.TT            halts after 146,393 steps (10,409 turns)
    TT.T.T..TT...TT.TTTTTT...TT.TT.T.T.T.T.TTT     halts after 360,903 steps

Such rows are rare: 1 of 400,000 random rows of at most 20 words 101 within 20,000 moves, 1 of 4,000 rows of at most 60 within
10^6 moves. The rows with at most 16 words do not halt within 10^5 steps. The empty row reaches, after
one turn, the position of this machine's run from blank tape (`1 end`), so no property of all rows of 00 and 101 can prove that the machine runs forever.

## No halt in 10<sup>5000</sup> steps, in Lean (27 December 2026)

**Proved** (`lean/Fast.lean`; the long runs in `lean/FastRun.lean` with `native_decide`). The game of `lean/Game.lean` is played with runs of equal
numbers kept as one entry. Four kinds of runs are crossed at once: 8s to the right (they become 10s on the left), 0s to the right (2s), 10s to the
left (8s) and 2s to the left (0s). The 133 moves at the left end of the tape are the same after every trip and are done as one. When the lists
change by constant amounts every ten trips, one such period is played with variables in place of the lengths, and all periods that fit are
done at once. Every part is a theorem; only the choice of what to try is not.

- `run_big`: this machine does not halt in the first 10<sup>5000</sup> steps.
- `run_big_twin`: neither does the twin [`1RB1RD_1LC0RD_0LE1RD_1RA0RB_---1LF_1RA0LF`](../1RB1RD_1LC0RD_0LE1RD_1RA0RB_---1LF_1RA0LF/README.md).

Together they take 6 minutes. The number counted is moves of the game, each at least one step, so the true step numbers are larger. The same program, compiled on its own,
also went to 10<sup>10,000</sup> moves for both machines without a halt (7 minutes each; not in Lean).
The section "No halt in 10<sup>60</sup> steps" below is the earlier bound: 53 s there, 1 s here.

## Kinds of tape ends, and a search for a small proof (27 December 2026)

The same table started in another state is `1RB1RD_1LC0RD_0LE1RD_1RA0RB_---1LF_1RA0LF`; everything here was tried for both
runs. Cells and words are the same in both, only the state names differ.

**Made-up families where a halt is rare** (`c/wordtapes.cpp`). Blank left of the head, state F on a 0, then a 0 and a
row of words. S = `001010000` is `00 101 00 00`, so counters `(101)^c` and most separators are rows of `00` and `101`.

| words | rows tried | halt |
|---|---|---|
| 00, 101 | every row of at most 16 words (131,070), 10^5 steps | 0 |
| 00, 101 | 3,000 random rows, 5*10^6 steps | 0 |
| 00, 101, 1011010 | 6,000 random rows, 3*10^5 steps | 0 |
| 00, 101, 101001011 | 6,000 random rows, 3*10^5 steps | 0 |
| 00, 101, 1011010, 101001011 | 6,000 random rows, 3*10^5 steps | 5 |
| 0, 101 | 6,000 random rows, 3*10^5 steps | 55 |

That no row of 00 and 101 halts was a conjecture for an hour; it is false (section above). The family is not closed under the machine (words such as `1011010`
appear by themselves), and with both extra words rows can halt:
`101001011 1011010 101001011 00 101 1011010` is the only one among the 5,460 rows of at most 6 of the four words
(10^6 steps).

**Few kinds of tape ends** (`c/tailkinds.cpp`). Cut the tape of the run anywhere right of the head. Call two right ends
the same kind if no sampled context (left part, state, a few cells) halts within N steps with one and not with the other.
Thousands of different ends of the run fall into only 11 to 21 kinds (100 contexts), and the kind of a longer end is
given by the kind of the shorter one and the new cell, with few or no exceptions. That is an automaton, almost complete:
a handful of transitions never occur in the run.

If those could be filled in so that no halt is reachable (left parts kept exactly, right parts known by their kind), the
machine would be proved not to halt. They cannot, with the kinds seen in these samples: the search over all completions
is exhaustive for the runs below.

| machine | kinds in the sample | extra free kinds | completions that avoid the halt |
|---|---|---|---|
| `1RB1RD_1LC0RD_0LE1RD_1RA0RB_---1LF_1RA0LF` | 18 | 0 | none (exhaustive) |
| `1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF` | 13 | 1 | none (exhaustive) |

Other samples and sizes (24 to 30 kinds, or two or three extra kinds) ran out of time without a set. A learning loop that
splits kinds at every false alarm did not settle either: after 80 to 100 seconds it was at 1,000 to 7,000 kinds and still
growing, from the right end and from the left. So there is no proof of this type with the kinds of these samples; a larger one is not
excluded.

## Status

Open. The macro behaviour is decoded (computed, and proved in Lean for the drain phase), the halting condition is
known exactly, and no halt occurs in 10^5000 steps (Lean, compiled code), nor in 10^33,726 rounds of the right end played alone.

- What is open: the epoch transitions (what happens when a counter runs out) are read off the simulation, not proved,
  and there is no proof that no separator word ever hands state C to a b-run. A proof would need the finite set of
  epoch rules (with the parities and remainders mod 3 of the counters) and an invariant showing the set is closed at
  every level of the hierarchy.
- Halting odds: the slow counter W has run out without a halt (section "The right end alone"), and 8 million redrawn counter lengths gave none.
  But halts exist among the run's own lists with other counter lengths, and the run behaves like a random list. If the
  remainders of the counters act like random numbers, a halt would come sooner or later, far beyond any simulation. No number is given for this.

## Notes for later

- An invariant has to know more about the long counters than remainders (`py/redraws.py`), for example how they compare with each other. Find
  out whether every modulus fails: a family of chains for all moduli would rule out every finite automaton.
- Prove in Lean that the middle is always crossed in the same way, so that the short list alone decides the halt.
- Use the game (`lean/Game.lean`): show that `0 2 0'` and `0 1 0'` never come up. Counters `(101)^c` are
  c - 1 zeros in a row in the list, so the epoch rules become statements about lists of numbers.
- Look for an invariant on the separator words (they all hand state A to the next counter).

## No halt in 10<sup>60</sup> steps, in Lean (27 December 2026)

`rsim_long` (`lean/RSimLong.lean`, `native_decide`): no halt in the first 10<sup>60</sup> steps from blank tape, by the
checked accelerated simulator `tools/lean/TM/RSim.lean`, in which every move and every jump over repeated stretches is
proved. It uses no rule of this folder. The bound in Lean was 10<sup>7</sup> before. The machine stays open.

```sh
holdouts/1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF/lean/check_big.sh      # 53 s
```

## Pages

- [`pages/holdouts/1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF/explainer.html`](../../pages/holdouts/1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF/explainer.html)
- [`pages/holdouts/1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF/proof-status.html`](../../pages/holdouts/1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF/lean/check.sh
holdouts/1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF/lean/check_fast.sh      # 10^5000 steps for both machines, 6 minutes
g++ -O2 -o macro holdouts/1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF/c/macro.cpp && JUMP=10 ./macro 4000000000 1000000000
python3 holdouts/1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF/py/gen_macro.py > Macro.lean   # regenerates lean/Macro.lean
g++ -O3 -fopenmp -o /tmp/wordtapes holdouts/1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF/c/wordtapes.cpp && /tmp/wordtapes all 16 100000 00 101          # 15 s
g++ -O3 -fopenmp -o /tmp/tailkinds holdouts/1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF/c/tailkinds.cpp
g++ -O3 -fopenmp -std=c++17 -o /tmp/game holdouts/1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF/c/game.cpp && /tmp/game blank A 3000000000       # 40 s
g++ -O3 -fopenmp -o /tmp/rightend holdouts/1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF/c/rightend.cpp -lgmpxx -lgmp
/tmp/rightend check "2 0' 0^9 2 4 0^29 6 4 0^2 2 0 2 0 1 0 end" 20000000             # jumps = plain play, 10 s
/tmp/rightend follow "2 0' 0^9 2 4 0^29 6 4 0^2 2 0 2 0 1 0 end" 1400000 20000         # past the slow counter, 35 minutes
/tmp/rightend shorten 1000 200 40 5 "2 0' 0^9 2 4 0^29 6 4 0^2 2 0 2 0 1 0 end" "4^2 0^13 2 4 0^19 6 4 0^22 2 0 1 6^2 0 end"      # 1 minute
python3 holdouts/1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF/py/redraws.py                # the five chains, 25 s
/tmp/rightend search 60 12 12 4 5 "2 0' 0^9 2 4 0^29 6 4 0^2 2 0 2 0 1 0 end"              # finds chains, changes by multiples of 12
/tmp/rightend rare 200 60 40 1 12 "2 0' 0^9 2 4 0^29 6 4 0^2 2 0 2 0 1 0 end"              # 20 s; the numbers above: rare 3000 80 30 2 20, both lists
/tmp/tailkinds 1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF 80 4000 5000 300000 6 1 40 11       # 13 kinds, none, 40 s
/tmp/tailkinds 1RB1RD_1LC0RD_0LE1RD_1RA0RB_---1LF_1RA0LF 100 6000 5000 300000 6 0 60 3      # 18 kinds, none, 60 s
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1RD_1LC0RD_0LE1RD_1RA0RB_---1LF_1RA0LF`](../1RB1RD_1LC0RD_0LE1RD_1RA0RB_---1LF_1RA0LF/README.md): rename A→D, B→A, C→B, D→C, E→E, F→F; it is this table started in state B

<!-- end of related machines -->
