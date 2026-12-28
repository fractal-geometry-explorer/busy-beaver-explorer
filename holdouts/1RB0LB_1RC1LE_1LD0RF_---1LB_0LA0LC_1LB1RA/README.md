# 1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA

bbchallenge id 154458, group G08. Whether it halts from blank tape is **open**.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LB |
| B | 1RC | 1LE |
| C | 1LD | 0RF |
| D | --- | 1LB |
| E | 0LA | 0LC |
| F | 1LB | 1RA |

## What it does

The head moves back and forth over both ends of the tape, but turns back many times at irregular places in between. The background of the tape is the alternating word `1010…`, broken every few cells by a
defect (`00`, `11`, `111`, …). The sweeps carry the background past the head (A with a 1 behind it turns `01` into
`10`; B with `11` ahead turns `0101` into `1010`) and rearrange the defects, which show no visible order.

The machine halts only when D reads a 0; D is entered from C reading a 0, so `0 C> 0` halts, and so do
`0 0 E> 1`, `0 0 1 B> 1` and `0 0 A> 0 1` a few steps later.

## What is proved, and where

- `lean/Blank.lean` (generated): the halting configurations; no halt in 10⁴ steps (kernel) and 10⁷ (`native_decide`).
- `lean/Rules.lean` (kernel, written by `py/rules.py`): the two crossings of the background (`walk_A`, `walk_B`)
  and the halting situations (`halt_C`, `halt_E`, `halt_B`, `halt_A`).
- `c/visits.c` (trusted, our code): in the first 2·10⁸ steps the machine is in state D 7,101,514 times, always on a 1.

## What is open, next steps

The question itself. The tape is a word over three letters with drifting walls (section of 27 December); how a wall moves is not known as a rule.

**Later**: set aside after the first pass.

## Deciders tried (F11, 13 November 2026)

None closes. Each reaches a halting configuration in its abstraction, which says nothing about halting.

- n-gram CPS (`tools/c/ngramcps.c`), equal widths on both sides: a halting local configuration is reached with plain up to width 24, history 1 up to width 24, history 2 up to width 24, history 3 up to width 24, LRU history up to width 8 (larger widths ran out of the 150 s or 60 million configuration budget).
- n-gram CPS with every cell tagged by its position mod p: fails for p = 2 up to width 20, p = 3 up to width 20, p = 4 up to width 20, p = 6 up to width 20.
- n-gram CPS where each side also carries the state of a small automaton that has read that side from the far end (every automaton with up to 3 states on both sides, or 4 states on one side), with position mod 1..4 and widths 4, 6, 8: no closed set without a halt in all 120 parameter sets.
- Run-length windows (the K nearest runs of equal macro cells on each side, run lengths kept exactly below T and mod M above): fails for all 72 parameter sets (cells of 1 to 4 bits, K = 2, 4, 6, T = 2, 4, M = 1, 2, 4).
- Two-automaton closed tape language by SAT (a deterministic automaton reading each side inward, n states each, CaDiCaL): no solution for n = 2..8; n = 9 not finished in 150 s.

## Where a halt can come from

`lean/Route.lean` (kernel, written by `py/route.py`): `halt_route`, two steps before any halt the machine is in one
of: E with 0 two left, 0 left, 1 under the head.

## No halt in 10¹² steps (27 December 2026)

`tools/lean/far/Runs.lean`, by the run of `tools/lean/TM/FlatRun.lean` (blocks of 12 cells in a flat array, `native_decide`, 14 minutes):
the machine makes 10¹² steps from blank tape without halting.

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA/lean/check.sh
python3 holdouts/1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA/py/rules.py     # rewrites lean/Rules.lean
python3 holdouts/1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA/py/turns.py 3e6 50
```

## Where it can halt (24 December 2026)

`lean/Untouched.lean` (kernel, written by `tools/haltside/lean_cert.py`): `halt_untouched`, if the run from blank tape halts, the
head is then on a cell it has never visited, with untouched tape all the way to the left. How often the head reaches that end is in
[HALT_SIDE.md](../HALT_SIDE.md).

## The repeating left end does not settle it (25 December 2026)

The left end is the only place where the machine can halt, and it repeats, so item 3 of the 25 December brainstorm
asked for a proof that it repeats for every tape further right. **That statement is false for the first 64 cells.**

- **What repeats.** The left end grows 6 cells at a time, alternately after a short trip (25 cells) and a long one.
  In 6·10⁹ steps, 7,407 of the 7,408 long trips cross the point 28 cells from the end in the same way: out in state F,
  back in B, out in C, back in B, out in A, back in E (`c/leftend_crossings.cpp`). The first 64 cells alternate between two words.
- **Why that is no proof.** `lean/LeftEnd.lean` (kernel): the real run reaches the left end with each of the two words
  (steps 6,732 and 135,958), and the same 64 cells in front of another tape halt after 7,784 and 6,706 steps
  (`left_end_not_enough`). The tapes come from `c/leftend_search.cpp`. They are not tapes of the real run.
- **How rare it is.** With the first D cells real and random cells beyond (`c/leftend_odds.cpp`, halts within 20 extensions):

  | D | 32 | 36 | 40 | 44 | 48 | 56 | 64 |
  |---|---|---|---|---|---|---|---|
  | tries | 83,166 | 82,084 | 76,890 | 75,368 | 72,174 | 67,488 | 62,371 |
  | halts | 2,519 | 812 | 246 | 55 | 4 | 0 | 0 |

  In the real run the ordered part gets longer: at least 302 cells from round 609 to round 10,390, then at least 1,387 up
  to 6.7·10⁹ steps (period 32 rounds, `c/leftend_order.cpp`). So a halt looks very unlikely, but this is a measurement.
- **Windows with cell histories.** The frontier-window search was repeated with the last 1, 2 and 4 transitions stored
  on each cell beyond the window (windows of 28, 40 and 64 cells). It still derives a halt or runs out of time (10 s each).

**Next.** A proof needs a property of the disordered tape further right that limits how often the head is sent back
across a cut in one long trip. On random tapes the number of crossings has a long tail; whether the real tape has a bound is not known.

## How much of the ordered left end can be lost (25 December 2026)

`c/tail_loss.cpp` keeps the first D cells of a real left end, puts 60,000 random cells behind them and follows 60 rounds (measured, 35
seconds of trials for each D; no trial halted). "Agree" compares the end with every end of the real run after round 1,000.

| D | trials | different words in the first 32 / 48 / 64 / 96 cells | trials in which fewer than 40 cells agree at some round |
|---|---|---|---|
| 60 | 9,866 | 10 / 41 / 214 / 11,614 | 9,427 |
| 120 | 9,040 | 1 / 5 / 31 / 314 | 2,692 |
| 240 | 7,914 | 1 / 3 / 9 / 34 | 550 |
| 400 | 6,816 | 1 / 1 / 1 / 4 | 0 |

- A longer ordered part protects the end better, but there is no depth at which the loss stops: with 400 cells kept, agreement with the real
  end shrank to less than 160 cells in 451 trials (7 percent). The guided search `c/leftend_search.cpp` found no halt
  for D = 60 to 200 in 45 seconds each; that does not exclude one (for 64 cells `lean/LeftEnd.lean` has one).
- The exact method that settled `1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA` does not carry over. There every pass crosses the whole irregular
  part, so a pass is one map on words. Here the head turns back at irregular places in the middle: on a tape of 15,220 cells it turned more than 200
  times (each time after more than 40 cells) between two visits to the left end, at places that wander like a random walk.

## The tape is a word over three letters (27 December 2026, `c/letters.cpp`)

At every long-round visit of the head to a new left cell (state E; 12,054 visits, 10^9 steps, all checked; proved for all visits in the next section) the whole tape is a word over

| letter | cells |
|---|---|
| a | `100` |
| B | `1010` |
| c | `1110` |

and ends in `101` (once each in `1` and `111`, at the start of the run). So `10` never stands alone, and what looked like a soup of defects is an ordinary word such as
`aacaaBcaaaaaacaaaaBc…`. Random words of letters on a blank tape keep this shape too (4,500 visits, three words), as long as they do not halt; many random words do halt, at the left end.

**Walls.** Between B and c the letter a comes almost always in runs of even length. A run of odd length is a wall. On tapes of 6,000 random cells
with no, one and two walls put in by hand:

* a wall drifts to the left end by about 1 to 1.5 cells per visit (counted from the left end, which itself moves 3 cells);
* new walls come up near the right end only;
* their number also goes down at times, so walls can cancel (not looked at one by one).

The real run had 13 walls after 2,000 visits, 37 after 8,000 and 41 after 12,000.

**Why the left end repeats.** Its order (section of 25 December) is bounded by the walls that stay with it: at distances 47, 108 and 153 cells from the end
on every 2,000th visit from 2,000 to 12,000, often with a fourth near 310 to 330. The fifth and later ones come and go. Between visits 2,000 and
40,000 (1.1·10^10 steps) the word at the left end agreed with the one 64 visits earlier on at least 297 cells each time, and on up to 3,036.

**How well the walls protect it** (`c/left_windows.cpp`). Keep D cells of the real left end, put 200 cells of random letters behind them, follow 100 visits, and look at the first
31 cells whenever the head leaves them to the right. In the real run there are 4 such windows (with the state).

| D | trials | trials with a new window | halts before that |
|---|---|---|---|
| 24 | 17,814 | 2,559 | 0 |
| 30 | 14,809 | 43 | 0 |
| 40 | 62,654 | 8 | 0 |
| 60 | 55,697 | 4 | 0 |
| 90 | 52,314 | 0 | 0 |
| 130 | 48,197 | 0 | 0 |

So words of letters disturb the end far less than the random cells of the earlier tables, but there is no depth from which four windows are provably all: at 60 cells the end can still be broken.
A proof by a closed set of left windows therefore fails here too, and has to say which walls can arrive one after another. The picture is that of
`1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB`: walls that drift to the left end, with contents that behave like coin flips.

**Next.** Find the rule by which a wall moves; see "How one pass acts on the letters" below.

```sh
g++ -O2 -o letters holdouts/1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA/c/letters.cpp && ./letters 1e9 2000 && ./letters random 1 1500
g++ -O2 -o left_windows holdouts/1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA/c/left_windows.cpp && ./left_windows 60 200 45 60
```

## The large picture, and one trip through the irregular part (27 December 2026, `c/stretch.cpp`)

Measured, not proved.

**The tape is one plain stretch and one irregular part, in fixed proportions.** From 10^6 to 1.6·10^10 steps, near the right end there is a single
alternating stretch `1010…`; left of it the tape is irregular. All lengths grow by the same factor:

| steps | tape | alternating stretch | its share of the tape | share of the steps spent in it |
|---|---|---|---|---|
| 1.6·10^7 | 6,019 | 2,156 | 0.36 | 0.31 |
| 2.56·10^8 | 24,256 | 8,744 | 0.36 | 0.32 |
| 1.64·10^10 | 194,413 | 69,528 | 0.36 | 0.32 |

So a simulator that jumps over the plain stretch saves only a third of the work. A much longer run needs a rule for the irregular part.

**No short rule was found for a trip there and back.** For 150 trips through irregular pieces (69,035 cells in all, from step 5·10^7) the cells before
and after the trip were compared at the same places. No linear rule over GF(2) fits in any of 8 other trips tried one by one, from step 10^8 (8 cells to each side before the trip and the last 8 cells after it).
The best table tried, with the 12 cells before and after a place and the last 6 new cells, still misses 1,590 of 60,035 cells (2.6 percent).
This does not exclude a rule that remembers something from farther away. In `1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD` a trip leaves the data between its
breaks as it was, which is why that machine could be run to 10^400 steps; here each trip rewrites the word, so that method does not carry over as it stands.

```sh
g++ -O2 -o stretch holdouts/1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA/c/stretch.cpp && ./stretch 2e10     # 4 minutes
```

## The letters are proved (27 December 2026, `lean/Letters.lean`)

Lean's kernel proves, for every step from the fifth on:

* `word_at_left_end`: whenever the head is in state E on a 0 with only blank cells to the left, the cells right of it are a word over `100`, `1010`, `1110`, then `101`, `111`
  or `1`, then blank tape.
* `halt_at_left_end`: a halt comes only in state D with only blank cells to the left. This was known (`lean/Untouched.lean`); here it follows from the same set.

**How the set was found** (`py/letters_set.py`). The cells right of the head are read from the far end by an automaton that knows the letters, lets up to 4 cells near the
head fit no letter yet, and remembers the last 3 cells (51 states). For a fixed automaton on one side, the cells that can stand on the other side form a regular language, which a
saturation computes exactly, as for pushdown systems. It has 15 states here. The set has 485 situations and is closed; its only halt is the one at the left end.

**What it does not do.** The set allows every word of letters, and some words halt (`BB`, `aB`). Remembering more of the cells next to the head (up to 26 were tried) does not
exclude the halt.

## How one pass acts on the letters, and why this is no proof (27 December 2026, `c/pass.cpp`)

Take a cut and look at one trip of the head to the right of it and back. The program records the state going out, the first L cells beyond the cut, and what comes back
(the state and the next three cells), over 62 cuts, for trips that go more than 40 cells beyond the cut (46,885 trips up to step 8·10^7; measured).

* Where the cells beyond the cut are letters mixed as usual (20,291 trips), the answer is nearly always fixed by few of them: with the first 12 cells known 1,009 trips
  differ from the commonest answer, with 18 cells 289, with 24 cells 74.
* Where they alternate, `1010…` (26,594 trips, mostly the stretch `BBBB…` at the right end), 24 cells do not help: half of the trips differ. The answer depends on what comes after the stretch.

So a pass acts on the mixed part of the tape almost as a local rule. What is not local is how many passes a place gets, because passes turn back at the walls. That is the picture of
`1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB`, where the same two facts are proved.

Between long visits the word behind `ccaaBc` starts with a fixed pattern (`aaaaaac aaaB c aac …`, the wall is the `aaa`) and behind it letters that repeat with period 2, 4, 8, … visits;
beyond the next walls the letters look random. Closing "a word over 100, 1010, 1110" under the moves is proved (`word_at_left_end`), but it does not decide the machine, since
words such as `BB…` and `aB…` halt. A finer closed form would have to say which walls can reach the left end, and no such form was found.

```sh
g++ -O2 -o pass holdouts/1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA/c/pass.cpp && ./pass
```
