# 1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE

bbchallenge id 34042. One of the six-state holdouts whose halting from blank tape is open.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LF |
| B | 1LC | 0RD |
| C | --- | 1LD |
| D | 1RB | 1RE |
| E | 1LA | 0LB |
| F | 0LA | 0LE |

## What it does

Family: **Collatz-like (4n/3) + counter list.**

Write `a` for `10` and `c` for `100`. The right end of the tape holds one long block that changes its encoding
from round to round, `1^N` -> `c^(N/3)` -> `a^(2N/3)` -> ones again, while a list of counters on the left (runs
`a^x` separated by runs of ones whose lengths are multiples of 6) is updated once per round.

* **The transfer (computed, see the legs printed by the scratch tools).** In the main phase the head zigzags between
  the right end and the frontier of a `c`-block: each trip turns one `100` into two `10`s at the right end, so
  `... c^k 1 a^j A> 11` becomes `... c^(k-1) 1^2 B> a^(j+2) 11` and the tape grows by one cell on the right per
  trip (the square-root side). Example from the run: `c^47 1 a^409` at step 1,133,048 becomes `c^9 1^2 a^484`
  at step 1,200,211.
* **Rounds.** When a block is used up the head works through the counters on the left (the cells next to the left
  end change, which is the only time the tape grows on the left: the logarithmic side), and the long block is
  re-encoded. The long block grows by about 4/3 from round to round, as for 1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD
  (a related machine with the same first two states), but here the left part is not a short tail: its blocks
  (`a^174`, `a^354`, `a^750`, ...) grow too.

Round starts seen at the left end, `A> 0 0 P 1^N` (blank on both sides):

| step | P (counters) | N |
|---|---|---|
| 81,124,580 | `a 1^2 a^14 1^6 a^7 1^24 a^8 1^24 a^656` | 8,750 |
| 311,459,565 | `a 1^18 a^8 1^24 a^8 1^12 a^84` | 22,510 (then `a 1^2`) |
| 547,364,700 | `a 1^18 a^20 1^12 a^26 1^12 a^174` | 29,966 |
| 962,962,904 | `a 1^14 a^20 1^36 a^14 1^48 a^354` | 39,758 |
| 1,709,490,191 | `a 1^22 a^8 1^24 a^8 1^36 a^38 1^24 a^750` | 52,630 (then `a 1 a^4 1^2`) |
| 5,363,706,536 | `a 1^26 a^26 1^12 a^26 1^18 a 1^36 a` | 97,478 |

**Halting.** The machine stops on C reading 0; C is entered only from B on a 0 (`1LC`), so a halt needs the head in
B on a 0 with a 0 on its left. In the run B meets 0s only next to a run of ones (`1^2 B> ...`).

No rule for a whole round is known yet, so the halting question has not been reduced to a map.

## Status

Open. Lean, kernel: the halting configurations, the six shift rules (`lean/Rules.lean`), four visit-to-visit rules, the rule for one number for all sizes, that the big block keeps its length until a round ends, and rows with several marks. Lean, compiled evaluation: **no halt in the first 10^4,990 steps** (checked accelerated simulator `tools/lean/TM/RSim.lean`). Trusted, not proved: no halt in 6.62·10^27,877 steps (region-memo accelerator). Measured: the left part is a list of numbers with fixed remainders mod 6 (see below); made-up lists with those remainders never halted, and redrawn copies of the real tapes ran 7.4 million decades of steps without a halt (see *A fast exact simulator*). Missing: the rule for a whole round, which would turn the question into one Collatz-like map.

## The left part is a list of numbers that shifts and doubles (25 December 2026)

This holds for this table from both starts, this machine and `1RB0RC_1LC1RF_1RE0LD_1LC1LA_---1RD_0RB0RA` (mirrored). At a visit to the
left end write `1^k` for k single ones and `[m]` for m ones in a row, all set apart by one 0. The tape is then

    1^k0 [m1] 1^k1 [m2] 1^k2 ... [mn] 1^kn [N] (short end)

with N the long block. For example at step 547,364,700: `1^1 [19] 1^19 [13] 1^25 [13] 1^173 [29966]`.

- **Remainders (observed).** Away from the two ends every m is 1 mod 6 and every k is 0 or 1 mod 6. The accelerated run
  (`py/lists.py`, 7 minutes each) was read at 166,804 visits to the left end, to past step 10^10,500 from both starts:
  five or more places from the big block, 0 of 21,004 numbers have another remainder. Next to the big block it is not a law: there
  about one number in ten does (gaps 3 or 5 mod 6), and this is gone before the number is five places away.
- **A pass shifts the list by one place (observed, read off by hand on 5 passes to step 1.7·10^10).** A run `[6b+1]` becomes a gap of
  6b or 6b + 1, a gap of 6a or 6a + 1 becomes a run `[12a+1]`, and a new first run `[2k+3]` is made from the first gap.
  So a number doubles every second pass. From the example the next list is
  `1^1 [15] 1^19 [37] 1^13 [49] 1^353 [39758]`: 19 to 19, 19 to 37, 13 to 13, 25 to 49. The last run and gap are joined
  (2·173 + 13 - 6 = 353), N grows by 4/3, and once N has eaten the last gap the list loses its end. Many changes between
  two settled lists are not a single pass; the rule at the big block is not known.
- **When it halts (heuristic).** `c/lists.c` starts the table on made-up lists. With free numbers 51 of 300,000 starts halt within 10^5 steps, and with
  only the runs right (gaps free) 3 of 300,000. With only the gaps right (runs free) none of 300,000 did here, but 1 of
  400,000 did in an earlier version of the test. With all remainders right none of 560,000 halts, and none of
  600,000 with exceptions as seen next to the big block (10^5 to 10^6 steps each). So the remainders seem to be what keeps
  the machine from halting. This is evidence for non-halting, not a proof.
- **What one visit does to one number (observed, 732 of 732 visits).** A change travels through the list as a mark, a run
  of two ones, that moves one number to the left per visit to the left end. With `g [m] h [2] k` around the mark,

      g [m] h [2] k   ->   g-3 [2] m-1 [M] k+1      M = 2h+7 if h is 0 mod 3, 2h+5 if h is 1 mod 3

  The mark took 3 from the gap G when it came (h = G - 3), so M is 12a + 1 for G = 6a and for G = 6a + 1, and the run
  `[6b+1]` becomes the gap 6b, or 6b + 1 once the mark has moved on. So this rule alone keeps the remainders away from the ends; a gap that
  is 2 mod 3 has no such rule. Check: `py/step.py 0 160`, made-up lists with 6 to 8 gaps, visits in which the big block does not reach the
  mark.
- **That rule is proved in Lean (26 December 2026).** `lean/OneNumber.lean`, theorem `one_number`, no `sorry`: each time the head comes in from the
  right as `A> 1010` it leaves again to the right, in B or E, whatever is there. 2b+3 such turns do

      W (10)^(g+3) (100)^(2b+2) (10)^h 100 (10)^(k+1) Z   ->   W' (10)^g 100 (10)^(6b+7) (100)^(2t+2) (10)^(k+2) Z

  for h = 3t+1 and h = 3t+2, all sizes, and any row of gaps `(10)^n` and runs `(100)^(2r)` as Z and in W. W starts at the blank left end,
  and only its first gap changes: it grows by 2. A gap `(10)^(n+1)` here is the number n of the list, a run `(100)^(2r)` the number `[6r+1]`,
  the single `100` the mark `[2]`, which gives the rule above (this reading is not part of the theorem). The first turn makes a mark `110` and a new run, each of the next 2b+1 turns moves
  one `100` from the old run into the gap, and only the last turn reaches the left end. The parts are proved by `py/number_rules.py` (`lean/NumberRules.lean`). The theorem
  does not say how the big block sends the head in again; the next point does.
- **The right end is proved too, up to one case (26 December 2026).** `lean/RightEnd.lean`: the head leaves the row in B (`1 B>`) or E (`101 E>`)
  and comes back as `A> 1010`, and what stands to the right changes by a small table, for all sizes:

  | right end | after B | after E |
  |---|---|---|
  | block, first form: `1^(6m+11) 011` | second form | second form |
  | block, second form: `1^(6m+14)` | first form | a round ends |
  | last gap `(10)^n 11` | one `10` fewer | gap with a flaw |
  | gap with a flaw, `(10)^n 11 01010 1011` or `(10)^n 111 01010 11` | the other flaw (one `10` fewer every second time) | a round ends |

  So the block keeps its length for as long as numbers of the row are rewritten (`number_with_block`, whole tapes with blank on both sides).
  `lean/RoundEnd.lean`, theorem `round_end`, is the case "second form, E" with a last gap of at least 3: the 6m+14 ones become a last gap `(10)^(4m+10)`, with a
  single `100` in front of it. The parts are proved by `py/number_rules.py end`; `py/check_right_end.py` compares the theorems with the plain machine.
  `lean/NewBlock.lean` has the other round end, where a gap with a flaw turns into the next block, in two of its six cases (three remainders of the
  gap mod 3, two forms): behind a row that ends in a run, `(10)^(3a+4) 11 01010 1011` and `(10)^(3a+3) 111 01010 11` both become the block `1^(6a+14)`, and the run
  gets a new mark. So a block of 6m+14 ones becomes a gap of 4m+10 pairs, and n pairs become a block of about 2n ones: 4/3 per round. In the other four cases a second
  mark appears inside the new block (the real run meets such a case at step 346,890).
- **Rows with several marks (Lean, 27 December 2026).** `lean/ManyMarks.lean`, for all sizes. Let `L (10)^(g+4) 110 (10)^y` be a mark with a used-up run. If L sends the
  head back in B, the head bounces off the mark and goes into L a second time. Back in B again, the mark goes and the gaps join: `L'' (10)^(g+y+3)` (`turn_merge`; in the real run
  gaps 26 and 21 become 46 this way). Back in E with `(100)^2` at the end of L'', the gap becomes a run with a new mark left of it (`turn_split0/1`), and with a second mark
  inside if g is 2 mod 3 (`turn_split2`). A single `100` behind a gap that is 0 mod 3, left out above, also gives two marks (`turn_two_marks`). `block_H0`, `block_H2`,
  `block_K1`, `block_K2` are the four other cases of the step from the last gap to the next block. `py/check_many_marks.py` compares all of them with the plain machine.
  Not covered: marks side by side, a mark with a gap below 4 (3 if the head comes back in E) left of it, runs with an odd number of `100` that the head has to cross,
  and the second return in E when L does not end in a run.
- **Small numbers matter exactly (heuristic).** `c/redraw.cpp` redraws all long stretches `1^n`, `(10)^n`, `(100)^n` on the
  tape again and again during a run, keeping remainders (mod 6, 6 and 2). With numbers kept exactly only below 7, 6 and 3,
  45 runs halt in 8.9·10^10 steps. Below 13, 12 and 6: none in 8.5·10^10 steps (one run in five or six was stopped
  because the tape got longer than 6,000 cells).
- **No finite description found.** About 230 closed-language searches that remember the nearest few numbers with their
  remainders (mod 1, 2, 3, 6, 12) all ran into a halting configuration or 10 to 40 million configurations. About 130 more
  (blocks of 6 cells; the stretches above as numbers, up to 12 of them to a side; with the last 1 to 3 visits of each cell; 44
  runs of `tools/c/ngramcps.c`) did no better: every search that finished reached a halting configuration, and those that keep numbers up to 12
  exactly, as the previous point asks for, outgrew 6 GB at 70 to 90 million configurations. Reason seen in traced cases: the
  description lets a piece from the far end of the list turn up in the middle.
- **Classes by behaviour do not close either (27 December 2026).** `tools/c/behaviour_ctl.cpp` sorts stretches of tape by how they react to the head. The
  left parts of the real tapes show few reactions (335 classes at depth 4 in 2.4·10^8 steps), but 43 settings, some with a left automaton
  completed over all words, all reached an abstract halt or kept growing (to 9·10^7 configurations).
- **The numbers next to the big block come from a small table (observed; the table is heuristic).** Call a visit to the left
  end a round end if the list ends in `1^k [N]` with a new N that is 2 mod 6. The runs from both starts (to step 10^1,630) have
  2,781 round ends with a list of at least 6 gaps, and the last two numbers before N, read exactly below 12 and mod 6 from 12 up,
  show only 25 patterns; the last three show 71, the last four 82. From one round end to the next N becomes `(4N + c)/3` with a small c that depends on the
  list, or several such steps at once.
- **The table nearly closes, and no start in it halts (heuristic).** `c/endtable.cpp` puts every pattern it finds behind made-up regular lists,
  follows them for two round ends and adds the patterns it sees. With the last two numbers it finds 40 patterns in 39,601 round ends
  (38 of them in the first 8,758), among them all 25 of the real runs. With three numbers 238, with four 368 and still
  growing slowly. 114,205 round ends in all, 0 halts. So the remainder of N mod 9, which looks random, chooses between
  a few continuations that all seem safe. A proof would have to show this for all sizes of the numbers.

What is left: exact rules for the steps of this table (they depend on where in the list the marks are when the block is used
up), the short list of row shapes not covered by `lean/ManyMarks.lean`, and an argument that these rules never lead to the halt.

## A fast exact simulator, and no late halt (26 December 2026)

`c/trips.cpp` runs this table (both starts) on 6-cell blocks with run lengths and jumps over trips that repeat; the comment at its top
says why a jump is exact. From blank tape to a tape of 10^30 cells (about 10^60 steps) takes 0.04 s, about ten times as fast as
`tools/c/late_halts.cpp`.

- **Checked** against the plain machine: all 392 and 435 visits to the end of the big block in the first 10^9 steps of the two starts, and
  6,500 random small tapes, 3,383 of which halt: no halt missed.
- **No late halt (heuristic).** With the big counts of the machine's own tapes drawn again (`rate`, 4 x 26 minutes), 147,371 runs to about
  10^68 steps gave 0 halts in 7,421,718 decades: 3,695,364 for `1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE` and 3,726,354 for
  `1RB0RC_1LC1RF_1RE0LD_1LC1LA_---1RD_0RB0RA`. So the rate is below 4*10^-7 per decade (95%). The word-queue machine
  `1RB1RF_1LC0LA_---0LD_1LE1RB_0RA0LB_1RE0RE` halted at about 1.7*10^-6, which would have given about 12 halts here.
- **Tapes settle (heuristic).** Of 10,086 random small tapes 5,238 halted, every one while shorter than 10^4 cells; 4,495 grew to 10^20
  cells without a halt and 353 were cut off. So the danger is in the first few rounds, before the remainders of the numbers have settled.

A long run in the hope of a halt is not worthwhile. The way forward is a proof that the settled rows never lose their remainders.

## For later

Where this stopped: the words (`10`, `100`, runs of ones), the transfer of a `c`-block into `a`s, and the round
starts above. Next: sample the run at each `A> 0 0` at the left end, find the rule taking `(P, N)` to the next round as
in `py/roundmap.py` of 1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD (`N` mod 3 and the shape of `P`), check it against
the run, then prove the transfer phase with `symtm` / `cycles` and iterate the map.

## Remainder classes (family survey)

- **Rounds between end events, by remainder class** (trusted). Sample the run whenever the head is in state A reading 0 with only 0s to its left. Read rightwards from the head, the tape is then `A U^m B`: one long periodic block between two short context words. For each class (A, U, B, m mod 6) the next sample is simulated for six values of m and extended as an affine map of m (with a cubic step count). Along the direct run from blank tape to 3·10^9 steps (112 events) the class map predicts the next event in all 45 rounds it applies to. This is an extrapolation checked by computation, not a proof. Command: `python3 holdouts/1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---/py/ctxround.py 1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE L A 0 check 3e9`
- **No halting class among 2,209 contexts** (heuristic). Breadth first from the starting context, with every remainder at every context (whether or not the numbers can really produce that sequence of remainders, and only for m large compared with the contexts): 2,209 contexts expanded, 4,353 found, to depth 13. None of them halts; the search is not complete (the set of contexts keeps growing), and it says nothing about a halt that needs a context as long as the block itself. 13,120 classes could not be computed (their six simulations disagree or are too long). 26 contexts longer than 300 cells were not expanded. Command: `python3 holdouts/1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---/py/ctxround.py 1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE L A 0 bfs 2209`

## Pages

- [`pages/holdouts/1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE/explainer.html`](../../pages/holdouts/1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE/explainer.html)
- [`pages/holdouts/1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE/proof-status.html`](../../pages/holdouts/1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE/lean/check.sh

```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0RC_1LC1RF_1RE0LD_1LC1LA_---1RD_0RB0RA`](../1RB0RC_1LC1RF_1RE0LD_1LC1LA_---1RD_0RB0RA/README.md): rename A→B, B→C, C→E, D→D, E→A, F→F and exchange left and right; it is this table started in state E, in a mirror

<!-- end of related machines -->
