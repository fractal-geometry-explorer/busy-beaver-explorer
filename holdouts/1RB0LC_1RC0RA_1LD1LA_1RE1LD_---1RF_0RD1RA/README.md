# 1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA

<!-- decision note: written by holdouts/decision_banner.py -->
> **Decided: it never halts**, by a proof made outside this repository. Text below may date from before the decision and call the machine open. The details are in [`status.json`](status.json).

bbchallenge id 133770. A six-state holdout (group G11, family **blocks of 4m+1 ones, binary clock**). The pages are built from [`status.json`](status.json).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LC |
| B | 1RC | 0RA |
| C | 1LD | 1LA |
| D | 1RE | 1LD |
| E | --- | 1RF |
| F | 0RD | 1RA |

## Decided outside: it never halts (27 December 2026)

[cryptids pull request 123](https://github.com/google-deepmind/cryptids/pull/123) by Javier De Jesus proves in Lean that this machine and `1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB` (the same table started in
another state) never halt. The author also reported it in [issue 1109](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/issues/1109), with a standalone version,
[bb6-block-words](https://github.com/javierdejesusda/bb6-block-words), and says that the work started from this repository's public notes on `1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA`.

- **Checked here.** Both files of the pull request (commit `11393a4e`) built with Lean 4.35.0-rc4. `is_not_halt` uses only `propext`,
  `Classical.choice` and `Quot.sound`; `leanchecker` accepts both modules; both transition tables equal ours.
- **How it goes.** The proof cuts the tape left of the head into blocks of 1s and shows that they work as a binary counter. When the counter overflows, the machine could halt, unless the head meets `111` on its right. By induction on the number of steps, with explicit bounds on the time to each overflow, every overflow does meet `111`.
- **Also in Rocq.** [busycoq pull request 161](https://github.com/ccz181078/busycoq/pull/161), by the same author, was merged into the BB6 branch on 28 December 2026 (2d3c01c) and simplified by the maintainer (81647f0). `verify/BlockWords.v` compiles here (Coq 8.20.1, 15 s; no axioms).
- **Not checked.** The proof was not read line by line. The standalone version was read but not compiled. The pull request is open, not merged.

The rest of this file is this repository's own work, written while the question was open.

## Status

Never halts (outside proof, section above). Our own part. Trusted: the clock test (tick k = 2^k applications of a map on the word, see below). Lean: the halting configurations and bounded runs (`lean/Blank.lean`); the halting context `F> 0 0 0`, the 21-step rule at the right end and 8 shift rules (`lean/Rules.lean`, kernel); that every halt passes through `F> 0 0 0` (`lean/HaltPred.lean`, kernel). C: no halt in 30,000,000,000 steps. Tested, not proved: an exact rule for the word (an odometer of binary counters) and an accelerated run through four phase changes, no halt up to a clock of 241 digits (section "The trip map"). Lean (kernel): the carry of that rule through a separator, for every width (`lean/Chain.lean`). The halt needs F to walk from the very left end of the tape to three 0s before it meets two 1s; a class V of right-end visits is closed and free of halts in every test (3,400,000 visits), with an exact boundary; it is not proved (section "What the halt needs").

## What it does

At each new cell on the right in state B the tape is mostly a list of digits `1^(4m+1) 0` (most of them 0), a big
block of 1s and `0 1 0 1 B>0`. New right cells come in bursts: `... 1^n 0 1 0 1 0 1 1 C>0` becomes
`... 1^(n+4) 0 1 0 1 B>0` in 21 steps (Lean `right_end_grow`), one more cell, then a long pause in which the head goes
to the left end and back. In the middle of a pause the digits look scrambled and the big block is cut into pieces;
at its end the list is (usually) restored and the big block is four 1s longer. The pauses double
(`py/periods.py`, 3·10^10 steps):

```
     459,930       919,858     1,839,714     3,679,426     7,358,850    14,717,698    29,435,394    58,870,786
 117,741,564   235,483,274   470,953,978   941,907,956 1,880,929,872 3,759,931,386 7,519,862,778
```

The first eight are exactly twice the previous one minus 2; the other corrections are −8, 146, −12,570, 0,
−2,886,040, −1,928,358, 6 (the larger ones when digits near the left end change). The number of head reversals per
period doubles exactly too (67,280,896 then 134,561,792 between the records at 487,921,948, 958,875,948 and
1,900,783,903). Each period is presumably one full count of a binary counter with one more digit than the last.

Halting: E (on 0) follows only D on a 0; D after C or D (moving left) gives E the 1 they wrote, so the only way in is
F on a 0 moving right: `F> 0 0 0` (Lean `halt_ctx`; the converse, that nothing else halts two steps later, `halt_iff_2`). Near misses `F> 0 0 1` at steps 257, 11,457, 16,839,809 and
2,371,684,619 (the only ones up to that step; `forbid` with `FROM`), each just after a long block was written at the
very left end: `1^54 F>0 0 1 0 1 0 1 ...` at the last one. The halt is the same picture with one more 0.

An exact rule for the word was found later (next section); the paragraph below is the earlier state.

No exact rule for a period was found. A finite-automata-reduction search
(`../1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE/c/far.c`) finds no certificate with at most 6 DFA states on either
side.

## The clock (test)

Seen at the visits of the right end in state C on a 0, the tape is `W 1^(4n+1) 0 1 0 1 1 C>0`: a block of 4n+1 ones near the right end, n
growing by one per visit along a phase, and a word W further in. The clock test of the clock family
(`../1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---/py/clocktest2.py`, the general form: any end of the tape, a prefix, a repeated unit) fits:
From the visit at step 16,962,494 (n = 8) the word at each later visit of the phase is the word at the one before after 2^k applications of one base map, up to 2^14 applications (the visit at step 252,438,652). So this is the clock structure of `holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE` (tick k = 2^k
applications of a map on the word), checked by running the machine, not proved.

It is not yet proved: the step from one visit to the next is not the template of
`holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py/gen_clock.py` (sweep the block into 0s, one trip into the
word, the smaller ticks, merge). Here the head works through the block itself like a binary counter before it goes
into the word, so the induction needs a different decomposition of the tick.

`TMRUN=./tmrun python3 ../1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---/py/clocktest2.py 1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA R C 2400000000 16962494 0 110101 1111 16`

## The trip map (exact rule, tested) and the phases

Between two increments of the clock the tape is `W | 1010 g_0 ... g_(n-2) 111 01010`, head on the last cell of `W` in
state A, moving left. `g_i` is `1110` if bit i of the trip index k is 1 and `1111` if not: the right part is a plain
binary counter. Tick n is the 2^(n-1) trips k = 0 .. 2^(n-1)-1; after the last one the counter overflows, the head
visits a new cell (`W 0 1^(4n+1) 0 1 0 1 1 C>0`) and tick n+1 starts. A trip runs inside `W` and comes back in state B.
(Cut log of tick 22: 2^21 entries in A, 2^21 exits in B.)

**One trip, on a word of blocks 4m+1.** Number the blocks of `W` from the right, starting at 0. A block at an odd
position that is longer than one cell is a *separator*. Between separators the blocks form one binary counter of
fixed width: the blocks at even positions are runs of one-bits (4e+1 cells are e ones) and the single 1s between them
are zero-bits, most significant bit on the left. A trip adds one to the rightmost counter. A counter that is all
ones (a single block) goes back to zero, and the separator on its left, of 4m+1 cells, makes the machine add one
2^(m-1) times to the counter on its left; that counter passes its own carries on in the same way. So the word is an
odometer of binary counters, and any number of trips is done by arithmetic (`py/tripmap.py`, `cap` and `adv`). The
rule was read off the table (the leftward scan in states A/C/D turns back at the first single 1 at an odd position;
on the way back each separator bounces the head 2^(m-1)-1 times) and then tested: 19,816 of 19,816 random words
(184 more run off the left end), and all 2,097,141 trips of tick 22 that do not touch the first block. Separators of
4m+2 cells pass 2^m (tested the same way, except directly before a final single 1); a block of any other length
is treated as a wall and the trip that reaches it is run on the machine.

**Phases.** When the leftmost counter is all ones and the carry reaches the first block, the trip can come back in
state D instead of B. The head then enters the clock in the wrong state, and word and clock merge: the machine eats
the low bits of the clock into the word and goes on with a longer word and a shorter clock (a new phase). This
happened in ticks 8, 19 (steps 9,362 and 14,720,768 on, both inside the plain run) and next in tick 37, trip
8,631,884,874: the word is `1^101 0 1^2 0 1^41`, the real machine started from that configuration is back in the
form above after 512,986 steps, at tick 23, trip 526,848 (= the old trip index without its low 14 bits) with a word
of 62 blocks. `tripmap.run` follows this: arithmetic for the trips, the real machine for a trip that reaches a wall
and for the phase change, then it reads word and clock off the tape again.

| phase ends in tick | at trip | word before the event | back in form after | new tick |
|---|---|---|---|---|
| 19 | 37,810 | `33, 2, 37` | 119,632 steps | 7 |
| 37 | 8,631,884,874 | `101, 2, 41` | 512,986 steps | 23 |
| 59 | 72,700,980,143,610,368 | `191, 2, 49` | 1,464,126 steps | 43 |
| 90 | 5,526,497,599,054,645,704,015,945 | `353` | not within 2·10^10 steps | |

No halt up to there (tick 89 alone is 3·10^26 trips, each some hundreds of steps). In tick 90 the form with a blank
tape right of the clock does not come back within 2·10^10 steps, so `tripmap.run` stops there.

What happens there was found afterwards (tools not in this folder yet; notes and scratch tools in the project files,
`1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA/NOTES.md`): the machine keeps the same protocol at a cut further right. A
new clock `1010 g...` grows through the old one, one group per overflow, and its tail is the rest of the old clock
instead of `111 01010`. A clock with any tail counts by plain binary increments (3,000 random clocks and tails run on
the machine, 0 wrong); only the carry out of its last group depends on the tail. A second driver built on this (the
right part alone is run on the machine at each carry into the tail) reproduces the same 27 visits and goes on: the
phases end with one-block words `1^353`, `1^361` (clock of 90 and 91 groups) and `1^953`, `1^961` (239 and 241
groups, about 10^72 trips), with no halt. After that the tape is a word, a clock of 90 groups and 484 alternating
pairs `10`; the carry into those pairs takes about 2^242 steps of the machine (measured law on small cases) and
builds a new clock at the far right, with the old clock left inside the word. Following that needs old clocks inside
the word to be handled as counter stages; this is where the work stops now.
A first attempt that stopped the trip at the word's right edge reported a halt in tick 37; that was an error of
the harness (the head leaves in state D and the run was continued on blank cells), which is why `c/trip.c` reports
the state in which the head leaves.

Checks (`py/test_tripmap.py`, all against the machine): the rule on 3,000 random words; `cap`/`adv` against
trip-by-trip runs on words with walls; the accelerated run against the machine at all 27 visits between steps 21,020
and 2.6·10^8, which includes the phase change of tick 19; the phase change of tick 37 and the visit after it.

## The carry through a separator (Lean)

`lean/Chain.lean` proves the recursion of the trip rule, with the four local rules of `lean/TripRules.lean`
(generated by `lean/trip_rules.py`). `Trip P Q` says: from state A on the last cell of the word `P 1`, the head comes
back in state B just right of the word, which is now `Q`, whatever lies right of the word.

- `trip_inc'`: a word that ends `0 1 0 1^(4n+1)` becomes `... 1 1 1 1 (0101)^n`: the binary increment.
- `clk_step`: while a separator is being crossed it is a clock `1010 g_0 .. g_(m-1)` (`1111` is 0, `1110` is 1, low
  digit left); a clock showing k < 2^m - 1 that meets the head in B shows k + 1 and sends the head back in A.
- `trip_sep`: if `P 0, P 1, ..., P 2^m` are words with a trip from each to the next, then one trip on
  `P 0 · 0 · 1^(4m+5) · 0 · 1^(4n+1)` gives `P 2^m · 0 · 1^(4m+5) · 0 · 1 (01)^(2n)`. So a separator of 4(m+1)+1
  cells passes exactly 2^m increments, for every m and n.
- `trip_turn'` and `trip_even'`: the two ways a trip ends at the last block, for every length: an odd block after
  `0 1 0` (the increment, any odd length) and an even block after a 0. `descend_two` (in `TripRules.lean`): past a
  block of two cells the scan goes on to the left.
- `trip_two_levels`: the two chained on a separator of 9 cells.
- `hop_start`, `walk_alt`, `walk_glitch`, `walk_stop` (in `TripRules.lean`) are the walk of F described in the next
  section; `walk_into_clock`: a walk over any number of `0 1` that then meets `1 0 1 0 1 1` (a clock, or any block of
  at least four cells the head has just crossed) stops there.
- `visit_x_one`: a right-end visit whose tape ends `0 1 0 1 0 1 1` (the class V below with x = 1) is followed 22
  steps later by the next visit, whose tape ends `1 1 1 1 0 1 0 1 1`; so after x = 1 comes x >= 4.

Not in Lean: separators of 4m+2 cells, other block lengths, the top block and the trips that come back in D.

## What the halt needs

Read off the table: F is entered only from E, and a walk of F over 0s can only start at a cell that A has just
cleared while the two cells left of it were 0 (`0 0 A>1`). From there F walks right: over `0 1` it writes `1 1` and goes on, over `0 0 1` it
writes `0 1 1` and goes on, on a 1 it stops (the head leaves in A), and on `0 0 0` the machine halts. So **the machine
halts exactly when such a walk reaches three 0s before it reaches two 1s in a row**.

- In 3,000,000,000 steps from blank tape F reads a 0 in 14 walks, each starting two cells from the left end of the
  tape (`c/hopscan.c`); each ends on two 1s in a row, at most one `0 0 1` on the way.
- Every word of at most 5 blocks of length at most 6, with every clock of at most 2 digits attached (65,310
  configurations, 20,000 steps each, 2,124,729 steps of F on a 0): no halt (`c/smallwords.c 5 6 20000 2`). 60,000
  random words of up to 8 blocks of length up to 13 with clocks of up to 4 digits, 200,000 steps each: no halt.
- The margin is one cell. The word `111 0 11 0 1` with a single 0 between it and the clock `1010 111 01010` halts
  after 31 steps, and `1010 11111 A>0 1010` on an otherwise blank tape halts too. Three 0s in a row do occur inside the
  real tape (written 2,965 times in 10^9 steps), away from any walk of F.
- A parity fact that holds in 3,000 random runs (697 cases against 0): when the head turns left in A with only
  `1 0 1 0` and blank tape on its right, and the ones on its left reach the blank left end, their number is odd, so
  the zigzag ends in a turn and not in a walk of F.

### A class of tapes that looks closed and free of halts (tested, not proved)

Look at the tape each time the head, in state C, steps onto a blank cell right of everything (a right-end visit).
Let **V** be the tapes of this form: blocks of 1s separated by single 0s, the last three blocks being `x, 1, 2` with x
not 2 or 3 (so the tape ends `1^x 0 1 0 1 1 C>0`), and anything before.

- From every member of V with at most 6 blocks of length at most 7 before the `1, 2` (98,040 starts, 100,000 steps
  each): no halt, and all 2,829,437 later visits are in V again. From 23,000 random members with up to 12 blocks of
  length up to 40: no halt, 659,853 later visits, all in V (`c/visitclass.c`).
- The real run from blank tape: 97 visits in 3,000,000,000 steps, all in V except the very first (tape `1 1`).
- An aimed test (25 December 2026): 394,683 starts from V, made of small blocks, of overflow words `o (t o)*` with blocks of up to 60 cells, or grown by
  a search that keeps the number of pairs `11` in front of a walk of F as small as possible (20,245 runs came
  down to a single pair). Up to 300,000 steps and 30 visits each: no halt, and all
  10,107,980 later visits are in V. The same kind of search refuted similar hopes on other machines the same day, so
  this is a stronger test than the random starts above.
- The bound on x is exact: of the 5,600 visit tapes with at most 4 blocks of length at most 7 before `1 2` or
  `1 1 2`, exactly 72 halt, all with x = 2 or 3 (for example `1 0 1 1 0 1 0 1 1 C>0` after 42 steps). With x = 2 or 3
  the head's first run to the left leaves no two 1s behind, and if it reaches the left end the walk of F runs through
  to the blank cells.

Proved in Lean so far: the case x = 1 (`visit_x_one`), and that a walk of F that meets a crossed block of at least
four cells stops (`walk_into_clock`), which is where the bound on x comes from.

So the statement to prove is: **a visit in V is followed by another visit in V**. With it the machine never halts,
since the real run is in V from its second visit on. The proof needs the trip into the word for every block length
(in Lean: blocks of 4m+1 cells, and the two ways a trip ends at the last block), and the trips that do not come
back in B. A test of the induction step (300,000 random block words, a trip stopped when the head first steps right
of the word): the machine never halts inside the word, the word is again blocks with single 0s, and the head
leaves in B (85%), D (a walk of F ran to the end of the word), C or E.

### Towards a proof for x >= 4 (tested steps, not a proof)

After a visit `P 0 1^x 0 1 0 1 1 C>0` with x >= 4 the head fills the 0 before the block, crosses the block and stands
in A on the last cell of the word P, with `1 0 1 0 1^(x-2) 0 1 0 1 0` on its right: the crossed block is now a device
that answers the head each time it comes back out of P.

1. **The word as a black box** (`c/entries.c`, 300,000 random block words per entry state). Entered on its last cell
   in A, the head comes back out in B, C, E, or in D leaving a 0 on the last cell; entered in C it comes back in A
   (leaving a 0) or F; entered in D, in A, B, C, D or F. It never halts inside, and the word is again blocks with
   single 0s. This is the statement to prove by induction on the word.
2. **The crossed block** `1 0 1 0 1^k 0 (10)^j`, k = 4q + r (simulated for k up to 16). To B it answers by sending
   the head back in A, 2^q - 1 times, and then lets it out to the right in B, restored to blocks with single 0s (for
   r = 3 this is `clk_step` and `clk_over` in Lean). To C it sends the head straight back. To D or E it lets F walk in;
   for k >= 2 the walk stops on its fifth and sixth cell (`walk_into_clock`), for k < 2 it passes through to whatever
   is on the right. This is where x >= 4 is needed.
3. **After a walk** the word ends in a run of 1s of odd length (the walk fills two cells at a time), so the head,
   coming back in C, turns at the first 0 instead of starting a second walk.
4. **The whole tick with 1 to 3 as the only knowledge about P** (`py/tick_blackbox.py`): closes with no halt for
   x = 4 to 9 and every odd x up to 29, but not for even x from 10 on. The black box is too coarse there.
5. **What makes it close: the head comes back in D or E only from the left end of the tape.** Entered in A, a block
   word with blank tape on its left gives the head back in D or E only after the head has reached that blank, and
   the word is then one solid block of even length followed by blocks of even length: `1^(2a) 0 (1^even 0)*` for D
   and the same plus a final 1 for E (`py/solid_word.py`: all 19,607 words of up to 5 blocks of up to 7 cells, 292
   exits in D or E, no exception). So a tick has two phases.
   - *Phase 1*, the word unknown: only entries in A and answers in B or C occur, the crossed block counts as in 2,
     and if the head gets out on the right the visit is `.. 1 1 2` (x = 4 to 40: 3,578 states of the crossed block,
     37 visits, all in V).
   - *Phase 2*, after an answer in D or E: the whole tape is known up to a, the even blocks and the state of the
     crossed block, and is simply run (`py/tick_two_phase.py | c/tick_finish`): x = 4 to 40, 2a up to 40, 15 lists
     of even blocks, 2,289,920 tapes: no halt, every next visit in V, at most 161,990 steps. With the solid block of
     odd length there are halts (32 of 54,272 in a smaller run), so the parity in 5 is needed.

   Which words do this: in the same enumeration (blocks up to 9, up to 4 blocks) exactly the words `o`, `o t o`,
   with o odd and t = 2 or 3 (`o 2 1` gives E, the others D); with 5 blocks, `o t o t o`. A block of 2 or 3 is a
   crossed block that does not count (k = 0 or 1 in step 2) and lets the walk through, which is the same exception as
   x = 2, 3 in the class V.

6. **Why (proof from the table).** The halt is E reading 0. E is entered only by D reading 0, and D is entered from
   C reading 0 (C leaves a 1 on E's cell) or from F reading 0. F is entered only from E, one cell to the right. So the
   halt is `F>0 0 0`, and F first stands on a 0 only through `0 0 A>1` (`hop_start`): the zigzag of a trip (A writes
   0, C keeps the 1) reaches the first cell of a block with A on it and two 0s on its left. In a tape of blocks with
   single 0s that is the left end of the tape. Behind it the zigzag has left one unbroken alternation `0 1 0 1 ..`:
   when a trip descends (C fills a separator, D runs over the next block u, E, F, and A restarts on its third
   cell), the cells u3, u2, u1 and the filled 0 before the block continue the alternation. The walk retraces this
   trail, writing `1 1` for each pair. At each descent it meets the u - 2 remaining ones of block u: for u >= 4 it
   reads `0 1 1` and stops; for u = 3 the filled separator pairs with u3 and the walk goes on; for u = 2 it reads
   `0 0 1`, writes `0 1 1` and goes on (this leaves the even blocks). So the walk leaves the word only if every
   block the trip descended through has 2 or 3 cells, and then the word is solid as in 5.

7. **A local condition (tested, almost preserved).** Look at each moment the head is in A on a 1. Let b1 be the block up to
   and including the head, b2 the block before it, and call the right side *dangerous* if it consists only of single 1s
   separated by one or two 0s up to the blank. The walk of step 6 can halt only over a dangerous right side. Condition J:
   *if the right side is dangerous, then b1 is even, or b2 exists and is not 2 or 3.* It looks at two blocks of the word
   only. In 46,000 random ticks from V (x = 4 to 44, `c/last_block.c`) the reason why the word is safe was always in
   these two blocks. From arbitrary starts J is not an invariant by itself: of 28,595 small starts with the right tail
   that visits have, followed for 1,500 steps, 48 lose it, all with the right side (1 0)* 11 followed by `00` or
   `0 1 0 11` and a word o (3 o)*; of 67,742 longer random ones, 410 lose it. The other starts did not halt.
   So J needs a second condition on which right sides can occur.
8. **Search for that condition as an automaton** (`c/right_dfa.h`, `c/right_closure.cpp`: the FAR closure of
   `tools/far` with the word kept exactly and the right side read by the automaton). Features that turned out to be
   needed, found by `c/merge_search.cpp`, which looks for a chain of merged right sides that ends in a false halt: the
   number of blocks of 2 or more cells up to the blank (capped), the exact last blocks of the tape, run lengths exact
   up to 6 and then mod 4, whether a single 1 is isolated, and the exact length of zero gaps. About 400 parameter
   choices were tried and none has closed. The failures of the better ones come after 5 to 22 million events, and of the largest (78,036 states) after 131 million, against
   less than 0.3 million for a plain window of tokens. The real run visits few states of these automata (460 to 2,648
   in 5*10^8 steps), but the closure needs far more, so a more exact grammar of the right sides is the thing to find.

9. **The grammar of the right sides, written by hand.** Read off from the untouched right sides at the turning points of
   the head. With the head in A on the last cell of the word W, the right side is `101 0 L1 L2 .. Lm` with a blank end. A
   *level* L is a list G of runs of 1s separated by single 0s, followed by at least two single 1s. In real ticks all runs of
   G have length 3 mod 4 except the last, which is arbitrary (an empty last run is a double zero), and at most a few that
   a walk has cut. Each level is a crossed block of an earlier trip; levels do not depend on each other. Test with
   random W and random levels (`py/level_grammar.py`, 28,000 tapes, 3,000 steps): the machine halts only if *every* level
   is trivial (G empty or a single 1) and W is an overflow word o (t o)*, o odd, t = 2 or 3. All 423 halts are of this
   kind, and none has a word that does not overflow.
10. **Hardly any restriction on G is needed.** `c/right_sides.c` runs all 2,653 lists of up to 4 runs of 0 to 6 cells
   against 8 overflow words and 48 others for 3,000 steps. Only 13 lists with a run of 2 or more cells ever halt. In 12 of
   them only overflow words halt, and the first run of 2 or more cells, seen from the head, is a 2 that is not the last run.
   The 13th is 0 1 0 2. So the candidate invariant is a relation: *not (W overflows, and the first run of 2 or more
   cells is missing or is a 2 that is not last in its level)*, on right sides built from the lists that occur. When the
   lists are grown from single runs by what the machine produces (`c/level_growth.cpp`), exact lists give no halt in
   300,431 random tapes; lists known only by their neighbouring pairs give 7 halts in 886,757, all with the pattern
   1 .. 0 .. 2 inside a level.
11. **An automaton from this grammar** (`c/level_dfa.h`, `c/level_closure.cpp`) remembers the first obstacle beyond the
   current level, the forbidden pattern, long zero gaps and the right end. It does not close yet. Its false halts come from
   merging lists such as 3 3 4 1 0 0 and 0 3 1 0 0, which occur in the middle of a step.

12. **The word as a black box, by induction on steps (25 December 2026).** Treat the word left of the head as a box
   that, entered in A on its last cell, answers only in one of the four ways of step 1 (B or C over a block word, D or E
   over an even word). Then follow the head exactly to the right of the box, and split one block off the box whenever
   the head enters it in another state. With blocks of at most 9 cells inside the word this closes: the trip lemma
   needs no other answers, so it holds for all words whose blocks have at most 9 cells (`clo.py` in the project
   notes, folder `closed-family-1RB0LC_1RC0RA`; 158 configurations). With longer blocks the plain closure grows
   without end, because a crossed block of step 2 is itself a box. The statement for a crossed block inside the word
   holds on real tapes: `c/inner_device.c 14 3 200000`, every block word of up to 14 cells followed by every crossed
   block `1010 g_1..g_q 1^r 0 (10)^j` with q up to 3: 177,660 entries, all answered as in step 1, no halt. But using
   it as a second induction hypothesis loses too much, and the closure then finds false halts. A proof has to keep
   the crossed block's counter value, as `clk_step` does. Folding long runs of `10` and of 1s into residues (mod 2
   and mod 4) makes the whole tick close for every x from 10 to 18, even or odd, where step 4 failed; the folding is
   not justified yet, so this is evidence, not a proof.

13. **Why an induction over the last few blocks does not close (27 December 2026; paper argument and tests, not Lean).**
   `c/triplemma.cpp` computes trips by descending block by block and checks the claim of step 5 at every nested trip:
   overflow words answer D or E, all others B or C. No exception in 14 million words of up to 80 cells grown from earlier
   answers, nor in 57 million trips met while crossed blocks count down (words of up to 100 cells).
   - *What an induction needs.* Read a word from the left; an overflow word alternates between places for an odd block and
     places for a 2 or a 3, and any other block ends the pattern for good. Let R be the answer of the word before a crossed
     block of u cells. The head then makes trips on `R 0 1 0 1`, and each two ones of the block send it back once more with
     `0 1` attached. The words met this way alternate between a last block of 5 or more and a last single 1. The induction
     works as long as a word `y 0 1` of the second kind never has the last block of y at a place for an odd block:
     every step keeps this, except possibly one. If the head came back in C just before and one last 1 of the crossed
     block is left, the word leaves as `r 0 11 0 1 0 1`, and what happens next depends on whether r, sent through
     further trips, ever becomes an overflow word.
   - *That step occurs.* It is rare: it never came up in the 72 million trips above, and in about 1 of 6,000 aimed starts
     (`triplemma aimed`). The shortest example found has 58 cells: after 8,199 steps the word
     `101101110110101101011011 0 1^31 0 1` answers B over a word that ends in `0 11 0 1 0 1` (also run on the plain machine).
   - *Consequence.* Breaking the claim takes several such steps nested in each other, with r an overflow word at the right
     moment. No such word was found, and none is expected at sizes that can be tested. But repeated trips do turn
     ordinary words into overflow words, so no condition on the last few blocks can exclude it. This explains why the
     automata of steps 8 and 11 and the black box of step 12 do not close. "Every visit in V is followed by a visit in V" may
     be false for some very long words; a proof has to use which words the real run meets.

So the invariant, and with it "the machine never halts", is reduced to two statements that are tested but not proved:
the rest of the trip lemma in 5 (that the head otherwise comes back in B or C over a block word; the part about
D and E is 6) and phase 2 for all a, all lists of even blocks and all x.

A closed-set search was tried for this (`c/acps.cpp`): n-gram closed position sets in which every cell carries a mark
that is a function of the tape beyond it (whether F would stop safely from there, run lengths mod 4, the bit before
the run, the distance to the end of the tape mod 2 or 4, or a run-length summary of the next tokens), seeded from the
real configuration at step 3,000,000. None of the variants closes at windows of 4 to 12 cells (up to 17 million local
configurations). The false halts are all of one kind: a short left part and a short right part that each occur, put
together into a small tape that really halts. So an invariant has to tie the block at the left end to the tail at the
right end exactly, which a product of two side languages does not do.

## One round, and what is left to prove (tested, 27 December 2026)

This section states the plan above in a simpler form: one statement about one map on words. `c/round_map.cpp` is an exact
simulator that skips whole clocks (it agrees with plain steps on all 9.0 million random trips compared).

**The round map.** From the first such visit of the run on, when the head reaches a new cell on the right in state C,
the tape is `v 0 1 0 1 1 C>0`, with v a word (blocks of ones, single 0s). Two new cells later, with state B at
the cell between, it has the same form again, with a new word G(v) that is two cells longer. In 200,000,000 steps this happens
88 times, and G gives every one of the words from the one before (`round_map run`).

**When a round halts.** Call v a full row if its blocks, from the left end, are odd, 2 or 3, odd, 2 or 3, ..., and the
last one is 2 or 3. On every word tested the round halts if v is a full row, and otherwise it returns with G(v) ending
in a block of 1, 4, 5 or more ones, never 2 or 3.

> **The statement to prove.** If v is a word and not a full row, then G(v) exists and its last block is not 2 or 3.

It would settle the machine: a full row ends in 2 or 3, so G(v) is never one, and no round after the first would halt.
If the last two blocks of v have p ones and 1 one, no work is needed: G(v) has one block of p + 4 ones in their place. All words of up to 21 cells and about 31 million random words agree, 100,000 of them with blocks of up to 60, 150
or 240 ones; a few thousand of these were too long to finish. Following the rounds from random starts, up to words
of 272 cells, gave another 650,000 words and no exception.

The statement speaks about every word, and step 13 above warns that such a statement may fail for very long words that
nobody has tested. Then it would have to be restricted to words like those of the real run, which are the ones G makes
out of the single block `1`.

**Trips, by the last block of the word** (`round_map table`, 26 million words, no exception). Give each block a label for
the row before it: o if it is (odd, 2 or 3) repeated, t if it is the same and one more odd block, x otherwise.

| the head enters in | last block b | it leaves in |
|---|---|---|
| A | odd, label o | D or E |
| A | anything else | B or C |
| D, label not t | b = 4k + 3 | B, new last block 1, or C, new last block 2 |
| D, label not t | b = 4k + 4 | A, after `... 0 1 0` |
| D, label not t | b = 4k + 5 | B |
| D, label not t | b = 4k + 6 | A, after `... 0 1^m 0` with m >= 5 |

**A list of 176 cases** (`c/case_list.cpp`). While the head reads a clock (`1010`, then blocks of three or more ones),
the state never is D, E or F after the first pair of ones. The case of a tape is the state, the label and size of the last
block (exact up to 6, then modulo 4; one more block if the last has 1 or 2), whether the word ends in a 0, and how many
ones were read last. Starting from the clocks, the cases reached form a list of 176 that is closed under reading one more
cell, for a random word of that case on the left: four seeds give the same list, and 17 million reads find no way out
of it and no D, E or F.

**Why this is not a proof yet.** The trip into the word is itself one of these statements for a shorter word, so an induction on the
word looks natural. What stands in the way is that a clock can be broken at nearly every tick number, by an answer D or E
of the word on its left, and the word made in this way can hold another broken clock. So no short table of clock states is enough.
An abstract search that allows blocks of any size (sound, but it forgets all blocks except the last few) closes with one or two blocks remembered
and then contains false halts. With three to five it had false halts too, and did not finish.

### A simpler law, and why counting cases cannot prove it

**The law of two pairs** (`round_map law`: 39 million random words, 249,000 of them with a broken clock, no exception).
Let v be a word that is not a full row (label o after it). The head enters v in D, comes out to the right, and then reads
cells `10 10 10 ...`. After the first pair it is in B or C, and after every further pair it is in B with a last block of a
single 1. A round is this trip with three pairs: the first new cell is reached after d(v) and `10 10 10`. So the law gives the B on the first new cell and the form
`... 0 1 0 1 B>` there, and the last block of the next word is the one before those two 1s.

**Why it is natural.** A trip in A into a word `v 0 1^(2k+1)` is the trip in D into v followed by k + 1 pairs `10`. So the
trip in A, which is a question of a clock, is the same law for the shorter word v, with more pairs. With this reading an induction on
the running time needs only the label and size (exact up to 6, then modulo 4) of the last block, and of the one before
if the last has 1 or 2 ones. For last blocks of up to 6 ones all cases follow from the law for shorter runs (by computer, not in Lean).

**What is missing.** The cases that do not follow are last blocks of 7 or more ones, whose clock has digits and can break halfway. After the break
the head reads `1010`, one group of four cells per digit, and then up to three ones. For *every* choice of digits the law
is false: after the full row `1 0 11 0 1 0 11 0 111` breaks a clock, the reading of 1,962 ticks (binary digits 01010101111, lowest first)
give state A after the first pair and state C after the second. No real word was found that breaks its clock on this row at this tick: among the
words with at most as many cells, the ones that end on this row do so at tick 0. In 2.2 million real words with a last block of 38 to 74 ones and a broken clock the law
held each time. So a proof has to use how the number of ticks and the row that ends them are tied together, or restrict the words to those of the run.

**How long a word lasts.** Let N(w) be the number of ticks (answers B) before w answers D or E. In 149,000 tests
(`round_map ticks`), without exception:

- N(w 0 1^(b+4)) = 2 N(w 0 1^b) for every b >= 1,
- N(w 0 1 0 1) = 2 N(w) + 1, N(w 0 1 0 11) = N(w) + 1, N(w 0 11 0 1) = N(w).

A clock of 4m + r + 3 ones after w is broken exactly if N(w) < 2^m. N(w) alone does not determine N(w 0 1).

**The gap between real readings and bad ones** (`c/row_life.cpp`, tested, not proved). Let the word end on a full row of F
cells when it breaks the clock after t = N(w) ticks. Compare t with 2^(F/4), the size of clock that the row itself could hold.

- Real words: for every word of up to 22 cells t is at most 2.5 * 2^(F/4), with rows of up to 54 cells. The longest lives
  found end on a single block of F = 5, 9, 13, 17, 21, 25 ones after 4, 10, 22, 46, 94, 190 ticks, which is 3 * 2^((F-1)/4) - 2.
- Bad readings: among all full rows of 13, 14, 15, 17 and 18 cells and 3 ones left over, the smallest t that breaks the law is
  85 * 2^(F/4), for the row `1 0 11 0 1 0 11 0 111 0 11 0 1` at t = 1919. On rows of 16 and of 19 to 21 cells none was found below
  60 * 2^(F/4).

So the case of a broken clock would follow from two inequalities: t <= 3 * 2^((F-1)/4) for real words, and no bad reading
below that. The second one is again a statement about broken clocks inside broken clocks, now with a bound on the ticks.

### Towards the limit on real words (tested steps, not a proof)

The first inequality has a sharper form: N(w) + 2 <= B(F) = 3 * 2^((F-1)/4), and N(w) + 3 <= B(F) when the last block is 1. Both
are met exactly, for example by the word 11 and by the word 1.
`./life_limit steps` tests every step below on random words.

- Four cells at the right end that only count can be stripped: N(w1111) = 2 N(w), N(w0101) = 2 N(w) + 1, and F drops by 4, so B halves.
- A word that ends in the blocks 2, 1 lasts exactly as long as the word without them, whose full row is 5 cells shorter: a factor 0.42.
- After a tick the last block is 1 or at least 5; after an exit in C it is 2 or at least 5. So all words follow by induction
  except [P, p, 1] with p = 4k + 1 >= 5 (m = k - 1) or p = 4k + 2 >= 6 (m = k). There P is run down by a clock.
- That clock ticks at most N(P)/2^m + 1 times and then breaks. The gap g = F - F(P) - p is at least 5, and drops by 2 or more from
  one broken clock to the next (by 3 if both have the same p, seen in every test). So the ticks of all these clocks with p >= 6 add
  up to less than 0.22 B(F). A clock with p = 5 comes last and is followed by a word that ends in 2, 1, which leaves room enough.

Missing: how long the word lasts once the last clock has broken. Let x be its share, (N + 3)/B(F), right after that break. The first
bound to try, x <= 0.80, is false: a clock with p = 6 that breaks at once behind the even blocks 6 4 4 6 4 4 6 4 18 20 18 4 6 6 2 leaves
a word with x = 0.8314, F = 149. But a large share needs a word that still grows. Words with F = cells have a share of at most 0.51,
words with F = cells + 1 at most 0.71, words with F = cells + 2 at most 0.75 (F >= 13, all words of up to 20 cells). A break leaves at least
F(P) + p + 5 cells, so x > 0.75 means g >= 8, and then all clocks together take less than 0.14 B(F). **So x <= 0.86 would be enough.** In
11.8 million random cases, made-up readings included, 2.4 million reached a full row of 25 cells or more without a later break. There x was
never above 0.8334 and the total never above 0.90.

## A trip past a block of any length (Lean, 25 December 2026)

`lean/Chain.lean` proves the carry through a separator of 4m+5 cells with a last block of 4n+1 cells. `lean/Device.lean`
does it for a block of every length u >= 2 and a last block of every odd length 2j+1, and lets the word on the left
answer C as well as B. All of it is checked by the kernel (`lean/check.sh`).

- A descent past a block of u cells leaves the clock `1 0 1 0 1^(u-2) 0 (10)^j`: floor((u-2)/4) digits `1111` and a
  remainder of (u-2) mod 4 ones (`descend_r1`, `descend_r2`, `descend_r3`, `descend_r0` in `lean/DeviceRules.lean`,
  written by `lean/device_rules.py`, and `descend_two` of `TripRules.lean`).
- `Run P st Q`: the word `P 1`, entered in A on its last cell, lets the head out on its right in state st as `Q`.
  `Rets P Q`: it answers B after any number of answers C; an answer C bounces off the clock's first cell and the word
  is tried again (`c_bounce`, `rets_run`).
- `count`: a clock of m digits counts 2^m answers B (from `clk_step`).
- The overflow rules `over_r1`, `over_r3`, `over_r0`, `over_r0_end`, `over_r2`, `over_r2_end` let a full clock out, one for
  each remainder (and for an even remainder, whether the last block had one cell or more).
- The trips: `trip_u3` (u = 4m+3: the block comes back as 4m+1, the rest as single 1s), `trip_u5` (4m+5: restored),
  `trip_u4` (4m+4 and a last block of 3 or more: the block falls apart into single 1s and the word on the left gets one
  cell more), `trip_u4_end` (4m+4 and a last block of 1: the head leaves in C, the block is 4m+5), `trip_u6` (4m+6:
  restored), `trip_u6_end` (4m+6 and a last block of 1: C, the block is 4m+5), `trip_u2`, `trip_u2_end` (u = 2).

`lean/Tick.lean` puts these together into a whole tick, from one visit of the right end to the next. `visit W x` is
the tape `W 0 1^x 0 1 0 1 1 C>0` with blank tape on the right. From a visit with x >= 4 the head crosses the block,
which becomes a clock (`visit_r1`, `visit_r2`, `visit_r3`, `visit_r0`); if the word on the left answers B each time
(after any number of answers C), the clock counts, lets the head out, and the next visit but one (`visit_one`) has
x = 5 (`tick_r1`, x = 4m+3; `tick_r2`, x = 4m+4), x = 4m+9 (`tick_r3`, x = 4m+5) or x = 4m+10 (`tick_r0`, x = 4m+6).
All of them are again in V. So the class V is closed for every tick in which the word never answers D or E; what is
left is that the word answers B, C, D or E in the ways of step 1 (the trip lemma) and the ticks with an answer D or E.

`lean/LeftEnd.lean` has the answers from the blank left end: a single block there answers B if it is even and D if
it is odd (`left_even`, `left_odd`), and every overflow word `o (t o)*` (o odd, t = 2 or 3) answers D or E over an even
word (`ow_ans`): the crossed blocks of 2 and 3 cells have no digit and the walk of F passes through them (`d_two`,
`e_two`, `d_three`, `e_three`, `e_alt`). This is the D/E half of step 5 below for the words that do it; that no other
word does it is still open.

So every trip that does not reach the blank left end is now proved for every block list, given the trips of the word
on the left: with `trip_even'` and `trip_turn'` (last block even, or the block before it a single 1) these are all
cases. The left end is the next step: there the word on the left is one block with blank tape before it, it answers D
for an odd length, and an answer D starts the walk of F through the clocks (`walk_into_clock`).

## Files

- `py/tripmap.py` (the rule `trip_model`, the arithmetic `cap`/`adv`, the driver `run`), `py/test_tripmap.py`, and the tools they call: `c/trip.c` (one trip, or any run up to the next new cell on the right, from a given configuration), `c/resync.c` (run from a configuration until the tape is again word | clock), `c/visits.c` (tapes at the visits of the right end). `for f in trip resync visits; do gcc -O2 -o c/$f c/$f.c; done; cd py && python3 test_tripmap.py` prints `TRIPMAP_OK` (about a minute); `python3 tripmap.py 100` prints the phases up to tick 90.
- `lean/HaltPred.lean` (every configuration that halts after exactly k more steps, k = 1, 2, 3, both directions) is written by
  the batch's generator: `python3 ../1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB/py/halt_pred.py 1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA 1 2 3 > lean/HaltPred.lean`.
- `lean/rules.py` writes `lean/Rules.lean` (the halting context, the right-end rule and the shift rules, proved by
  `bbtools.symtm`): `cd lean && python3 rules.py > Rules.lean`.
- `py/periods.py` (shared by the three digit machines of the batch): `tmrun M 3e10 records 100000 > rec.txt;
  python3 py/periods.py rec.txt B` prints the steps between records and the corrections to doubling.
- The near-miss search: `FROM=20000000 ./forbid M 3e10 F:001` with `c/forbid.c` of
  [`../1RB---_1LC1RF_0LE0RD_0RB0LC_1RD0LD_0RC0RA/c`](../1RB---_1LC1RF_0LE0RD_0RB0LC_1RD0LD_0RC0RA/c).
- `lean/TripRules.lean` (written by `lean/trip_rules.py`) and `lean/Chain.lean`: the carry through a separator, kernel
  checked by `lean/check.sh`.
- `lean/DeviceRules.lean` (written by `lean/device_rules.py`) and `lean/Device.lean`: a trip past a block of any length;
  `lean/Tick.lean`: a whole tick from a visit, given the answers of the word; `lean/LeftEnd.lean`: the overflow words
  answer D or E.
- `c/visitclass.c`: the closure test for the class V of right-end visits.
- `c/entries.c`, `py/tick_blackbox.py`, `py/solid_word.py`, `py/tick_two_phase.py`, `c/tick_finish.c`: the tested
  steps of the proof plan for x >= 4.
- `c/last_block.c`, `py/local_condition.py`, `c/right_dfa.h`, `c/right_closure.cpp`, `c/merge_search.cpp`: the local
  condition and the search for an automaton of right sides (steps 7 and 8).
- `py/level_grammar.py`, `c/right_sides.c`, `c/level_growth.cpp`, `c/level_dfa.h`, `c/level_closure.cpp`: the grammar of
  right sides, its tests and the automaton built from it (steps 9 to 11).
- `c/triplemma.cpp`: aimed tests of the trip lemma (step 13).
- `c/round_map.cpp`: the exact simulator that skips clocks, with the tests of the round map, the halting condition, the table
  of trips, the law of two pairs, the rules for N(w) and the real run. `c/row_life.cpp`: how late a word breaks a clock,
  and which readings break the law. `c/life_limit.cpp`: the steps towards the limit on real words. `c/case_list.cpp`: the closed list of 176 cases.
- `c/hopscan.c` (every walk of F over 0s in the real run), `c/smallwords.c` (all small words with a clock) and
  `c/acps.cpp` (the closed-set search with marked cells; does not close).

## Next steps

Prove the statement in "One round, and what is left to prove": if v is not a full row, the next word does not end in a
block of 2 or 3. It needs an induction that carries what a broken clock leaves behind. The older steps:

Prove the clock: find how one tick decomposes (the counter inside the block, then the trips into the word) and
write the induction for it, as `lean/Clock.lean` does for the machines of `holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE`;
with it the accelerated simulator of that folder could follow the run. Before that:

Write one period as a rule: the left part is a counter whose full cycle is a period; find its digits (the scrambled
middle of a period is that counter written over the list and the big block) and the one-step rule of the counter
from the shift rules, then check it against the period table above and simulate far ahead. The question for
halting is what the left end looks like at the start of each period.

## Pages

- [`pages/holdouts/1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA/explainer.html`](../../pages/holdouts/1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA/explainer.html)
- [`pages/holdouts/1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA/proof-status.html`](../../pages/holdouts/1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh      # after scripts/setup-lean.sh
holdouts/1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA/lean/check.sh
gcc -O2 -o tmrun tools/c/tmrun.c && ./tmrun 1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA 20000000000
gcc -O2 -o ctxcount holdouts/1RB---_1LC1RF_0LE0RD_0RB0LC_1RD0LD_0RC0RA/c/ctxcount.c && ./ctxcount 1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA 1e10 F 3
g++ -O2 -std=c++17 -o round_map holdouts/1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA/c/round_map.cpp && ulimit -s unlimited && ./round_map trips 5 25 24 && ./round_map round 5 25 24 0 && ./round_map table 1 30 24 && ./round_map run 200000000
g++ -O2 -std=c++17 -o case_list holdouts/1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA/c/case_list.cpp && ./case_list 1 15 45
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB`](../1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB/README.md): rename A→F, B→A, C→B, D→C, E→D, F→E; it is this table started in state B

<!-- end of related machines -->
