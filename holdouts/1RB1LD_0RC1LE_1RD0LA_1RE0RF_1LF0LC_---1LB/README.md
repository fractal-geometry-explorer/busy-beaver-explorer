# 1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB

bbchallenge id 180047. One of the six-state holdouts whose halting from blank tape is open.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LD |
| B | 0RC | 1LE |
| C | 1RD | 0LA |
| D | 1RE | 0RF |
| E | 1LF | 0LC |
| F | --- | 1LB |

A nested counter on the words b = `1^6 0` and c = `1^5 0`. One round of a phase is proved in Lean for all sizes. The
conversions between phases are described from simulation.

## What it does

- **Round** (`round`, Lean). From state A at the left end of `1 0 0 b c b^(k+2) 0 0 1^m`, the machine reaches state A
  at the left end of `1 0 0 b c b^(k+1) 0 0 1^(m+10)` in 80k + 307 steps, for every k, m and any tape to the right.
  In between it zigzags twice across the run of b's, re-encoding it in other 7-cell words. `zig` is half a round
  for any left part, and `cR1`, `cR2` and `dL` are the crossings.
- **Phase.** A run b^k next to 1^m is used up in k rounds and leaves 1^(m+10k). The block is then cut into copies of
  c, and the c's into a new run of b's and a new block. For example, around step 1.05·10^9, `1^40215` became
  `c^6703` and then `b^3351 0 0 1^16752`. Deeper in the tape there are more runs and blocks (e.g.
  `b^1788 0 0 1^8934` at step 6.6·10^8), so the counter is nested.
- **Gadgets.** The left end runs through several gadgets (`1 0 0 b c`, `1 0^6 c 0 0 c`, `1 0^4 b 1^3 b c`, …). They
  decide which conversion follows. Large conversions seen: c^94, c^151, c^343, c^638, c^1064, c^2338, c^6703,
  c^9773 (step 1,834,926,828).

## Does it halt?

The halting transition is F0. F is entered only from E0 (`1LF`), so a halt needs E to read a 0 with a 0 to its left.
A round never does that, so a halt could only come during a conversion. Open.

## Far runs, and what a halt would need (25 December 2026)

[`tools/runjump`](../../tools/runjump/README.md) keeps the tape as a list of runs of words with numbers of any size and jumps over whole
rounds. It was compared with a plain run on more than 60,000 tapes; it is tested, not proved.

- **No halt in more than 10^5,804 steps** (15 minutes). The deepest run known before was DeepMind's 10^1,242.
- **The tape stays short**: at most 40 runs, while the numbers grow to 5,800 digits. Typical tapes are a small gadget at the
  left end, then b^k, then a block of 1s, then one of three right ends.
- **The long numbers do not seem to matter.** With all of them multiplied at random by up to 100, or replaced by numbers from
  1 to 100, none of 400 tapes halted within 40 jumps over rounds.
- **The left end does.** With one short run made a little shorter or longer, 25 of 600 tapes halted. In all 25 the change was in
  the left part: 8 at the last run, 16 at a run of 0s, one at another run of 1s. None of the changes right of the head led to a
  halt. This fits `halt_untouched` below: a halt can only come at the left end.
- **No proof from this.** A search for a closed set of patterns (`tools/runjump/closure.cpp`) meets no halt at fine settings but
  does not close within memory (25 million patterns), and at coarse settings it lets in tapes that halt.

These are finite tests (`py/changed_tapes.py`). They suggest that the machine never halts, for a reason that sits in the left part of the tape.

## The run as a map on block sizes (25 December 2026)

`py/list_map.py` writes the tape as a list of numbers. Left of the head, a number a stands for `0 1^(a+1)`. Right of the head, a
pair (z, c) stands for `0 0^z 1^(c+3)`. Between them are the block `1^b` at the head and the pair the head is reading. The rules are
DeepMind's (see [OUTSIDE.md](OUTSIDE.md)). Here they run as a program: its first 20,000 list states occur in order, cell by cell, in the
machine's own run (`tape 20000`).

- **One way to halt.** The map halts in one rule only: no block is left of the head, and the head moves left through a last block
  `1^b` that runs out. For such a block the remainder of b mod 6 decides, tested for b < 400 (`halt`). It halts exactly when b mod 6 is 2 in
  state F, 5 in state C with one 0 after the block, and 4 in state C with two or more 0s after it.
- **The left end repeats itself.** Whenever no block is left of the head, the real run is in one of only 26 situations (rule, b, number of
  0s up to 3), and none has a halting remainder (`far 45`: tape past 10^160 cells). While two or more blocks are left of the head,
  the leftmost number is 0, 10 or 11 (first 2 million list steps).
- **The large numbers look free.** Lists of the usual form, (0,2) (0,3)^k (2,m) and one of the three right ends, with k and m
  random up to 10^14, never left the 26 situations: about 550 starts, each run until a number passed 10^33, about 96 million visits
  (`c/list_random.cpp`, `phases`, seeds 1 and 2).
- **Short random lists do leave them**, in about 7% of 780,000 starts (`words`, seeds 1 and 2). None halted in the next steps, up to 6,000 list
  steps in all. So a halt there takes more than one rare event.

All of this is computed, not proved. A proof needs the set of left parts that can occur, closed under the map. A rule about which pairs may
be next to each other is not enough.

## What the left part keeps (25 December 2026)

- **Only the first three runs matter, tested on real tapes.** On 36 tapes from the run, every short run left of the head was set to every small value
  (1 to 9 for 1s, 1 to 4 for 0s and words), 40 jumps over rounds each. All changes that led to a halt were in the first three runs of the tape. For the first
  run the remainder mod 6 decides: 3 halts when the tape starts with `1` or `1^6`, 2 halts when it starts with `1^11 0`.
- **The left end takes few shapes.** At every arrival at the leftmost 1 in the first 3·10^9 steps, the first three runs have
  one of only 17 shapes, all of them seen in the first 1,029 steps.
- **Behind the left end, the order of the words seems free.** Take a left end (`101`, `1^6` or `1^11 01`), any words b and c after it, the
  head in state E on the last cell, and any words b and c to the right (`c/word_tapes.cpp`). With 4 to 7 words on the left and up to 6 on the right,
  none of 91,440 tapes halts within 10^5 steps. With 4 to 40 on the left and up to 40 on the right, none of 3,000 random tapes halts within
  10^7 steps. With fewer than 4 words on the left a few do halt (for example `101 bcc`, head, `cbc`).
- **This is not yet a statement about the real run.** In its first 10^9 steps the real tape is never exactly of this form. There
  are always other blocks near the head.
- **No automaton found.** `tools/c/mergefar.cpp` grows a finite automaton for the left half by merging left halves that behave
  alike, and undoes the merges that let in a halt. Of 600 tested left halves, seven kinds cover about nine tenths, but the rest are rare one-off cases
  and the search does not settle: after 9 minutes it has 300 to 1,500 states and 34 to 173 open transitions (four settings).

A proof has to describe the blocks that a sweep leaves near the head, not only the words behind them. The next section shows that
not every such block is safe.

## The blocks, and the narrow shape (25 December 2026)

Written as in the block map: z.c is `0 0^z 1^(c+3)`. `py/narrow_shape.py`.

- **One way to start.** Each time the head turns right at the left end for good, the tape is a word of blocks behind one of three first blocks (3.2, 1.3, or 0.2
  behind `1^11`). In 38 million list steps with jumps, about 30 kinds of block occur.
- **Free blocks are not safe.** With any blocks 0.c (c mod 5 not 4) and 2.c (c mod 5 in 0, 2) behind the first one, random tapes almost never halt
  (none in 15 million starts with 15 of these blocks). But a directed search finds tapes that do: `1^11` 0.2 0.1 0.3 0.5 0.5 2.7 0.15 halts after 3,521 steps
  (`halt`, cell by cell). Every halting word found has 0.1 0.3 0.5 0.5 behind the 0.2.
- **Pairs of neighbours are not enough.** Starting from the pairs seen in the real run and adding the pairs that random words over them lead to, 143 pairs close with
  short blocks and none halts. With blocks of any length the pair 0.5 0.5 comes in as well, so this rule does not keep the bad words out.
- **The run returns to a narrow shape**, `1^11` 0.2 (0.3)^k 2.m and one of three ends. From 3,997 random starts with k and m between
  10^9 and 5*10^11, 3,993 came back to it, 4 were cut off after 400,000 list steps, none halted (`returns`, seeds 1 to 4). All nine
  moves from end to end occur.
- **The shape can sit inside itself.** On the way back a second and a third 0.3^k 2.m can stand in front of the same end, each level rarer than the last. So the
  shapes in between are not a short finite list, and a proof by cases over them does not finish as it stands.

Whether it halts comes down to a map on the numbers k and m and this stack of nested shapes. A halt would need short blocks like the bad ones above to
appear at the left end. That has not been seen, and it is not excluded.

## From one return to the next (25 December 2026)

`py/arrivals.py`. An arrival is the first start at the left end whose word is a front, (0.3)^k, 2.m and a new end; V = m + 10k. The front 0.2 is the narrow shape.

- **The end moves in a circle**, 1 to 2 to 3 to 1, one place per step. Only fronts with a side count (below) sometimes skip a place.
- **From the narrow shape V mod 12 fixes the whole step**: V goes to (5V + b)/4 with b and the next front read off a table of 36 rules (`table`, each on
  24 random starts). In the 4 of 12 remainders with front 3.2, 1.3 or 1.3 0.1 0.2 the next arrival leads straight back to the narrow shape. So a third of the returns are one step long.
- **This step is proved** (26 December, see below): in Lean, for every k and m with V of at least 132. So are the steps from 26 of the other 42 fronts, and the beginning of the step from the last 16.
- **Without a side count there are 43 fronts.** Starting from the narrow shape and following every front, end and value of m - 5k (from -83 to 40) with 60 random k each, no
  other front without a side count appears. All 14,580 starts arrived, none halted (`fronts 60`). V grows by 5/4 or 35/24.
- **Or a number is put away.** In the other steps V takes the factor 5/6 and a second number, V/36 or V/18 or so, stays in the front as a side count until later steps
  use it up. 139 such fronts are one step away from the 43, and further steps can put away more. This is the stack of nested shapes, and it has no bound that we know.
- **The real run agrees.** In 974 arrivals of the run from blank tape, up to a V of 137 digits, all 701 steps that start without a side count and with k above 10^5 went to the front
  and end that the same remainders give for a different k, and all 526 of them that also end without one had exactly the predicted k and m (`real 60`).

So the return is a map like the Collatz map: remainders choose among a few growing factors, plus a stack. No remainder tried leads to a halt. That is no proof, because fronts with
side counts are only covered by random runs.

## A list of pieces that holds the run (26 December 2026)

`py/pieces.py`, list in `py/pieces.txt`. At a start at the left end the tape is a word: front, number, piece, number, ..., end. A number is the length of a row of equal pairs (0.c or 2.c), or
a long block 0.c or 2.c of which only c mod 5 counts. Every number may be anything from 0 up.

- **With large numbers the list is short.** Grown from the narrow shape with numbers above 1000 only: 262 fronts and 149 pieces. In 102,360 words built from the
  list in any order that fits, no start showed anything new after word 78,360, and none halted.
- **With all numbers it is longer.** When a number runs down to 0 its two neighbours join, which gives new pieces. Growing the list with small and large numbers mixed gives
  1,880 entries. In the last 18,000 words 4 still led out of it, so it is not closed.
- **The real run stays in it.** Of the first 56,473 starts at the left end, all but the first three are words of the list (`real 40`).

**But the list is too loose to be a proof.** The more than 200,000 words run while the list grew did not halt. A faster tester (`c/word_test.cpp`, `windows.py list 45`: the shortest words and
random longer ones, about 11 million in all) finds more than 20 that do. The 20 shortest all start with `1^11` 0.2 0.1 0.3 2.0. The shortest is `1^11` 0.2 0.1 0.3 2.0 2.0 2.0 2.2 2.0, which halts after 2,113 moves without
another start at the left end. The number 0 in 2.\*0, a block of only three 1s, is what lets these in. So no longer version of this list can be closed and free of halts as it stands.

## Which rules let a halt in (26 December 2026)

Two ways to make the rule stricter were tried. Both start from the tapes of the real run (from its 17th start at the left end on) and add everything that a tape of the rule leads to. A finite automaton
builds the tapes and `c/word_test.cpp` runs them until the next start at the left end.

- **Lists with other limits.** 23 settings for what counts as a number (blocks above 3, 7 or 12, rows above 1, 2 or 3) and for its smallest value. 17 of them let in a halting tape. The other 6 grew
  without a sign of an end, one to 23,800 entries.
- **Windows of neighbouring blocks** (`windows.py close C N K SEC`). A tape is allowed when every K neighbours on it have been seen. Blocks above C count mod 5 only, rows above N count as "many", so
  this kind of rule is finite and must close in the end. Every window added is forced. So when a tape halts, no rule with that C, N, K can both hold the run from there on and keep halts out.

| C | N | K | windows when a tape halted |
|---|---|---|---|
| 3 | 0 | 4 | 1,511 |
| 3 | 0 | 5 | 11,646 |
| 3 | 1 | 4 | 9,084 |
| 5 | 1 | 4 | 9,775 |
| 7 | 0 | 4 | 3,714 |
| 7 | 0 | 5 | 7,329 |
| 7 | 1 | 3 | 1,548 |
| 7 | 1 | 4 | 21,852 |
| 12 | 1 | 4 | 44,793 |
| 12 | 2 | 4 | 87,514 |
| 7 | 1 | 5 | 186,140 |

The count depends on the order in which tapes are tried, the halt does not. Two of the halting tapes were run again with a separate simulator: `1^10` 0.2 0.1 0.2 2.5 0.2 0.1 0.2 0.8 0.3 2.2 (4,023 moves) and
the one for 12, 2, 4 (4,049 moves). None of this says that the real run comes near them. It says that these rules are too weak, and that windows of three to
five blocks failed at every setting tried. A better rule probably has to tie the numbers to each other, as the rules by remainders above do.

## Rules for one front only (27 December 2026)

`c/front_windows.cpp`. The windows of the section above were kept for every start at the left end. Here only the starts with the front `1^11` count, and whatever happens between two of them is simply run. A tape
`1^11` WORD is allowed when every K neighbours on it have been seen, and all blocks above 12 are one kind. The rule starts from the three narrow shapes with a long row of 0.3. Each window is added because an
allowed tape leads to it, so a halt rules out every rule of this kind that holds the narrow shapes.

| K | windows | result |
|---|---|---|
| 2 | 153 | `1^11` 0.5 0.2 0.5 0.5 0.2 0.3 0.2 halts after 2,779 steps |
| 3 | 1,136 | `1^11` 0.5 0.2 0.5 0.5 0.2 0.8 2.13 2.14 halts after 4,287 steps |
| 4 | 7,828 or more | undecided: no halt, still growing slowly |

- **Random tapes did not show the failures.** For K = 2 the rule stops growing at about 150 pairs, and millions of random tapes neither leave it nor halt. Among all 11 million tapes with seven blocks a few do leave it, and the
  pairs they add let the halt in. For K = 3 the same happens at eight blocks. Both halting tapes were run again with a separate simulator.
- **K = 4 is open, not a success.** All 22 million tapes with eight blocks stay inside its 7,828 windows (seed 5) and none halts. A test of the nine-block tapes was stopped by its time limit after 16 minutes, without a halt. The
  first two rules failed only at seven and eight blocks, so this one may fail at longer tapes.
- **An automaton for the left half did not close either.** A learner that keeps the right half exact and splits states of the left half whenever a false halt appears was started from an earlier pair rule with 152 pairs. With the last 6, 10, 16 or
  20 cells as the first guess it had 2,091 to 2,362 states after 12 to 22 minutes and was still growing. (The learner is not in the repository.)

### A stronger search (27 December 2026)

`c/front_search.cpp` keeps the tapes that led to the rarest windows and tries changed copies of them. It can also remember the first P blocks as a whole, with K neighbours everywhere else. As above, a halt rules the kind of
rule out. Each halting tape was run again with a separate simulator.

| K | P | windows | result |
|---|---|---|---|
| 2 | 4 | 898 | `1^11` 0.5 0.2 0.5 0.2 2.5 0.5 0.2 0.15 0.1 2.5 0.5 0.2 halts after 5,609 steps |
| 2 | 5 | 5,584 | `1^11` 0.5 0.2 0.5 0.2 0.3 0.1 2.5 0.5 0.5 0.2 0.3 0.3 2.17 2.14 halts after 7,101 steps |
| 4 | none | 8,691 | undecided: about 116 million tapes, no halt, one new window in the last 19 million or more |

- **All halts found start with `1^11` 0.5 0.2 0.5.** In the rules for K = 2 and 3 all 14 kinds of halting tape with up to eight blocks go on with a second 0.5. Ruling out this one beginning is not enough:
  `1^11` 0.5 0.2 0.5 0.2 2.5 0.5 0.2 0.3 0.22 halts after 4,511 steps. The more blocks a rule remembers, the longer the halting tape it still lets in.
- **A warning about such tests.** With this one beginning forbidden, 154 neighbour pairs held all 216 million tapes of up to eight blocks and none halted. A minute of random tapes with 9 to 14 blocks then found
  the halt above.
- **K = 4 lacks very little.** For several known halting tapes only one window is missing, 0.5 0.2 0.5 0.5 or 0.5 0.2 2.5 0.5. If either is ever forced, this rule falls too.
- **An automaton for the right half**, with the left half exact, did not close either: 1,554 to 1,940 states after five minutes (four settings), still growing.

## The step from the narrow shape, proved (26 December 2026)

`lean/VRule.lean`, kernel only. **`v_rule`: from the narrow shape with any numbers k and m, V = m + 10k at least 132, the machine reaches the front, k' and m' of the
table of 36 rows, with the next end.** Only V counts, not k and m on their own. `v_growth`: 5V - 25 <= 4V' <= 5V + 213, so V always grows. The theorem says that this tape is reached. It does
not say that it is the first arrival on the way, which `arrivals.py` tests.

- **The way there is short to describe**: three loops, and a few thousand moves between them that are the same for every size. The first loop puts the k words 0.3 into the long block, ten 1s for each. The
  second cuts 12 ones of the long block into two words 0.2. The third makes one 0.3 and five more 1s out of two words. So 12n ones become n words 0.3 and 5n ones, which is 15n in V and explains the factor 5/4.
- **How it is checked**: `lean/CrossRun.lean` is a small simulator for tapes with words repeated an unknown number of times, with a proof that what it reaches, the machine reaches. The kernel
  runs it on the 36 cases (about 2 minutes). `py/v_rule.py lean` writes the table, and `py/v_rule.py check` runs the machine cell by cell on two sizes of each case.
- **What this does not say**: nothing yet about the way from the other fronts, so it does not decide the machine.

## The steps from the other 42 fronts (26 December 2026)

`lean/FrontSteps.lean`, `lean/FrontRows0.lean` to `FrontRows3.lean`, kernel only, all for every k and m from a small bound on. Before the long block is touched for good, the words 0.3 run out, and
this happens in only four ways, whatever comes behind the long block:

- **17 fronts become the narrow shape** with V larger by a fixed number between 0 and 80 (`like_narrow`). So the 36 rows give their next arrival too.
- **9 fronts become 0.2 2.12 (0.3)^r** with r < 4: every four words 0.3 give 50 ones instead of 40, which is where 35/24 comes from (`like_twelve`). k mod 4, the end and the
  remainder of the long block by 12 then fix the next arrival, in a table of 144 rows.
- **16 fronts put a number j away** (`put_away`): 0.2 (0.3)^j 0.1 with one word more for every two words 0.3 used up, the same with 0.3^7 0.1 or 0.3^2 0.1 behind it, or 0.2 2.2 (0.3)^j 0.1 with six
  more for every ten. The next section has the way from there to the next arrival.
- **`closed`**: from the narrow shape and the 26 fronts of the first two kinds, the next arrival always has one of the 43 fronts. So with large numbers the run can only leave the 43 through the 16.
- **Compared with the machine**: `py/front_steps.py check` runs every move and every row at two sizes, cell by cell (390 tapes). `py/front_steps.py lean` writes the lists. The Lean files take about 13 minutes and 4.3 GB the first time (`FrontRows` 2 to 3 minutes each).
- **What this does not say**: nothing about fronts that hold a number, so it does not decide the machine. And as for the narrow shape, these tapes are reached; that nothing else counts as an arrival on the way is only tested.

## The other half of the step from the 16 fronts (26 December 2026)

`lean/StackSteps.lean`. **`whole_step`: from an arrival with one of the 16 fronts that put a number away, k at least 200 and m at least 3k + 1200, the machine reaches the next arrival, with
the next end.** So the step from every one of the 43 fronts is now proved for large numbers. The 5,616 cases behind it are run by `native_decide`, so this part trusts Lean's compiler, not only its
kernel. The rest of the proof is kernel only.

- **What fixes the next arrival**: with J words 0.3 put away and a long block 2.M, the cases are the way (one of four), the rest r of words 0.3, the end, M mod 12 and J mod 6, or J mod 72 for the way
  0.2 2.2 (0.3)^J 0.1. The table then gives the front and all counts, as c + a n + b j.
- **What becomes of J**: in 654 cases it is used up completely, and the next front is one of the 43 again. In the other 4,962 a number that grows with J stays in the front: a row of 0.3 or 0.2
  whose length is J times a fixed factor between 5/6 and 25/12. In 966 of these a long block 2.c stands there too, with c about 25J/6 or 125J/24. There are 152 different fronts when these numbers are left out.
- **How it is checked**: `lean/CountRun.lean` is a second small simulator. Its counts are c + a n + b j for unknown n and j, and it can take copies off a repeated word and put them back. So a case needs no hints about where to
  cut the blocks. It also jumps over the loops, each proved for any number of rounds: the two at the left end, and two in the middle that use up words 0.2 0.2 and build words 0.3, with three left sides each. `run_ok` says that
  what it reaches, the machine reaches. `lean/StackCases.lean` reads the next arrival off the tape and compares it.
- **Compared with the machine**: `py/stack_steps.py check` runs all 5,616 cases with small random n and j, and all three ends for each of the 16 fronts from random k and m, cell by cell. All reach the arrival of the
  table (up to 7.4 million steps).
- **What this does not say**: nothing about steps that start from a front that holds a number, so it does not decide the machine. As before, the tapes are reached, but that no other tape counts as an arrival on the way is not proved.

## What happens to a held number (26 December 2026)

- **In more than half of the cases it flows back** (`lean/StackBack.lean`, `native_decide`). The run goes on from the arrivals of the last section until one of the 43 fronts is back, with the same end. This
  happens in 2,949 of the 5,616 cases, in 654 of them at once, and k' and m' are again c + a n + b j (`back_ok`, `tally_all`). In the others the run comes to a place where a number is put away again, or was cut off.
- **Remainders alone fix the step.** With one held number, the next front and end were the same for numbers near 10^4, 10^9 and 10^20 with the same remainders, in all groups tried (`py/held_numbers.py remainders`; 240
  groups in a first version).
- **The held numbers form a stack over a finite list, as far as we can see.** In 1.0 million starts at the left end, from 32 random narrow shapes with k near 10^39, there were 515 fronts, all found in the first eighth,
  and 481 pieces between the numbers, 13 of them new in the second half. Up to 8 numbers were held at once (0.3^k and 2.m count as two). No halt.
- **In random runs no held number is ever small**: in 2.6 million starts the smallest was never more than about 300 times smaller than the largest.
- **But it can happen.** `shrink` picks remainders on purpose. After 150 rounds the smallest number was 10^14 times smaller than the largest, with 22 numbers on the tape, and it kept shrinking by about the same factor per
  round. So a list of fronts and pieces with the rule "all numbers are large" does not close, and no proof can come from it alone. Only the remainders decide, as in the Collatz problem.
- **Small numbers did not halt either**: in 32,000 tapes of this kind with the first four levels set to small random sizes, none halted within 3,000 list steps. This used only 12 patterns of tape, so it says little.

## For later

- Look for a rule that ties numbers to each other (V = m + 10k and its remainders) instead of one that only lists neighbours: windows of up to five blocks let halting tapes in (see above).
- Decide the rule with four neighbours for the front `1^11` alone: find out whether the window 0.5 0.2 0.5 0.5 or 0.5 0.2 2.5 0.5 can occur (`front_search 4 0`).
- The numbers in the front can become small only through an unlucky run of remainders (see above). A proof needs control of these remainders, as in the Collatz problem, or a rule that covers small numbers too.
- Extend `back` to the cases where a number is put away again, with the four loops of `put_away` inside `CountRun`.

- List the gadgets at the left end and prove each conversion (1^M into c's, c's into b's and 1s) with symtm, for all
  sizes. This gives a map on the counts and the gadget, which can then be iterated with exact integers to look for
  the E0-then-F0 pattern.
- Use `bbtools.cycles` with block size 7 to accelerate the runs past 10^10 steps.
- Tried on 12 November 2026: the generic accelerator `holdouts/1RB1LF_1LC0RD_0LD0LC_1RE0LA_0RA0RC_0RE---/py/accel.py`
  with block size 7 gives no real speed-up here (3·10^8 steps in 30 s, with either bounce setting), because a phase
  is not a repeated bounce at one end. A dedicated run-length simulator is needed, in the style of
  `holdouts/1RB1LC_1LC0RD_0LE1LA_---1RA_1RF0LA_0RF0RB/py/accel.py`: cross a run of b's in one move with the proved
  `zig`/`cR1`/`cR2`/`dL` crossings, and jump over the k rounds of a phase. The halting pattern to watch for is
  E reading a 0 that has a 0 on its left (E0 -> 1LF, then F0).

## No halt in 10<sup>100,000</sup> steps, in Lean (28 December 2026)

`no_halt_far` (`lean/BlockLong.lean`, `native_decide`, about 3 minutes): **no halt in the first 10<sup>100,000</sup> steps from blank tape.** The bound before was 10<sup>1,500</sup>.

The run uses the map on block sizes (`py/list_map.py`), now proved in Lean by hand (`lean/BlockRules.lean`, `step_ok`, kernel). Three things make it fast:

- **Large numbers stay closed.** A number is written c + v, with a small known part c and a large part v that the moves never look at. So a stretch of moves is run once for all values of v.
- **Loops are found and checked during the run.** When a form of the tape comes back with other numbers, one round is run with the numbers left open. If it works for all of them, as many rounds as fit are done with one
  division. No list of loops was put in by hand.
- **Loops are remembered.** On the way to 10<sup>30,000</sup> there are 995,071 jumps but only 9,674 different ones. The rest are look-ups, so the cost of a jump is little more than the arithmetic on the long numbers.

The number of jumps is about 33 for each factor of ten in the length of the tape. `BlockRun.lean` (kernel) proves that what the run reaches, the machine reaches; the search for loops is not verified and does not need to be, because every
loop is checked. Nothing in this method belongs to this machine except the rules of the map. It does not decide the machine.

```sh
holdouts/1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB/lean/check_blocks.sh      # about 3 minutes
```

## No halt in 10<sup>1,500</sup> steps, in Lean (27 December 2026)

`rsim_long` (`lean/RSimLong.lean`, `native_decide`): no halt in the first 10<sup>1,500</sup> steps from blank tape, by the
checked accelerated simulator `tools/lean/TM/RSim.lean`, in which every move and every jump over repeated stretches is
proved. It uses no rule of this folder. The bound in Lean was 10<sup>7</sup> before. The machine stays open.

```sh
holdouts/1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB/lean/check_big.sh      # about 2 minutes
```

## Files

- `lean/BlockMap.lean`, `lean/BlockRules.lean`, `lean/BlockRun.lean`, `lean/BlockLong.lean`, `lean/check_blocks.sh`: the map on block sizes proved, and the fast run that remembers its loops.
- `py/list_map.py`: the map on block sizes, its check against the machine, the halting remainders and the situations at the left end.
- `c/list_random.cpp`: the same map with cycle jumps from random lists.
- `c/word_tapes.cpp`: tapes made of the words b and c behind a left end, all of them or at random, and how many halt.
- `py/narrow_shape.py`: three halting tapes with a usual left end, and the returns to the narrow shape from random k and m.
- `py/arrivals.py`: the step from one arrival to the next, the 36 rules, the 43 fronts, and the comparison with the run.
- `lean/FrontSteps.lean`, `lean/FrontRows0.lean` to `FrontRows3.lean`, `py/front_steps.py`: the proved steps from the other fronts.
- `lean/CountRun.lean`, `lean/StackCases.lean`, `lean/StackRuns.lean`, `lean/StackSteps.lean`: the rest of the step from the 16 fronts that put a number away. `lean/StackTable.lean` prints its table for `py/stack_steps.py`,
  which runs the cases on the machine with `c/reaches.c`.
- `lean/StackBack.lean`, `py/held_numbers.py`: held numbers that flow back, and how small they can get.
- `lean/CrossRun.lean`, `lean/VRule.lean`, `py/v_rule.py`: the proved step from the narrow shape, for all sizes, and the numbers in it.
- `py/pieces.py`, `py/pieces.txt`: the list of fronts and pieces, how it was grown, and the comparison with the run.
- `py/windows.py`, `c/word_test.cpp`: test of the list, and the closure of windows of neighbouring blocks.
- `c/front_windows.cpp`: the same kind of rule for the front `1^11` only, tested on all short tapes.
- `c/front_search.cpp`: a stronger search for halting tapes in such rules, also with the first blocks remembered.
- `py/changed_tapes.py`: changes the numbers on real tapes at random and counts halts (needs `tools/runjump`).
- `lean/Rules.lean`: `round`, `zig`, `cR1`, `cR2`, `dL`, generated by `py/gen_rules.py` (`bbtools.symtm`).
- `c/tok.c`: prints the tape at events (here: state A at the left end), tokenized into the words b and c.

## Status

Open. Lean: `step_none_iff`, no halt in 10,000 steps by the kernel and in 10^7 by `native_decide` (`lean/Blank.lean`),
and the rules above (`lean/Rules.lean`, kernel), and the step from the narrow shape to the next return for all sizes (`lean/VRule.lean`, kernel), also from 26 other fronts (`lean/FrontSteps.lean`, kernel). C (`tools/c/triage.c`): no halt in 10^9 steps.

## Pages

- [`pages/holdouts/1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB/explainer.html`](../../pages/holdouts/1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB/explainer.html)
- [`pages/holdouts/1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB/proof-status.html`](../../pages/holdouts/1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB/proof-status.html)

## Check

```sh
# rules for one front: about a minute each on 4 cores, both end with a halt
g++ -O3 -std=c++17 -pthread -o fw holdouts/1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB/c/front_windows.cpp && ./fw 2 5 7 && ./fw 3 20 8
g++ -O3 -std=c++17 -pthread -o fs holdouts/1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB/c/front_search.cpp && ./fs run "0.5 0.2 0.5 0.2 2.5 0.5 0.2 0.15 0.1 2.5 0.5 0.2"
. /etc/profile.d/lean.sh && holdouts/1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB/lean/check.sh
PYTHONPATH=tools/py python3 holdouts/1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB/py/gen_rules.py
gcc -O2 -o tok holdouts/1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB/c/tok.c && ./tok 1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB 100000000 at A L b=1111110,c=111110 1000000
```

## Accelerated run

Trusted computation: `tools/c/rleaccel.cpp` (compiled port of `tools/py/bbtools/rleaccel.py`, checked against it by
`tools/tests/test_rleaccel_cpp.py`), blocks of 6, runs from blank tape without a halt to 1.32·10^11 machine steps (exact; tape:
485,514 cells). It ran about 30 minutes, resumed from a checkpoint after interruptions, so its macro count
(22,070,000,000) differs from an uninterrupted run's. Command: `g++ -O2 -o rleaccel tools/c/rleaccel.cpp && timeout 1800 ./rleaccel 1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB 6 1000000000000000 run.ck 300`.

## Where it can halt (24 December 2026)

`lean/Untouched.lean` (kernel, written by `tools/haltside/lean_cert.py`): `halt_untouched`, if the run from blank tape halts, the
head is then on a cell it has never visited, with untouched tape all the way to the left. How often the head reaches that end is in
[HALT_SIDE.md](../HALT_SIDE.md).
