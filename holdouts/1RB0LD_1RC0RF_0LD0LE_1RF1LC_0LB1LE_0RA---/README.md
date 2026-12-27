# 1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---

bbchallenge id 18251. One of the six-state holdouts whose halting from blank tape is open. Group G01.
**Family:** Base-4 drifting counter: blocks of (010)^n eaten at rates 4, 12, 48, 192, ... with a wall phase that reloads the first block.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LD |
| B | 1RC | 0RF |
| C | 0LD | 0LE |
| D | 1RF | 1LC |
| E | 0LB | 1LE |
| F | 0RA | --- |

## What it does

**The question is open.** The tape is a list of blocks `(010)^n` separated by short walls `(10)^s` (s = 4, 5, 6 or 8) and, near the right end, by single 1s. Each time the head comes back to the left end in state C, the first block has lost 4 copies and the *i*-th block 3·4^*i*−1 copies: a counter in base 4 whose digits are whole blocks. When the first block is down to 5 copies, a wall phase of *s*−1 visits eats 3 copies per visit from the second block, which then becomes the new first block (seen: 48 → 17; predicted next: 792 → 773). The tail at the right end runs a cycle of four visits that adds one block of 4^k-sized length. Shift rules are proved in Lean; the list rule is checked against the run. The rules of the list are now all proved; they carry the run for about 2^31,179 visits of the left end, and then its pattern breaks (*The width is not always odd* below).

![defect picture](../../pages/holdouts/1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---/defects.png)

Defect picture of the first 3·10^7 steps (time runs down, rows at equal step spacing; dark where the periodic background breaks); made with `c/st.c` and `py/img.py` of the shared folder, see Reproduce.

### Equivalence

Same transition graph with other start states (other groups' folders): `1RB1LE_0RC---_1RD0LA_1RE0RB_0LA0LF_0LD1LF`
(G03), `1RB0RD_0LC0LF_1RD1LB_0RE---_1RA0LC_0LA1LF` (G02). The picture and the drifting walls look like those of
`1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB` (G01), but the rule tables are different.

### The counter

At each visit of the head to the left end in state C (`./evw 1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA--- 2e10 C L 010,10,1`; 51 visits up to 1.54·10^10
steps) the tape is `(010)^a1 (10)^s1 (010)^a2 (10)^s2 ... (010)^an 1 (010)^t1 1 ...`: blocks of `010` separated
by walls `(10)^s` (s = 4, 5, 6 or 8), and a short tail separated by single 1s.

- **Main phase.** From one visit to the next a1 loses 4 and block i ≥ 2 loses 3·4^(i−1) (12, 48, 192, 768, ...).
  Every block is a multiple of its rate, so it reaches 0 exactly; it then disappears and its two walls merge
  (`(10)^4` + `(10)^4` → `(10)^8`), and the blocks behind it move up one place and slow down by a factor 4.
- **Tail.** The last block v (rate r) runs a cycle of four visits: `v |4|` → `v−r |1| 4r` → `v−2r |1| 8r+1` →
  `v−3r |1| 4r+1 |1| 16r` → `v−4r |4| 32r`, so a new block of 32r joins the list every four visits.
- **Wall phase.** When a1 = 5, the next s1−1 visits take 3 copies per visit from a2 (the other blocks keep their
  rates, shifted one place), while the wall in front of it wears down; then a2 − 3·s1 − 7 becomes the new a1.
  Seen: 48 with s1 = 8 → 17 at 5.29·10^9 steps; predicted next: 792 with s1 = 4 → 773.

| step | a1 | a2 a3 a4 a5 | tail |
|---|---|---|---|
| 5,288,115,385 | 17 | 828 2544 22464 20736 | 15361 |
| 6,024,967,865 | 13 | 816 2496 22272 19968 | 12289 · 12288 |
| 7,513,595,257 | 9 | 804 2448 22080 19200 | 9217 · 24577 |
| 15,391,174,905 | 5 | 792 2400 21888 18432 | 6145 · 12289 · 49152 |

The main-phase decrements agree with every pair of consecutive visits in the run (`c_right`, `c_bounce` and the
other shift rules of `lean/Rules.lean` are the sweeps they are made of).

### The same list seen from the right end: a base-4 odometer (24 December 2026)

Item 9 of the 24 December brainstorm asked for the drain law of this list. Seen at the visits of the **right** end
(head in F on the cell after the last block) the tape is

    P (010)^Xn Dn (010)^X(n-1) ... D2 (010)^X1 D1 (010)^X0

a short prefix `P` at the left end, blocks of `010`, and between them **digits** of a base-4 counter. A digit has
four shapes, A = `(10)^2`, B = `0`, C = `011 (10)^2`, D = `011 0`, and a width e ≥ 0: e extra copies of `(10)^2` in
front of its last part (`(10)^(2e+2)`, `(10)^(2e) 0`, `011 (10)^(2e+2)`, `011 (10)^(2e) 0`). The walls `(10)^s` of
the left-end view above are these digits; the width counts the blocks that ran out there. One trip adds 1 to the
counter, lowest digit last:

- the digits D at the end become A (the carry), and the first digit that is not D steps A → B → C → D;
- A → B and C → D add one copy to the block on the digit's right, B → C takes two copies from the block on its
  left, and the last block gains one more copy on every trip. The width plays no part.

Over the 16 trips of two neighbouring digits a block loses 6 copies; the rates 3·4^(i−1) per left-end visit above
follow. This rule was compared with the raw machine on every one of the first 20,000 visits (19,862 are such
steps, no mismatch; `c/digits_acc.c 20000 0 1`), and `c/digits_acc.c` uses it to follow the run, running the machine
itself at every visit the rule does not cover (436 of the first 1.3·10^8). Those visits are:

- a **carry out of the left end** (every digit is D): the prefix alternates between `1` and `10` and the first block
  changes by −1, +1, −1, +1 in turn (with the −2 of its own digit between carries: −4 per two carries, the
  countdown above); every fourth carry the head stays at the left for two visits and a new last digit D with a
  block of 4 appears;
- a **block running out**: it is always at exactly 3 copies, with C on its left and B on its right, when its digit
  wants two more; the block disappears and the two digits become one digit of width e1 + e2 + 1.
- the first block running out (visits 29,147 and 119,254; not again in the first 10^11 visits).

**The accelerator (24 December 2026, second version).** The first version ran the uncovered visits cell by cell
on the whole tape, 4·10^10 steps for the first 1.3·10^8 visits, and the tape grows by three cells a visit. Now they
run on a run-length tape (`rle_trip` in `c/digits_acc.c`): each side of the head is a stack of runs `(word)^count`
under a small buffer of cells. When the head asks a run for its next copy for the second time in the same state,
after a net shift of exactly that copy, and the cells on the other side are the same as far as the head went into
them, the cycle provably repeats, and the rest of the run is crossed in one jump (the same test with two or three
copies per cycle). No rule is built in; a jump is only taken when that test holds, and never onto the cell where
the visit ends. A visit then costs a few hundred steps whatever the tape length. When a block of fewer than three
copies splits the list, the tape stays in run-length form until the list reads back. Checks and results:

- `digits_acc 3e7 0 2` runs both versions at each of the 363 uncovered visits of the first 3·10^7 and compares the
  lists: no difference (6.2·10^9 cell-by-cell steps against 47,253 run-length steps);
- at 1.3·10^8 visits the list is the one the first version ended with;
- on 160 random lists with blocks of up to 1,209 copies (`py/acc_check.py`, seeds 12 and 5, 3,000 visits each) the
  run-length tape and the cell-by-cell machine end with the same list, and the three lists that halt do so at the
  same visit; the list of the paragraph below that halts at visit 40,501 halts there on the run-length tape too
  (this list caught an error in reading the list back while the program was written);
- **10^11 visits in about twelve minutes, no halt.** 16,457 visits are run on the machine (719,037 run-length
  steps, 49,773 jumps). The list has 17 digits; the last block holds 5.7·10^10 copies, so the tape is about
  3.0·10^11 cells long. The first block holds 613 copies at visit 1.3·10^8, 546 at 6·10^9 and 468 at 10^11.

**Jumps over many visits, and the end of the first block (24 December 2026, third version).** Between two
uncovered visits the list only counts, so `bulk` does n visits at once: the digits are a base-4 number v, the new
digits are those of v + n, and each block changes by the number of times its neighbour digits step to B or D (one
copy more) or to C (two copies fewer), which is a count of the numbers in (v, v + n] with given low digits. n is cut
(by bisection) so that no block involved comes within a few copies of running out, and before the digits are all
D. With this the first 10^11 visits take 0.04 seconds and end with the same list as the run above; with the jumps
switched off (`NOBULK=1`) the list at 3·10^9 visits is the same.

*The second form* (a matter of reading, as it turned out: see "Wide digits, run-out blocks" below). When an inner block runs out the list does not read back at once: the part to the right of the
break is the same odometer in another phase,

    ... (100)^Y[n] g[n] ... g[1] (100)^Y[0] 1 0

with digits A = `(10)^(2e+2)`, B = `(10)^(2e+1) 00`, C = `1110 (10)^(2e) 100`, D = `1110 (10)^(2e-1) 00 100`
(for e = 0, D is `1 100 100`). One visit adds 1 to the number as before. A step of digit j ≥ 2 takes one copy from
the block on its right; a step from B to C takes one from the block on its left as well; a digit that goes from D
back to A gives one copy to the block on its right; the last block gains one copy, and three when a digit other
than the last one steps. The form lasts until the carry reaches the break, 4^(digits right of the break) visits.
At visit 1.9·10^12 the fourth block runs out and 15 digits stay in this form for 2.5 million uncovered visits, so
it is needed. `second_parse` and `bulk2` jump it like the first form. The rule is measured, not proved:
`digits_acc 1e12 0 5` compares it with the tape one visit at a time, 15,635 visits and no difference, and the
same over the long stretch at 1.9·10^12 (2,545,674 visits, no difference); the many-visit jump there ends with
the same list as the one-visit run.

*The second-form trip in Lean (24 December 2026).* `lean/Second.lean` (written by `py/second.py`) proves one trip of
the second form for a carry chain of any length and digits of any width. The head carries a window `1 1 C> 0 0` left
through the blocks of `100` (`zig2`). Each digit D it meets becomes the digit A of the same width, and two copies
leave the block on its left (`passD2` for width 0, `passDw` for the wider ones). The first other digit is stepped and
the head turns: `trip2_A` (the window turns at `1010`: A becomes B for any width, and C becomes D for width at
least 1), `trip2_B` (B of any width becomes C; the head runs through the digit and takes the copy on its left) and
`trip2_C` (C of width 0 becomes D). On the way right the head passes the blocks and the digits A it has made
(`rr`, `fpass`) and the last block gains one copy. So the single-visit rule behind the second-form jumps is proved,
for carried blocks of at least two copies. The count over many visits is in the next paragraphs. Not proved: the visit where the carry
reaches the break and the second form ends.

*The count over many visits in Lean (24 December 2026).* `lean/Cycle.lean` (written by hand, on top of
`lean/Carry.lean`) adds the trips of the first form up. `Trips n c c'` says that `c'` is reached from `c` by
exactly n trips, each an instance of `trip_A` or `trip_B`. The theorem `cycle`: if the lowest k digits all show
digit 0, then after exactly 4^k − 1 trips they all show digit 3; the block on the left of digit k has lost 2
copies, the block on the left of digit i < k has lost 6·4^(k−1−i) + 1 copies, and the last block has gained
6·4^(k−1) − 2 (for any tape on the left and any block sizes that leave at least one copy). The proof is an
induction on k: a cycle of k + 1 digits is four cycles of k digits with the three steps of digit k + 1 between
them. This is the count behind `bulk`: any number of visits splits into such cycles and single trips, digit by
digit. `cycle` starts from all digits 0; the next theorems start anywhere.

*Any number of visits from any digits, in both forms (24 December 2026).* `vis_jump` (`lean/Cycle.lean`): if the
lowest k digits show the number t and t + n is still below the next carry out of them, exactly n trips lead to t + n.
With the sizes B_i the blocks would have at the number 0, the block on the left of digit i holds
B_i + ⌊t/4^(i+1)⌋ + ⌊(⌊t/4^i⌋+2)/4⌋ − 2⌊(⌊t/4^(i−1)⌋+2)/4⌋ copies, and the last block has gained
t + ⌊t/4⌋ + ⌊(t+2)/4⌋. The only condition is one inequality per block, checked once: the copies at the start (with
the gains up to there) must outlast all drains up to the end. `bulk` makes a stricter test of this kind before a jump.

`jump2` (`lean/SecondCount.lean`) is the same for the second form, for digits of any width. If a copy of `100` that
ends a digit C or D is counted with the block on its right, blocks only shrink there: the block on the left of digit
i loses one copy at each step B → C of digit i, one at each step A → B of digit i+1, and one more per cycle of digit
i+1 (at C → D if it is wide, at D → A if not). So it is enough that every block still has two copies at the end.
`py/jump_check.py` runs both statements on the machine for 60 random lists each; all agree.

*Wide digits, run-out blocks, and what the second form is (24 December 2026).* `lean/Wide.lean` (written by
`py/wide.py`) closes three gaps. Read in the cut of `lean/Carry.lean` the digits of width e are `(10)^(2e) 1`,
`(10)^(2e) 0`, `011 (10)^(2e) 1` and `011 (10)^(2e) 0`.

- `wide_jump` is `vis_jump` for digits of any width: the blocks change by the same amounts, the width plays no part.
- A block that runs out makes one digit of its two neighbours. If one copy is left between the digits 2 and 1, the
  tape already is a digit 3 of width e1 + e2 + 1, cell for cell (`runout_read`; with a 0 on the left, a digit 1:
  `runout_read0`). If no copy is left between two digits 3, the next carry turns them into one digit 0 of that width
  (`passDD`). `tripd_A` and `tripd_B` are the two trips with any number of such pairs in the carried part.
- *The second form is the first form read one cell over.* `0 (100)^Y` is `(010)^Y 0`, and with that shift its digits
  A, B, C, D are the digits 0, 1, 2, 3 above and its blocks differ by at most one copy (`second_as_first` in
  `py/jump_check.py`, checked on 200 random tapes). The accelerator sees a second form only because its parser stops at
  a pair of digits 3 with no copy between them. So the visit where "the carry reaches the break" is the trip of
  `passDD`, and `jump2` is a second proof of the same count.

On the raw run (`c/visit_classes.c 2.2e9`) `tripd_A` and `tripd_B` cover every visit whose carry does not reach the left end
of the tape: 31,402 of 31,435 visits, the other 33 are at the left end (next paragraphs).

*The left end (24 December 2026).* Read in the same cut, the list starts with a prefix, blank or a single `1`, and a
first block of n copies. `lean/LeftEnd.lean` (written by `py/left_end.py`) proves all trips whose carry gets there. The
head turns into a window `011011 C>` that runs back to the right end two copies at a time (`sweep`) and moves one
copy from the right of each digit to its left.

| theorem | what the carry finds | what it leaves |
|---|---|---|
| `left_blank` | blank, a first block | prefix 1, the block unchanged |
| `left_digit3` | blank, no first block, a digit 3 of width e | prefix 1, a digit 0 of width e |
| `left_one` | prefix 1, no first block, a digit 1 of width e | blank, a digit 0 of width e |
| `left_digit1` | blank, no first block, a digit 1 of width e + 1 | prefix 1, a digit 0 of width e |

With prefix 1 and a first block the trip is `tripd_A`: the 1 becomes a 0 and the prefix is blank again. In the four
trips the last block gains three copies if the number of copies the window crosses is odd; if it is even it gains two,
and a new digit 1 with a block of one copy is made at the right end. So every kind of trip in the run is now proved.
`py/list_model.py` puts them together as one list rule: on 20,000 random tapes it gives the machine's tape every time it
applies (19,013 times); the other 987 have blocks too small for the rules.

*What is left of the question.* In the own run every block between two digits keeps a fixed remainder mod 6 (`F` in
`list_model.py`; 1 when both digits are 0) and the first block a fixed remainder mod 4, so no digit ever lacks copies; this was
checked at each of 10^6 trips. All blocks run out exactly when a carry reaches the left end. The
list then shrinks to a small one that changes only at the left-end visits (`left_event`): for each block the number of
left-end visits u until it is empty, for each digit its width. Each visit takes 1 from every u; every second visit adds
a block and a digit of width 0; an empty block joins its two digits (widths e + e' + 1) and multiplies every u on its
right by 4. The one place where the remainders can go wrong is the end of a first block: the digit behind it must have **odd
width** (then the next first block 6m + 6 is right mod 4), and the block after it must outlast it. The small list agrees with the trip
rules at 2,500 left-end visits in a row (`events 2500`, about 2^614 visits of the right end; 4,988 in a longer run).

Followed for 6·10^7 left-end visits (`c/left_events.c 6e7`), where the list has 7.2 million digits (more than
10^4,300,000 visits of the right end), no halt. Eight first blocks have ended, with widths 1, 3, 1, 5, 13, 5, 9, 5
behind them: all odd.

*The width is not always odd (24 December 2026).* Number the blocks in the order they are made. The width between
two consecutive first blocks is odd exactly when their numbers have the same parity. At first the blocks of the other
parity are small and run out early. That changes after the first block that ends at left-end visit 3,178,918: from there on
the new blocks that last have the other parity. A block larger than everything on its left outlasts all of it,
because an empty block multiplies only what is on its right. In the list at that visit, block 17,194 from the left is
such a block and has the other parity. So the chain of first blocks must change parity by then, at an even width.
`py/first_blocks.py` follows that chain exactly (17,194 blocks; its first two steps give the first blocks 4·18,790,987 and
4·773,765,698 of the direct run): 6,924 more first blocks end, all but the last at an odd width (at most 45), and the
last one, the 6,931st in all, **ends at a digit of width 26**, after about 2^31,179 left-end visits. No first block is
used up before its digit on the way. So by this computation the machine runs without a halt up to there, and the hope that its pattern
of remainders holds forever is wrong.

*After an even width (24 December 2026, later).* `py/broken_lists.py` follows lists past the break: standard digits
jump as before, every other trip runs on the machine with long blocks cut short (same remainder mod 6) and matched back.
It agrees with the machine step by step on random lists (`check 1 25`: 2,891 steps, 0 differences) and reproduces the halt of
`1 4 A 36 B 1` at visit 40,503. What it shows:

- When an inner block runs out with a wrong remainder, its two digits either merge into one or vanish together and the
  blocks beside them join. The 96 local cases with digits of width up to 2 all go on; none halts at once.
- A halt needs a broken digit `01110` directly in front of the last block when a carry goes all the way to the left
  end (prefix blank), with an even number of copies on its left. Then the head reads the 1 in state F.
- In about 640 broken lists followed to 2^60 to 2^145 visits, a broken digit met a full carry more than a hundred times, always within the first few left-end visits after the
  first block had changed its remainder from 2. Two of the lists halted (at 2^16 and 2^71 visits); all the others went
  on.

*The real run past its break cannot be followed this way:* at the even width it has about 2^31,000 digits. Whether it
halts there depends on the remainders of those digits at the next few full carries, which the old-block chain does not
give. So the machine stays open; a halt soon after its first even width is possible but, going by the samples, not likely (*Past the break* below tests this on sample lists).

*Past the break (27 December 2026): probably no halt there.* What happens after the even width can be followed after all, because the newest
blocks take only a few forms at a given distance from the end of an old block. The counts below come from the list
rule and the exact macro; nothing in this part is proved.

- **Nothing happens at the even width itself.** The digit of width 26 is used up as usual, and the next first block has 12u − 158 copies,
  which is 2 mod 4 instead of 0. The dangerous moment is when that block is used up, about 2^31,191 left-end visits in.
- **The distance is known.** `py/past_break.py chain` follows the old blocks to that moment. 1,612 of them are left, and when the first block
  has 14 copies left, **all have the same u mod 4^40** (u = 6,234,536 mod 4^12): their ends fall on one lattice of visits.
- **Few forms.** `c/forms.cpp fresh` starts the small list from nothing and collects the blocks of the last 60 visits whenever all blocks older
  than 1,500 visits have that u mod 4^5. In 1,067 such visits from six different starts there are **9 forms**, the same from every start (one of
  them seen once). In the first 8,000,000 visits of the own run (`run`, where only the last three old blocks must agree) the same 9 make up
  3,943 of 4,422 cases; 17 more forms share the rest.
- **None halts at the moment itself.** `py/past_break.py forms` runs the exact macro through the moment on each of the 9 + 17 forms. The wrong length
  turns into one irregular block (remainder 1 mod 6) near the right end, and the counting goes on.
- **No halt was found later in this cycle either.** The irregular block then runs out between two walls or comes to the front, and that depends on
  blocks of middle age too. So 524 sample lists were taken (`forms fresh` with a window of 1,500 visits, six starts) and every irregular block was
  followed to its end: 518 finished without a halt, 6 were not finished in 15 seconds. In 36 of the 518 the last irregular block came to the front with
  length 0 mod 4, which starts another cycle.

The macro and the list model are those of
[`1RB0RD_0LC0LF_1RD1LB_0RE---_1RA0LC_0LA1LF`](../1RB0RD_0LC0LF_1RD1LB_0RE---_1RA0LC_0LA1LF/README.md): at a left-end visit the tape
here is a tape of that machine (state F here is D there), so the three machines of this table now share one model. As a check, lists taken from
`py/list_model.py` at left-end visits, where the rules are proved, evolve in the macro as they do here. The samples do not prove anything about the real run: they show
that a halt in this cycle is unlikely (none in 518).

*How far it goes now* (each run under a second, no halt in any):

| visits | first block | digits | visits run on the machine |
|---|---|---|---|
| 10^12 | 422 | 19 | 964 |
| 10^14 | 308 | 22 | 1,220 |
| 10^16 | 206 | 25 | 1,433 |
| 10^18 | 88 | 28 | 1,726 |
| 10^19 | 40 | 30 | 1,811 |
| 2.1·10^19 | **runs out** (visit 21,446,236,337,915,146,606) | | |
| 10^20 | 12,228 (the old second block) | 32 | 2,044 |
| 10^24 | 12,009 | 38 | 2,516 |
| 10^30 | 11,688 | 48 | 3,197 |
| 10^35 | 11,410 | 57 | 3,794 |

The first block of the 10^11 run is followed to its end: it runs out at visit 2.1·10^19 and nothing happens. The
three cells left of it join the prefix, the old second block (12,288 copies at that moment) is the first block
from then on, and the counting goes on. That block loses about 48 copies each time the number of visits is
multiplied by 10 at first and about 55 later, so it lasts to something like 10^250 visits; the program counts in
128-bit integers (and at most 60 digits in a jump) and stops being usable a little after 10^35. This is the same picture as the first two times a first block ran out (visits 29,147 and
119,254). So a halt, if there is one, does not come from the first block running out in the ordinary way; it would
have to come from a block reaching its end with the wrong residue (next paragraph), and none of the 3,794
uncovered visits up to 10^35 does. (The region-memo run above already excludes a halt for 2.26·10^139 steps, about
10^69 visits; what is new here is the list at those visits.)

Every inner block is 0 mod 6 when both its digits show A (and a fixed residue for each other pair of shapes), which
is why it reaches 3 exactly. Lists of this shape with other residues do halt: `(010)^2 0110 (010) 0 (010)^4` after
212 steps, and `1 (010)^4 (10)^2 (010)^34 0110 (010)^4` after 40,501 visits, when a block is at 4 instead of 3 with B on both
sides (`py/halting_lists.py`, `c/digits_acc.c 50000 1 0 1 4 A 34 D 4`). So here too the drain law does not decide
the machine by itself: what has to be shown is that every new block starts with the right residue, at the right
end (the block of 4, and the last block when it stops being last) and after the first block runs out.

This is the odometer of [`1RB1LE_0RC---_1RD0LA_1RE0RB_0LA0LF_0LD1LF`](../1RB1LE_0RC---_1RD0LA_1RE0RB_0LA0LF_0LD1LF/README.md),
the same table started in another state (there mirrored, with words `100` and walls `1010`, `0`, `1110`, `1`): its
digit rules for the last digit and one carry are proved in Lean for every block length (`lean/Odometer.lean` there)
and an exact macro follows that run to 10^1520 steps.

**The trip in Lean, with a carry chain of any length** (`lean/Carry.lean`, written by `py/carry.py`). Cutting the
tape one cell further left than above, the blocks are still `(010)^X` and the four digits are single short words:
`1` (digit 0), `0` (digit 1), `0111` (digit 2), `0110` (digit 3). Going left the head carries a window
`0 1 B> 0 0` through the blocks, five steps per copy. Every digit `0110` it meets becomes `1`; the first other
digit is stepped and the head turns; going right F shifts `001` to `010`, three steps per copy, to the right end.

| theorem | from | to |
|---|---|---|
| `trip_A` | `L 1 (010)^(b1+1) 0110 ... (010)^(bj+1) 0110 (010)^(x+1) F>` | `L 0 (010)^(b1+1) 1 (010)^(b2+2) 1 ... (010)^(bj+2) 1 (010)^(x+3) F>` |
| `trip_B` | `L (010)^2 0 (010)^(b1+1) 0110 ... (010)^(bj+1) 0110 (010)^(x+1) F>` | `L 0111 (010)^(b1+2) 1 (010)^(b2+2) 1 ... (010)^(bj+2) 1 (010)^(x+3) F>` |

Both hold for any number j of carried digits, any block sizes and any tape `L`; with no carried digit the last block
gains one copy in `trip_A` and two in `trip_B`. `trip_A` is digit `1` becoming `0` and, with `L` ending in `011`,
digit `0111` becoming `0110`. `trip_B` is the drain: digit `0` becomes `0111` and the block on its left loses two
copies. Seven local lemmas come from symbolic runs (`start`, `zig`, `passD`, `turnA`, `turnB`, `rr`, `rrdig`); the
induction over the carried digits is `descend` and `ascend`. Against the raw run (`py/trips.py 3e7`): 4,277 of the
4,578 trips in the first 3x10^7 steps are one of the two theorems (2,948 and 1,329), with no mismatch. The other 301
are not classified one by one here: they include a digit `0` whose left block has fewer than two whole copies (the
blocks running out, and the wide digits of the description above, which in this cutting show up as very short
blocks) and the trips that reach the left end.

### 10^4000 steps in Lean, for all three machines with this table (27 December 2026)

`lean/Run.lean` puts the rules above together in one proved program. The state is the list seen from the right end: the last block, and from
right to left each digit with its width and the block on its left. One round is two moves.

- **`jump`: many trips at once.** It goes to the largest number the digits can reach before the next carry leaves the digits with
  non-empty blocks, or before a block runs out. The block left of digit *i* has lost `loss v` copies in the net when that digit and
  those left of it have counted to `v`; `loss` repeats with `+6` every 16, so the last `v` a block survives is a formula (`vmax_ok`). `n` trips
  take at least 2n² steps, because the last block gains a copy in each (`many_ge`, `jump_spec`).
- **`one`: a single trip.** Usual digits, run-out blocks and a blank left end use `tripd_A`, `tripd_B` and `left_blank` (`quick`). All
  other trips, for example over an irregular digit or with an empty first block, run on the tape itself, with equal blocks crossed at once and the sweep
  from the left end taken two copies at a time (`slow`). Its end is read back as a list; `readL_spec` proves the reading, and every tape can be read.

In 10,000 rounds only 38 to 57 trips are of the slow kind. In a run of this length each machine makes about 2.3 rounds per visit of the left end.
`count_sound`, `count_sound1` and `count_sound2` turn the counted steps into steps from blank tape for this machine,
`1RB0RD_0LC0LF_1RD1LB_0RE---_1RA0LC_0LA1LF` and `1RB1LE_0RC---_1RD0LA_1RE0RB_0LA0LF_0LD1LF`. `lean/RunLongA.lean`, `RunLongB.lean` and `RunLongD.lean` (`check_long.sh`, about
6 minutes each) make 80,000 rounds: no halt in 10^4000 steps. The time grows a little faster than the square of the number of rounds, so the
break near visit 2^31,179 of the left end stays far out of reach.

### Halting

The machine halts on reading 1 in state F. The main phase needs a1 = 1 mod 4 to come down to exactly 5; the reload
a2 − 3·s1 − 7 is 1 mod 4 when s1 is a multiple of 4 (a2 is a multiple of 12), not for walls of 5 or 6 (a `(10)^6`
appears near the tail at 4.95·10^9 steps). That is not a halting condition, though: started by hand from
`C> (010)^5 (10)^s (010)^48 (10)^4 (010)^96` with s = 6 the machine ran 1.5·10^10 steps without a halt (s = 4: 1.1·10^8 steps checked),
switching between the `(010)` form above and a second form with blocks `(001)^n` and walls `(01)^s`, in which the
same counter runs. Small hand-made tapes with a1 ≤ 9 and walls of 4, 5, 6, 8 ran 3000 visits without a halt. The
halting condition at the level of the list was not identified then; see *What is left of the question* above.

## What is established

| level | claim | where |
|---|---|---|
| kernel | **The halting configurations.** The machine stops exactly when it reads the symbol of a halting transition (F1); the generated statement covers every configuration. | `step_none_iff`, `lean/Blank.lean` |
| kernel | **No halt in the first 10,000 steps.** The list simulator of the shared library, proved to agree with the machine's semantics, runs 10,000 steps from blank tape without a halt, evaluated by Lean's kernel. | `blank_runs_kernel`, `lean/Blank.lean` |
| native | **No halt in the first 10^7 steps.** The same run, evaluated by compiled code. | `blank_runs_native`, `lean/Blank.lean` |
| trusted | **No halt in the first 10^9 steps.** The C simulator `tools/c/triage.c` runs 10^9 steps without a halt; at the end 67,112 cells have been visited and 22,378 of them hold a 1. | `holdouts/triage.json` |
| heuristic | **Growth shape: exp/sqrt.** Left of the start, the visited part of the tape grows like the logarithm of the step count: each new cell costs a roughly constant factor more time, the signature of a *counter* or of a Collatz-like map whose values are written on the tape (fitted exponent 0.051). Right of the start it grows like the square root of the step count, the signature of a head sweeping back and forth across the whole tape and adding a cell or a few at the end of each sweep (a *bouncer*-like shape) (fitted exponent 0.483). | `tools/py/bbtools/triage.py` |
| kernel | **Shift rules over the (010) background.** Eight shift rules for every length n, among them the wall `1011` crossing `(010)^2n` to the right in 28n steps, the turn at the right end (38n+20 steps), and the left-going crossings of `(010)`, `(001)`, `(100)` in 5n steps. | `c_right`, `c_bounce`, `e_left` …, `lean/Rules.lean` |
| trusted | **No halt in the first 10^11 steps.** A plain C simulator (`longrun.c`, on `tools/c/tm.h`) runs 10^11 steps from blank tape without a halt; at the end the head has visited cells -122 to 896,652 and 298,934 cells hold a 1. | `holdouts/1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB/c/longrun.c` |
| kernel | **One trip of the base-4 odometer, for a carry chain of any length.** At a visit of the right end the tape is blocks `(010)^X` with digits `1`, `0`, `0111`, `0110` between them. A trip turns every trailing digit `0110` into `1` and steps the first other digit; stepping `0` takes two copies from the block on its left. Proved for any number of carried digits and any block sizes; 4,277 of the first 4,578 trips are these two theorems (raw run, no mismatch). | `trip_A`, `trip_B`, `lean/Carry.lean`; `py/trips.py` |
| trusted | **The list at the left-end visits.** All 51 visits of the head to the left end in state C up to 1.54·10^10 steps were read off the direct run. Between consecutive visits of the main phase the first block loses 4 copies and block *i* loses 3·4^*i*−1 (every comparison agrees); a wall phase (96, 93, 90) reloads the first block with 89, which runs 89, 85, …, 5; a second wall phase (36, 33, …, 18) reloads it with 17, which runs 17, 13, 9, 5. | README.md, the map |
| heuristic | **A deterministic counter, no sign of a halt.** The run is a nested counter whose digits are block lengths of the form 3·4^km (plus 1 at the tail); nothing random is involved, so the probviously argument does not apply. Halting needs F to read 1; hand-made tapes with other walls in front of the second block (s = 6 instead of 4 or 8) also ran 1.5·10^10 steps without a halt. | README.md |
| native | **No halt in the first 10^4000 steps.** 80,000 rounds of the proved run on the list. | `blank_runs_long`, `lean/RunLongA.lean`; `lean/Run.lean` |
| open | **Does it halt from blank tape?** Not known. By computation the run follows the proved rules, without a halt, for about 2^31,179 visits of the left end; then a first block ends at a digit of even width and the pattern of remainders breaks. Lists past such a break mostly go on, but some halt. | README.md, *The width is not always odd* |

Levels: kernel = checked by Lean's kernel; native = Lean with `native_decide`; trusted = a computation in this repository (C or Python) that is not formally verified; heuristic = an argument or an observation, not a proof.

## Further work

Write the list-level simulator (main phase, merges, tail cycle, wall phase with the reload a2 − 3·s1 − 7) including the second form with `(001)^n` blocks, and check it against all 51 visits and against runs from constructed tapes; then run it far and look for a configuration that reaches F on a 1. The rates 4^i suggest the blocks are digits of a base-4 counter, which would give step counts in closed form.

## Files

- `lean/Run.lean`: the proved run on the list, for the three machines with this table; `lean/RunLongA.lean`, `RunLongB.lean`, `RunLongD.lean`: 10^4000 steps.
- `lean/Carry.lean`: one trip of the base-4 odometer with a carry chain of any length, written by `py/carry.py`; `py/trips.py` checks it against the raw run.
- `lean/Rules.lean`: shift rules over the (010) background, generated by `py/gen_rules.py` (`bbtools.symtm.prove` through `holdouts/1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB/py/rulegen.py`).
- Shared tools of this worker's six G01 machines, in `holdouts/1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB/`: `py/rulegen.py` (symbolic runs and Lean rule files on top of `bbtools.symtm`), `c/evw.c` (the tape at every visit of the head to one end, as runs of given words; `TAPE=...` starts from a constructed tape), `c/longrun.c` (plain direct simulation), `c/st.c` + `py/img.py` (the defect picture).

## Deep exact run

No halt in the first 3.83x10^19 steps: the macro simulator `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/c/msim.c` with blocks of 6 cells ran
from blank tape to step 38,350,288,749,170,965,057. It is exact, and at this block size it agrees with the
direct simulator after 2,000,061,359 steps (`python3 holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/deep.py run 240`, then `verify`).

## Pages

- [`pages/holdouts/1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---/explainer.html`](../../pages/holdouts/1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---/explainer.html)
- [`pages/holdouts/1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---/proof-status.html`](../../pages/holdouts/1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---/proof-status.html)

## Reproduce

```sh
. /etc/profile.d/lean.sh      # after scripts/setup-lean.sh
holdouts/1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---/lean/check.sh
holdouts/1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---/lean/check_long.sh   # no halt in 10^4000 steps for the three machines, compiled code, 6 min each
gcc -O2 -o triage tools/c/triage.c && ./triage 1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA--- 1000000000
python3 holdouts/1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---/py/gen_rules.py      # rewrites lean/Rules.lean
python3 holdouts/1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---/py/carry.py          # rewrites lean/Carry.lean
python3 holdouts/1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---/py/trips.py 3e7      # trip_A and trip_B against the raw run, about two minutes
gcc -O2 -o digits_acc holdouts/1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---/c/digits_acc.c
./digits_acc 3e7 0 2      # run-length tape against the cell-by-cell machine at every uncovered visit, 40 s
python3 holdouts/1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---/py/acc_check.py ./digits_acc 12 80   # the same on random lists
./digits_acc 1e11 0 0     # 10^11 visits, under a second (NOBULK=1 ./digits_acc 3e9 0 0 for the run without many-visit jumps)
./digits_acc 1e12 0 5     # the second-form rule against the tape at every visit it covers
python3 holdouts/1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---/py/second.py          # rewrites lean/Second.lean
python3 holdouts/1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---/py/wide.py            # rewrites lean/Wide.lean
python3 holdouts/1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---/py/left_end.py        # rewrites lean/LeftEnd.lean
python3 holdouts/1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---/py/list_model.py random 1 20000   # the complete list rule against the machine
python3 holdouts/1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---/py/list_model.py events 2500      # the small list against the trip rules, 6 seconds
gcc -O2 -o left_events holdouts/1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---/c/left_events.c && ./left_events 6e7   # the small list far ahead, about 70 seconds
./left_events 3.2e6 3178918 blocks.txt && python3 holdouts/1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---/py/first_blocks.py blocks.txt   # the first even width, about eight minutes
./digits_acc 50000 1 0 1 4 A 36 B 1   # a list with an even width that halts
python3 holdouts/1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---/py/past_break.py chain blocks.txt   # one first block past the even width, about 7 minutes
g++ -O2 -march=native -o forms holdouts/1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---/c/forms.cpp && ./forms fresh 0 3000000 1500 5 6234536 > forms.txt   # the 9 forms, 10 s; add 1500 for the sample lists
python3 holdouts/1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---/py/past_break.py forms forms.txt 3 15   # each through the moment and 15 s further
python3 holdouts/1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---/py/broken_lists.py check 1 25   # the rule for broken lists against the machine
python3 holdouts/1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---/py/jump_check.py      # the two jump theorems against the machine
gcc -O2 -o visit_classes holdouts/1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---/c/visit_classes.c && ./visit_classes 2.2e9   # which theorem covers each visit, 15 seconds
./digits_acc 1e20 1 0 | grep -B3 -A3 "^EXC 21446236337915146606"   # the first block runs out
./digits_acc 1e35 0 0     # the list at 10^35 visits
gcc -O2 -o evw holdouts/1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB/c/evw.c && ./evw 1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA--- 1000000000 C L 010,10,1 | less -S   # the tape at each visit
gcc -O2 -o longrun holdouts/1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB/c/longrun.c && ./longrun 1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA--- 100000000000   # 15-40 min
gcc -O2 -o st holdouts/1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB/c/st.c && ./st 1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA--- 30000000 1500 st.pgm && python3 holdouts/1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB/py/img.py st.pgm pages/holdouts/1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---/defects.png 1400 1500 3
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0RD_0LC0LF_1RD1LB_0RE---_1RA0LC_0LA1LF`](../1RB0RD_0LC0LF_1RD1LB_0RE---_1RA0LC_0LA1LF/README.md): rename A→E, B→A, C→B, D→C, E→F, F→D; it is this table started in state B
- [`1RB1LE_0RC---_1RD0LA_1RE0RB_0LA0LF_0LD1LF`](../1RB1LE_0RC---_1RD0LA_1RE0RB_0LA0LF_0LD1LF/README.md): rename A→C, B→D, C→E, D→A, E→F, F→B; it is this table started in state D

<!-- end of related machines -->
