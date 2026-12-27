# 1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA

bbchallenge id 89727. One of the six-state holdouts whose halting from blank tape is open.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RF |
| B | 1LC | 0LF |
| C | 1RD | 0LB |
| D | 0RA | 1RE |
| E | 1RD | --- |
| F | 0RC | 0LA |

## What it does: two periodic regions that turn into each other

The tape is made of two periodic regions and a few dozen defects. One region repeats the 8-cell word `00100101`
(blocks of single 1s), the other `11111010` (blocks of five 1s); the defects are blocks of 3, 7, 9, 11 or 13 ones.
Counting the blocks of each length (`tools/c/tmrun ... every`, `py/regions.py`):

| steps | tape length | single 1s | blocks of 5 | defects |
|---|---|---|---|---|
| 4·10^8 | 32,011 | 4,483 | 3,727 | 21 |
| 8·10^8 | 45,179 | 8,150 | 4,366 | 21 |
| 1.2·10^9 | 50,497 | 8,191 | 5,309 | 48 |
| 1.6·10^9 | 62,321 | 14,968 | 4,141 | 48 |

The head sweeps back and forth across the tape. Moving right it turns the region of single 1s into the other one (the results are rotations of `11111010`) a whole word at
a time: in state E every `00100101` becomes `10101111`, in state D every `10100100` becomes `11110101` (`sweepE`,
`sweepD`, proved in Lean for any number of copies, 8 steps a word). The sizes of the two regions go up and down
while the whole tape grows like the square root of the step count; most of the tape is right of the start, the
left end barely moves.

## The counter reading, and a shape screen (5 December 2026)

**The same table as [`1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC`](../1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC/README.md)**
(started in another state), and its reading works here. Look at the tape every time the head, in state B, stands on
the blank cell just right of the tape, read it in two-cell symbols P = `01`, Q = `11` aligned to the right end, and
group it as P^p Q^q, written p.q. Then the tape is a short left part (`1.4` and a few groups) followed by a
counter: the digits a = `2.5`, b = `2.1`, c = `3.4`, d = `4.3` and the walls `2.3` (rarely `3.5`), between runs
of the background word W = `2.2` (`01011111`), and the end `1.0` or `3.0`. The two periodic regions of the first look
are W (`11111010` read from another phase) and the word the leftward sweep turns it into; the defects are the
digits and walls. A sample at 5.5·10^7 steps (`W5` = five copies of W):

    1.4 a 2.3 b 2.3 2.4 b W1 3.5 W1 3.5 W4 d 2.3 W5 b W8 2.3 W5 c W20 2.3 W2 c W49 d W91 d W190 c W361 b W738 1.0
    1.4 a 2.3 b 2.3 2.4 b W1 3.5 W1 3.5 W4 d 2.3 W5 b W8 2.3 W5 c W20 2.3 W2 c W49 d W91 d W190 c W361 c W737 3.0
    1.4 a 2.3 b 2.3 2.4 b W1 3.5 W1 3.5 W4 d 2.3 W5 b W8 2.3 W5 c W20 2.3 W2 c W49 d W91 d W190 c W361 d W738 1.0
    1.4 a 2.3 b 2.3 2.4 b W1 3.5 W1 3.5 W4 d 2.3 W5 b W8 2.3 W5 c W20 2.3 W2 c W49 d W91 d W190 d W361 a W738 3.0
    1.4 a 2.3 b 2.3 2.4 b W1 3.5 W1 3.5 W4 d 2.3 W5 b W8 2.3 W5 c W20 2.3 W2 d W49 a W91 a W190 a W362 b W739 1.0

The lowest digit steps a → b → c → d → a, a carry goes left on d → a and a → b, and the runs next to a digit
that moves change by one: the passes of the sister machine. Up to 3·10^9 steps the left part takes 51 different
forms. The head reaches the left end of the tape only in rare bursts (steps 3 to 2,699, then 89,810,
29,550,873 and 875,073,355, the same six-step pattern each time), when a carry runs off the top digit. From about
1.1·10^9 steps the walls stand between pairs of digits and some runs shrink (one run goes 899 → 759 copies between
1.13·10^9 and 1.41·10^9 steps), so here too some runs are timers.

**Shape screen** (`py/shape_screen.py`, trusted; lead 36 of the 5 December list asked for a closed set of defect
configurations). The question is whether tapes of this shape halt when the lengths are not the ones the run
produced. Unlike its neighbour 1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB, where short-block counter tapes halt
readily, **no tape of the counter shape halted**:

| tapes | how many | steps each | halts |
|---|---|---|---|
| tapes of the run up to 10^9 steps, every W run reset to 1 or 2 copies, every digit after the first two groups replaced by a random digit | 800 | 5·10^7 | 0 |
| random words `1.4 a` or `1.4 2.6 b`, then 20 tokens from a, b, c, d, `2.3`, `3.5`, runs of 0 to 3 copies, end 1.0 or 3.0 | 2,400 | 2·10^7 | 0 |
| the same with 4 tokens, so that carries run off the top and the left end is rebuilt many times | 1,200 | 10^8 | 0 |
| the same with `2.4`, `3.3`, `2.6` also allowed anywhere (12 tokens) | 600 | 2·10^7 | 10 |
| `1.4 a 2.4` or `1.4 a 3.3`, then 12 tokens from a, b, c, d, `2.3` | 200 | 10^7 | 0 |

All ten halts in the fourth row have several of `2.4`, `3.3`, `2.6` inside the counter body, where the run from
blank tape never puts them (it shows them only in the left part, within the first six groups). So the counter body
is robust: whatever the digits and however short the runs, no halt came from it. That points to a closed set of the form "one of finitely many left parts, then any word of digits, walls and
W runs", with the whole difficulty in the left parts and in how a carry arriving from the counter changes them. (A
closed set has to include the tapes in the middle of a pass too; the screen only tests tapes at pass boundaries.)

**Generic tools find nothing**, as for the rest of the board: the run-list closed-set search `rwlcps` (words of 2 to 14
cells, windows of 3 to 12 runs), cell-window CTL (`bbtools.ctl`, windows of 8, 12 and 16 cells) and a sampled
closure of token n-grams (3-grams leak to a halting word; 5- and 7-grams were still growing after 400 rounds of 400
passes, with no halt). A proof will need the pass written as a transducer on these tokens, the run lengths treated
as symbols, and a hand-made language of left parts.

## The pass rules (7 December 2026)

Every pass (one B-at-the-right moment to the next) of the first 3·10^9 steps was compared with a short list of
token rules (`py/pass_rules.py`, trusted). Write the tape as above, with W<n> for a run of n copies of W and an
explicit W0 between any two neighbouring groups that are not W. A pass is a carry that starts at the end and runs
left:

- the end alternates 1.0 → 3.0 → 1.0;
- a digit steps a → b → c → d → a; the carry goes on after d → a and a → b, and stops after b → c and c → d;
- walls `2.3` let the carry through unchanged;
- **fuse:** a b followed by `W0 2.3` becomes the single group `3.5`, and the carry stops;
- **unfuse:** `3.5` becomes `2.3 W0 b` and the carry goes on (the wall has moved one digit to the left);
- the run between X and Y loses one copy when X steps b → c, and gains one when Y steps a → b or Y is the end
  going 3.0 → 1.0.

**22,589 of the 22,618 passes follow these rules exactly**, run lengths included. In cells, b → c lengthens the
digit by one copy of W, which it takes from the run on its right; a fuse is that step when the run is empty.
So a run with a digit on its right gains two copies per cycle of its left digit and loses one (it grows), while a
run just left of a wall only loses (a countdown timer). When the timer is empty, the next b → c fuses the digit
with the wall, and the next carry moves the wall one digit to the left.

The 29 exceptions: 20 in the first 10^5 steps (the start), one wall born at the right end (step 113,703, end
`4.0`), and the 8 carries of the whole run that reach the left part (the last one starts the overflow excursion below): steps 2,879,811, 6,261,865, 14,634,759,
29,517,739 (a rebuild of the left end), 154,627,983, 230,201,155, 413,132,519 and 874,896,317 (another rebuild).
There the groups `2.4`, `3.3`, `3.6`, `3.7`, `2.6`, `2.7` take part: `2.4` and `3.3` behave like one binary
digit (3.3 → 2.4 passes the carry on, 2.4 → 3.3 stops it), and `3.6`, `3.7` are b fused with its neighbour. So the
whole question is now: the rules above (a counter with walls and timers, never halting by the shape screen), plus
a finite set of left-end moves met eight times in 3·10^9 steps.

Next: prove the rules in Lean for all run lengths (the leftward sweep is a zigzag that moves 8 cells left per
three turns, so it needs its own sweep rule), list the left-end moves completely, and build the closed language
on these tokens.

## The overflow excursion (7 December 2026)

At step 874,896,317 every digit is a or d (or a wall, or a half-digit that passes the carry), so the carry runs
off the top. What follows is not a rebuild of the left end but a second run of the counter over the whole tape:

- **The overflow pass converts the tape.** Every pass sweeps left only as far as the carry goes, and on the way it
  rewrites each copy of W = `01011111` into another block of period 8 (`00100101` in that phase), and each digit
  into its own block; the return sweep writes them back. On the overflow pass the carry never stops, so the whole
  tape is converted, at a steady 1,336 cells per 5,000 steps.
- **The counter restarts behind a front.** After the head turns at the left end, the counter runs again from the
  left, with its end at the front of the converted region instead of at the blank cells. For 234 million steps the
  head never reaches the right end (the tape stays 47,247 cells long), and the next B-right moment is at step
  1,109,372,282.
- **The same pass rules hold at the front.** Read at the moments when the head, in state B, reaches a new rightmost
  position (`tools/c/frontrun.c`), the tape left of the head ends in `2.3 W0 1.0`, and from one such moment to the
  next the counter follows the pass rules above with the last run growing by one copy every pass (the end acting
  like 3.0 → 1.0 every time): **5,802 of 5,855 front passes** (`py/excursion.py`, trusted, about 2 minutes).
- **Each old digit becomes a new digit.** The 53 other passes form 8 episodes of at most 9 passes, at front passes
  0, 22, 69, 161, 348, 714, 1,454 and 2,916: the front meets one of the converted old digits and, through a fixed
  short sequence (`2.3 W0 1.0` → `5.2` → `6.5` → `2.3`, or `6.2` → `7.5` → `2.3`, with groups `2.8`, `2.9`,
  `3.7` on the way), adds one new digit and one wall to the counter. That is how the counter grows from 45 to 105
  groups across this overflow.

So the machine is a counter of counters: each overflow re-runs the counter over the old tape, and each old digit
becomes a new digit of the new counter. A closed language has to describe three kinds of tape: the counter with
its left part, the counter during a pass (a converted suffix), and the excursion (the counter, its front, and the
converted old tape with its digit blocks).

## The group pass, proved in Lean (8 December 2026)

The digit rules above are one uniform rule on groups. Read the tape at every B-at-the-right moment in groups
p.q = (01)^p (11)^q, nearest the head first, the last group being the end e.0 = (01)^e. One pass:

- **carry:** the head, in state B, runs left over every group with p ≥ 1, q ≥ 2 and q mod 3 ≠ 1;
- **turn:** it stops at the first group p.q with p ≥ 2 and q mod 3 = 1. If q = 3k+1 ≥ 4 that group becomes
  (p+1).3 2.1^(k−1). If q = 1 (or the carry reached the blank left of the tape, which acts as p = 0) it merges
  with the first restored group 2.x on its right into (p+1).(x+2);
- **return:** every passed group p.q is restored as 2.(p+1) 2.1^(q/3−1) (q = 0 mod 3) or 2.p 2.1^(q/3)
  (q = 2 mod 3);
- **end:** 1.0 becomes 3.0; e.0 with e ≥ 2 becomes 2.(e−1) 1.0, or merges as above when the turn is next to it;
- **overflow:** the pass is undefined when the carry reaches a leftmost group 1.q with q = 1 mod 3.

Digits, walls, W runs, fuses and the left-end moves of the pass rules are all instances: W = 2.2 and b = 2.1 are
passed, a = 2.5 restores as 2.2 2.1 and so on. On the way left each passed group is written in another period
(`CvA`, `CvB` in `lean/Groups.lean`: (01)^p (010010)^k, with a 0 and a trailing 010 when q = 3k+2), which is the
converted tape that the overflow leaves behind.

- **Lean, kernel: `pass_sound`** (`lean/Pass.lean`): for every tape of groups and every end, if the function
  `pass` gives a result, the machine reaches it in a positive number of steps. It rests on 16 rule families
  (`lean/GroupsRaw.lean`, generated by `py/groups_lean.py` with the symbolic prover `bbtools.symtm`), each for all
  p, q and any tape around, and on list lemmas for whole runs of passed and restored groups.
- **Trusted: every pass follows it except the overflows.** `py/group_pass.py` (the Python twin of `pass`) checks
  every pass against `tools/c/tmrun`: 6,926 of the 6,930 passes up to 3·10^8 steps (52 seconds); the 4 others
  are the overflows at steps 113, 544, 1,511 and 87,826. For the sister
  1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC (the same table, read at D-at-the-right moments) 18,306 of the 18,312
  passes up to 2·10^9 follow it; the 6 others are the start and its overflows at steps 194, 527, 2,150, 6,217 and
  37,772,736. So the left part is not special: what the earlier notes called rebuilds are overflows, and the other
  left-end carries are ordinary turns.
- **Trusted: the overflow excursions in the same model.** During an excursion the groups sit on the converted old
  tape instead of the blank. `py/group_macro.py` applies the proved pass to the groups, and runs only the two
  remaining moves cell by cell with `bbtools.symtm` on a window of groups next to the old tape: the end move (from
  the return arrival to the next carry start) and the overflow pass. From step 80,568 it reproduces all 114
  B-at-the-right tapes up to 3·10^5 (through the overflow at 87,826), and from step 874,031,455 all 819 up to
  1.2·10^9 (through the overflow at 874,896,317 and its 234-million-step excursion) in 80 seconds. At the front of
  an excursion the old tape is `0101010001 (00101001)^k`; each end move adds one W and eats one `00101001`.

- **Lean, kernel: the steady front move** (`lean/Front.lean`). `core_sound`: the part of a pass that stays left of
  the groups (carry, turn, return) works whatever lies right of them. `front_W`: a return arrival in front of
  `0101010001 00101001` becomes the next carry start with one more W and one `00101001` fewer (35 steps, any tape
  around). `front_run`: so for j passes in a row on which `core` is defined, the front gains j copies of W and eats
  j blocks. In the excursion of step 874,896,317 this is 5,816 of the 5,869 front moves; the 53 others are the
  episodes where the front meets a converted old digit.

- **Lean, kernel: no halt between overflows** (`lean/Counter.lean`). Call a group tape good if every group has
  p ≥ 1 and q ≥ 1 and every group but the leftmost has p ≥ 2 (true of every tape so far). On a good tape the pass is
  always defined unless the carry reaches a leftmost 1.q with q mod 3 = 1, and its result is good again
  (`pass_total`); so from a good tape the machine runs pass after pass without halting until such an overflow
  (`no_halt_until_overflow`). A halt can therefore only come from an overflow or from the excursion after it.
- **The overflow itself is two short moves** (symbolic runs, not yet in Lean): at the blank left end, a leftmost
  1.(3i+4) with `001 R` on its right becomes 1.1 with `001 (010010)^(i+1) R` (30i+30 steps), and a leftmost 1.1
  becomes nothing with `001 00101 R` (7 steps), whatever R is. So after an overflow the head bounces at the blank
  and the excursion starts with `00101 (010010)^(i+1)` followed by the converted old groups.

What is still missing for a decision: Lean proofs of the front episodes (a finite list of moves, one per kind of old
digit met) and of the overflow pass, and then a closed set of group tapes. The pass
never halts by `pass_sound`, so a halt can only come from an end move or an overflow.

## The tape right of the groups during excursions (8 December 2026)

A carry can overflow again before the front of the previous excursion has eaten the old tape (in the screen below,
the second overflow comes while the first front is still at work in about one overflow in eight). Each overflow
then writes its own converted counter in front of whatever is right of the groups, so the old tape is a stack of
layers. The screen `py/old_tape_screen.py` (macro model of `py/group_macro.py`, 60 random group tapes, 2,000
passes each, 119,676 B-at-the-right moments, 324 overflows, 26 seconds) splits the old tape at every moment as

&nbsp;&nbsp;&nbsp;&nbsp;h · (rest of the newest layer) · F · (layer) · F · (layer) … · end,

where h is the front word now being worked on, each layer is the converted counter of one overflow (cut where the
front has reached) and each F is the front word that was current when the next overflow came (a frozen front).

- **Trusted: the split always exists, with few words.** It succeeds at every moment. The front words h are
  `""`, `01`, `0101010`, `0`, `0101`, `010101010` and `01010`; the frozen words F are `01`, `0101`,
  `0101010`, `010101010` and `0`. A frozen word is always followed by a layer or by the end, never by another
  frozen word.
- **Trusted: the old tape never contains `11` or `0000`.** The longest run of 0s inside it is 3. A halt needs the
  head in state D on `11`, so a halt inside the old tape is impossible while this holds.
- **Simulated, not a proof:** a symbolic explorer of the front moves (states = front word plus a finite automaton for
  the rest of the old tape, with memo points during long sweeps) closes for excursions without a nested overflow:
  no halt, no stuck move, every group the front pushes has p ≥ 2. With nested overflows its automaton for the
  layers is still too coarse and produces cases that never occur in runs; the notes for the next attempt treat the
  end `(01)^e` as its own token so that front words cannot absorb it.

A generic closed-language search with counting automata (windows plus run lengths mod 6 for periods 2, 3 and 6,
and a grammar of groups for the cells beyond the window) does not close either: the right side keeps growing and
admits halting tapes, because windows lose the link between the two sides of the head.

## The slot under the leftmost 1.4 (9 December 2026)

An overflow is a carry that runs through every group up to the leftmost group `1.4`. The group right after that
`1.4` (the *slot*) decides what follows. All results below come from the macro model of `py/group_macro.py`.

- **Simulated: with a slot other than 2.5 or 2.6, the excursion halts.** The excursion that follows the overflow
  overflows again while the remaining old tape starts with `0001`, the head meets `0000`, and the machine halts within
  2 to 3 passes. Example, checked on the plain machine: the tape 1.4 4.3 3.6 3.5 2.3 W1 3.5 W2 (farthest group first)
  halts after 975 steps.
- **Trusted (run to 3·10^9 steps, 22,619 B-at-the-right moments):** the slot is always 2.6 (10,928 moments) or
  2.5 (9,602). These groups pass the carry, so a carry that reaches the slot is always an overflow.
- **Simulated: the far end runs through one short chain.** After an overflow the far end of the new counter goes
  1.1, (empty), 1.2, 1.3 4.1, and then either 1.3 5.1 5.1, 1.3 5.1 6.2, 1.3 6.8 2.3, 1.4 2.6 2.1 or 1.3 5.2 2.1,
  1.3 5.2 3.5, 1.4 2.5 2.3. The branch is fixed by the old slot, so the slot alternates 2.5, 2.6, 2.5, … from one
  overflow to the next. Of 120 sampled excursions, all followed the chain. Over 15 pairs of consecutive overflows in
  `py/slot_chainrun.py` (22 random tapes, 30,000 passes each, 37 overflows, no halt), the slot alternated every time.
- **Simulated: far-window closure** (`py/slot_farwin.py`). The far groups change only through the proved pass. So
  a window of the K farthest groups evolves exactly, as long as the end step does not reach it, with any passing
  group as its outside neighbour. Starting from 109 windows sampled at excursion ends, the closure has 116 states
  (K = 4) and 5,161 states (K = 6). No state gets stuck, and every overflow it reaches has slot 2.5 or 2.6.
- **Lean (`lean/Slot.lean`, kernel):**
  - The pass writes only groups 2.q, P.q (the merged turning group) and (p+1).3 (`Rs_fst`, `MRs_fst`, `turnC_fst`; for example `core_never_42`).
  - A pass over a tape whose groups all pass rewrites the whole tape into groups 2.q and one leftmost 1.q (`full_carry`).
  - The pass is undefined exactly at an overflow (`overflow_none`).
  - A full carry over `… p.q 1.3` ends with `2.s 1.4`, where s = p + 1 if q ≡ 0 (mod 3) and s = p otherwise (`one_three_step`). This is the 1.3 → 1.4 step that fixes the next slot.
  - A carry that stops at a turning group leaves every farther group unchanged (`pass_keeps_far`).
- **The condition is about the deep body too.** Halting tapes with slot 2.6 exist:
  - One uses groups the run never shows: 2.6 4.3 4.2 W1 4.3 W2 4.2 W5 2.6 W11 4.2 W20 2.3 W42 3.5 W258 3.2 W343, then 1.4. It halts after 23,271 steps.
  - Others put 3.3 or 3.6 deep in the body, for example 2.6 4.3 W1 2.3 2.3 3.3 W4 3.6 W6 …. Seven such tapes halt after 39,255 to 41,685 steps.
  - All of these were checked on the plain machine.
- **The run never puts those groups deep in the body.** At 6 or more groups from the far end, the run to 3·10^9 steps shows only D = {2.1, 2.2, 2.3, 2.5, 3.4, 3.5, 3.7, 4.3}. 3.3, 3.6, 2.4 and 2.6 occur only in the left part.
- **Simulated: why D stays deep.**
  - D is closed under the proved pass acting inside the body: 12 rules, all outputs in D.
  - Near end: in every sampled excursion, the 3 nearest groups settle into D within 9 passes after the excursion ends. The sample covers every old near end of 3 passing D groups with old Y up to (01)^3, 2 random far parts each, 1,000 excursions. Groups outside D left during those passes are rewritten by an ordinary carry before the next overflow (69 tracked, none reached first by an overflow).
  - From the settled states, a closure of the 3 or 4 nearest groups plus Y (any carry beyond the window) pushes only groups of D into the body. It has 99 and 256 states.
  - Seeding that closure with every D window and any Y does push 3.3, 2.4 and 3.6, so the invariant depends on Y.
- **Lean (`lean/NearEnd.lean`, kernel apart from `Classical.byContradiction`): the near end keeps the deep body in D.**
  `R` lists 21 near windows: the end e and the 3 nearest groups. It is the closure of the real run's windows under the proved pass, with any deep carry beyond the window (`py/slot_leanwin.py`).
  `near_inv`: suppose the tape is a window of `R`, then groups of D, then any far part, and some group of the window or the D part does not pass, so the carry stops before the far part. Then after the pass the tape is again a window of `R`, then groups of D, then the same far part. In 1,000 sampled excursions the near window enters `R` within 11 passes after the excursion ends.
  The proof splits into three parts: `pass_window` (a carry that stops in the window), `pass_deep` (a carry that stops at a deep 2.1, 3.4 or 3.7, with D closed under `Rs`, `MRs _ 3` and the C-turns), and a `decide` check over `R` (`R_ok`).
  So in normal running the near end can never push 3.3, 3.6, 2.4 or 2.6 into the body. That leaves the excursions and the far part.
- **Lean (`lean/FarEnd.lean`, kernel apart from `Classical.byContradiction`): the whole tape between overflows.**
  - `RF` lists the 14 far parts of the run to 3·10^9 steps: the far end up to its last group outside D, which are the left-part shapes such as 1.4 2.6 3.5 3.6 or 1.3 5.2 3.5 2.3 2.1 3.3. They close under the proved pass with any passing D group next to them (`RF_ok`, by `decide`; `py/slot_farcanon.py`).
  - `far_step`: a carry that passes everything nearer leaves a far part in `RF` and only D groups before it.
  - `far_overflow`: if the pass is undefined there (an overflow), the slot under the leftmost 1.4 is 2.5 or 2.6.
  - `step_inv`: the tape "window of `R`, nonempty D part, far part of `RF`" stays so under every pass (the D part may become empty in principle; the run never shows it).
  - 22,600 of the 22,619 B-at-the-right moments of the run to 3·10^9 steps have this form. The other 19 are the first 1,133 steps, before the counter is long (`py/slot_invcheck.py`).
  - So, from any such tape, every overflow has slot 2.5 or 2.6.
  - **14 December: the D part may be empty.** When it is, the window sits right on the far part and the tape is one of the finitely many lists "window of `R`, far part of `RF`" (21 × 14). `emptyOK` / `R_empty_ok` (by `decide`) checks all of them, so `inv_step` keeps the invariant "window of `R`, any (possibly empty) D part, far part of `RF`" under every defined pass, and `inv_overflow` gives slot 2.5 or 2.6 at every overflow from it (a carry that stops at a group of the window or the D part always turns, `pass_some_of_stop`). `inv_iter`: from such a tape, any number of passes either stays in the invariant or reaches an overflow, from a tape of the invariant, with slot 2.5 or 2.6. Kernel apart from `Classical.choice` (via `near_inv`).
  - What is not yet proved: that the tape after an excursion has this form again (sampled). Together with `inv_iter`, that is the whole between-overflow half of the conjecture below; the excursions themselves remain.
- **Simulated: every excursion start with a deep body in D**, for the 4 left forms × all 125 three-group body prefixes. The far 4 groups settle by pass 15 and do not depend on the tail. They give 18 far windows, and the far-window closure from those has 78 states, all with slot 2.5 or 2.6.

Conjecture: from the real start, the machine halts iff some overflow has a slot other than 2.5 or 2.6, and it never does, because the deep body stays in D. A proof still needs three things:
- the excursion start and settling done exactly instead of sampled;
- the step from an excursion's end back into a window of `R` (sampled: within 9 passes);
- the excursion moves themselves (the token closure of the old tape).

## The excursion moves in Lean (14 December 2026)

An overflow excursion is the same counter, with the converted old tape right of the groups instead of the blank.
The pass core works for any tape there (`core_sound`), so what an excursion adds are the *end moves*, from a return
arrival (or an E-turn at the groups' right end) to the next carry start, and the overflow itself. These are now all
in Lean, and composed into one pass on extended frames.

- **The moves.** `py/excursion_moves.py` runs the macro model through the real excursion of step 874,896,317 and
  sampled overflow tapes, records for every end move the shortest stretch of tape it reads, and generalises each run
  of converted blocks `010010` into a repeat. 26 families cover them (`py/excursion_families.txt`), for example
  `L 10 C> 0010 010010 (010010)^k 1 R` ⟶ `L 1010101 (110101)^k 11 B> 0010 R` (the front meets a run of k+1 converted blocks and
  pushes the groups 4.1 and then k copies of 2.1 onto the near end). The steady front move `front_W` is family 1. With the two overflow moves
  (a leftmost 1.(3i+4) becomes 1.1 and leaves `(010010)^(i+1)`; a leftmost 1.1 vanishes and leaves `00101`) they are
  symbolic runs for every k and any surrounding tape (`lean/ExcursionRaw.lean`, generated by `py/excursion_lean.py`).
- **On groups and words** (`lean/ExcursionFam.lean`, generated by `py/excursion_fam_lean.py`; `lean/Excursion.lean`):
  each family is restated as a matcher on the old tape `y` (a word, then blank) with its soundness: the new groups
  are pushed onto the counter's near end, and `y` loses the prefix that was read.
- **Lean, kernel: `xpass_sound`** (`lean/XPass.lean`). An extended frame `⟨gs, y⟩` is the carry start
  `⟨GL gs 0^∞, U1 y 0^∞, B⟩`. `xpass` is one pass: the core, then the normal end of `Pass.lean` when `y = (01)^j`
  or else the first excursion family that matches; an E-turn at the groups' end; or the overflow, which converts the
  whole counter and puts it in front of `y` (nested overflows included). Whenever `xpass` gives a frame, the machine
  reaches it in a positive number of steps; `xIter_sound` chains passes; `toX_reach` enters from a B-right frame.
  Axioms: `propext`, `Quot.sound` only.
- **Trusted: `xpass` is the macro model.** `py/xpass.py` (the Python twin, reading the families from
  `ExcursionFam.lean`) agrees with `py/group_macro.py` on all 5,909 passes of the real excursion of step 874,896,317
  (from step 874,031,455 until the old tape is used up) and on about 350,000 passes of 150 sampled overflow tapes.
  It is undefined 7 times, always at one rare shape where the front reaches the blank end of an old tape that ends
  in a run of converted W's; that family is not added yet.

So the whole question is now a question about `xpass` on pairs (groups, word): from the real start, does `xIter`
stay defined forever? What remains for a non-halting proof is a closed set of extended frames, which has to describe
the converted old tape and the run lengths that decide whether an excursion leaves the far part in `RF` (9 December:
for random bodies it does not always).

## One table for this machine and three other holdouts (25 December 2026)

Every theorem from `lean/GroupsRaw.lean` to `lean/XPass.lean` is now stated for the table of seven states in
`lean/Union.lean` (namespace `U89727`): this machine's table, except that A1 leads to a new state G, which acts like F
on 0 and stops on 1. The table stops in two places, E1 and G1. Four holdouts follow it step for step until it stops
(`lean/Link.lean`, kernel):

| machine | start state of the table | halts where the table stops in |
|---|---|---|
| `1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA` | A | E |
| `1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---` (mirrored; its step 25 is step 11 of the table) | A | G |
| `1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC` | E | E |
| `1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RA---` | E | G |

At a stop exactly one machine of a pair halts and the other goes on (`stop_A`, `stop_E`). So for each pair: neither
machine halts exactly when the table never stops (`neither_halts_A`, `neither_halts_E`). This does not say that the two
halt together: after a stop, nothing is known about the one that goes on.

`lean/Start.lean` starts the counter from blank tape. After 2,158 steps from A, and 507 from E, the table is at an
extended frame (`reach_startA`, `reach_startE`), and if the pass can be repeated for ever from there, neither machine of
the pair halts (`never_halt_A`, `never_halt_E`). The pass here (`tpass`) first drops blank cells at the end of the old
tape. Without that, `xpass` does not know the move at pass 17,757 from A, where the old tape is `0101010`: that is
`010101` and a blank cell, and the ordinary end move applies.

`py/xpass_fast.cpp` runs the same pass compiled, with equal groups counted in runs. In 600,000,000 passes from each start
(about 1.8·10^18 and 2.2·10^18 steps, under a minute each) no unknown move came up. Overflows from A come at passes 113,
11,853 and 94,887,320, from E at 9, 35, 2,210 and 13,988,797. The step counts are estimates; at the overflow of pass
11,853 the estimate is 8.73·10^8 and a plain run gives 8.75·10^8.

What is left for a proof that neither machine of a pair halts: a set of extended frames that contains the start frame,
that the pass never leaves, and on which it is always defined. Between overflows this is done
(`no_halt_until_overflow`); the excursion after an overflow is the open part.

## Every end move by four token rules (26 December 2026)

The end move (from the return arrival, or an E-turn at the groups' end, to the next carry start) is one left-to-right
reading of the old tape `y`. The head keeps one open group `(10)^p (11)^q` (nearest first) on its left, in state D,
and reads `y` in tokens (`lean/Scan.lean`, kernel; each rule is a run of 2 to 16 steps for any tape around):

| token | what happens |
|---|---|
| `10` | q grows by 1 (`r10`) |
| `0100` | the open group is closed and `(10)^2` opens; if q = 0 it joins the open group instead (`r0100`) |
| `0010` | if q = 0, p grows by 2 (`r0010a`); else one `11` is taken back and `(10)^3` opens, joining when q = 1 (`r0010b`) |
| `0101`, or blank | the next carry start; an open group with q = 0 is a run of `10` that the carry crosses (`r0101`, `rblank`, `rcross`) |

`scan` is this reading on words and `scan_sound_aux` its proof. `spass` is `xpass` with these end moves instead of the
26 families, the normal end and `f12`; `spass_sound` proves it, and `never_halt_A'`, `never_halt_E'` give: if `spass` can
be repeated for ever from the start frame, neither machine of the pair halts. `scan` fails only on an old tape that
does not split into the tokens (for example `11`, `0110`, or `000` right after a token).

The family list was not complete. On random counter tapes (`py/xpass_fast.cpp` with a random-tape driver, 69,000
tapes, 240,000 overflows) `xpass` got stuck on about one tape in a hundred; `spass` never did, and none of those
tapes stopped in 10^8 steps of the plain table. `xpass_fast -tok` runs `spass`: 600,000,000 passes from each start, the
same frames as `xpass` on the first 20,000 passes, and the same as a Python copy of `scan` on the first 3,000
(`py/xpass_fast_check.py PROGRAM K -tok`).

What is left is that the old tape always splits into tokens. In the random runs the only overflows that could break
this are ones that come while the old tape starts with `000`, and none did. Searches for a closed set that keep 2 to 6
near groups and the front of the old tape did not close.

### The turns are always defined (27 December 2026)

`lean/Turns.lean` (kernel) removes the other way `spass` could fail. On a good group list (every group `q ≥ 1`, and
`p ≥ 2` except the leftmost, `Counter.Good`) the pass always has a turn or is an overflow, and the groups after the end
move are good again, whatever the old tape (`spass_total`; the groups `scan` closes keep the list good, `scan_good`).
Whether `scan` succeeds depends only on the bits (`scan_isSome_indep`), so `tokOk y` says whether the end move can read
`y`. `never_halt_A''` and `never_halt_E''` need only: every frame reached from the start frame has `tokOk y`.

Why that last statement is not a lemma about words alone. Write the old tape as `y = 0 z`. The converted counter is
whole tokens: `cvw g ++ 0` is `0 (10)^p (10 0100)^k` for `q = 3k` and `0 (10)^p (0100 10)^k 0100` for `q = 3k + 2`,
and `zrun m ++ 0 = 0 (10 0100)^m`. So the scan reads `z` in the tokens `10` and `0100`, a front move puts tokens
`(10)^p` in front, and the overflow at `1.q`, `q ≥ 4`, puts whole tokens in front of `z`. All of this keeps the old tape
split into tokens. The overflow at `1.1` does not: it comes right after the other one (the counter is then `1.1`
alone) and makes `z = 0101 0 X z_old` with `X` whole tokens, so after the `0101` the reading is one cell off. One cell
off, it reads `0 10 10` as `0101`, `0 10 0100` as `0100 10`, `0 0100` as `0010`, and stays one cell off; a second
stray `0` puts it back in step when a `10` follows it (`00 10` = `0010`). It fails only if a second overflow pair comes
while the reading is one cell off and the old tape goes on with `0100` (then `00 0100` starts `0001`). Whether that
can happen depends on how far the scans have read when the next overflow comes, which is the counter dynamics, not a
property of words. In the `-tok` runs the old tape was empty or `0101` at each overflow (passes 113 and 11,853 from
start A), so the question did not arise there.
After the overflow pair at pass 11,854 the old tape is 47,073 cells and the scans read it off at a steady 8 cells per
pass, so it is gone some 6,000 passes later, while the next overflow is millions of passes away. A proof along these
lines needs a lower bound on what a pass reads (which depends on the one-cell shift) and a lower bound on the passes
between overflows; neither is in the Lean files yet.

## Only the overflows are left (27 December 2026)

`lean/Close.lean` (kernel) proves that the token pass `spass` never gets stuck except possibly at an overflow. Two
properties of a frame are kept by every pass (`step_ok`):

- the groups are well formed (`GD`): every group has p ≥ 1 and q ≥ 1, and a group with p = 1 that a carry cannot pass
  stands last;
- the old tape reads as tokens after its first cell, which is 0 (`J`; `tk` is the token reading).

A return or an E-turn reads a token word without failing and leaves a token word behind (`scan_ok`); the groups it
makes are well formed (`core_GD`). With well-formed groups every other pass is an overflow (`Ovf`): the carry runs
through all groups to a last group `1.q`. The overflow writes words that read as tokens (`tk_cv0`, `tk_cv1`, `tk_z`)
in front of the old tape, and needs one thing from it: that it also reads as tokens from its first cell (`K`). So
(`never_halt_A_ovf`, `never_halt_E_ovf`) **the four machines never halt if, at every overflow, the old tape reads as
tokens from its first cell.**

The old tape never holds two 1s side by side (20,000 passes from each start), so the token reading can fail only at
`000` followed later by a 1. In 600 million passes from each start there are 14 overflows (`xpass_fast -tok`), and at
each the old tape is blank or `0101`: the counter has taken it all in by then. Why it is always used up before an
overflow is the question that is left.

## The counter's clock (27 December 2026)

**How long until the next carry leaves the counter is a formula of the group list** (`py/counter_time.py`, trusted).
Read the part of the group list next to the head that is made of digits a, b, c, d, fused digits f = `3.5`, walls
`2.3` and runs of W. Each digit is a small machine driven by the carries that reach it: without a wall below it, it
passes on the carries that find it in d or a, two of every four; with a wall below it, the run in between is a timer
that loses one copy at each b → c, the arrival that finds b with an empty timer fuses it, the next one unfuses it and
moves the wall up under the next digit, whose timer it becomes. So each digit's life, counted in its own arrivals, is
a few arithmetic stretches cut by fuse events, and its fuse events depend only on the digits below it. Build the
lives from the nearest digit up, then compose the inverses from the top down (the top digit has to pass one carry,
which takes so many arrivals, which the digit below has to pass, and so on): the result is the number of passes until
a carry first leaves the top.

- **4,000 of 4,000** random counters (up to 10 digits, runs of 0 to 6 copies, with and without walls and fused digits,
  under a top `1.4`) give exactly the number of passes the token pass `spass` takes to overflow
  (`counter_time.py check`, about 2 s, against `xpass_fast -frames`).
- On the runs from blank tape (`counter_time.py real`, about 12 s) it is **exact to the pass** for start A at passes
  20,000 to 90,000,000 (overflow at pass 94,887,320), and for start E at passes 13,000,000 and 13,988,790. At earlier
  passes of start E it is a lower bound: there the carry leaving the body is taken up by the left part (`2.4`, `3.3`,
  `3.6` and the like), which has to fill too before the overflow.

**The race against the old tape, measured** (`py/xpass_fast.cpp -chain`). After an overflow the front of the new counter reads the old tape at
one copy of W per pass, so using it up takes about half the previous epoch (the old counter's runs hold about one
copy of W per two passes): 66 passes after an epoch of 113, then 5,903 after 11,739, then 47,440,673 after
94,875,466 (start A; start E: 18, 1,095, 6,993,841). The next overflow comes vastly later (11,739, 94,875,466 and more
than 500 million passes). A finer test: at each pass of a digestion, cut the old tape where the pass has read it, run
the cut frame to its overflow, and compare with the pass at which the real run reads further. The cut frame never
overflows first, in every digestion the simulator reaches: the whole of the 5,903-pass and 47,440,673-pass
digestions of start A (5,892 and 47,440,660 links) and of the 1,095-pass and 6,993,841-pass digestions of start E
(1,086 and 6,993,823 links). The margin is smallest at the first link (twice the time) and, where it was measured
(`-chain` prints it), at least 8.5 times after the first three passes. The formula gives the same picture: 196 passes into the
5,903-pass digestion, the new counter already needs 92,560 passes to overflow. So a proof can go: (1) the formula is
a lower bound for the next overflow, for every body; (2) while the front reads the old tape the formula only grows
when it takes in an old digit and otherwise drops by one per pass; (3) after taking in each old digit it exceeds the
run before the next one. None of the three is proved yet; (1) needs the pass rules of 7 December for all run lengths,
(3) needs a bound on the old runs, which grow by at most about one copy per cycle of the digit above them.

### The clock in Lean (27 December 2026)

`lean/Clock.lean` (kernel) proves the first of the three steps, in two forms. Tokens: runs of W, walls `2.3`, the
digits a, b, c, d, fused digits `3.5`, and `ca = 3.7` (what `d W0 b` becomes: a c with an a below it). `tc` / `atc`
is the pass on tokens, and `core_tc` / `core_atc` prove it is exactly what the group pass does to the tokens followed
by any groups `top`; with the end (old tape blank or `0101`, alternating) it is exactly `spass` (`spass_sstep`,
`spass_asstep`).

- **Without walls the clock is exact**: `clock` composes the explicit inverses of the digits, every pass lowers it by
  exactly one (`clock_sstep`), and from a body with clock T the next T - 1 passes stay inside the body
  (`run_clock`).
- **With walls, a potential**: a digit that may fuse at any b-arrival never passes on more carries in m arrivals than
  a plain digit does in m + 1. Following that plain digit as a ghost gives ten digit kinds, closed under arrivals
  whether or not the digit fuses; the potential `Φ` composes their ghost inverses (and at least the carries asked
  for). Every pass lowers `Φ` by at most one (`pot_asstep`), so from a body with potential Φ the next Φ - 1 passes stay
  inside the body (`run_pot`). With the better kind for each digit it is within 0.3% of the exact clock on start A
  (94,653,835 against 94,867,321 at pass 20,000) and 15 to 40% below it on start E (`counter_time.py real` prints
  both).

Left for step 1: the left part above the body (`2.4`, `3.3`, `3.6`, `2.6`, `1.4`), which here is simply `top`. Steps 2
and 3 are about the epoch start, where the end reads a long old tape instead of blank or `0101`.

### Reading the old tape in Lean (27 December 2026)

After an overflow the end of the tape holds the old counter, one block per old token (an old W is `01010010`), and
the next epoch reads it from its far end, one old W per pass and one old digit per short episode. Part 3 of
`lean/Clock.lean` proves the two moves that make up almost all of this reading:

- **Runs of old W** (`run_dig`): once the end sits at `0101010` and the old tape is read from the middle of a W
  block, each pass reads eight cells and pushes one W (or a c, after an E-turn), so the body runs under the same
  potential as before: while n old W's remain, a body with potential Φ ≥ k + 1 (k ≤ n) runs k passes inside itself.
- **Old digits** (`ep_a`, `ep_d`, `ep_w`): an old a, d or wall followed by six old W's is read in one fixed episode of
  7, 8 or 7 passes. The end makes a short run of front groups (for an old a: `5.1`, `6.1`, `7.4`, `8.3`, `2.9`) and
  leaves new tokens (W W W b b w W for an old a, W W W b b W w for an old d, W W W b w w for an old wall) on top of the
  body, which takes 4, 5 or 4 carries meanwhile. New tokens never lower the potential (`Φ_append_ge`), so an episode
  costs at most one unit of potential per carry (`ep_a_pot`, `ep_d_pot`, `ep_w_pot`). The body is any token list; the
  only assumption is that each carry stops inside it.

In the simulated digestions (start A epochs 2 to 4, start E epochs 2 to 4, the fourth ones for 30,000 passes) these
three episodes read every old digit after about pass 60, except one old d followed by an old wall only four W's later
(start E, fourth epoch, pass 64). What is not covered yet: the first 50 to 60 passes of each epoch, where the end reads
the densely packed far end of the old counter (its walls and fused digits; this part grows from one epoch to the
next), and step 3, the race showing that the potential outlasts the old tape.

### The far end in later epochs (27 December 2026)

The deep set D and the 14 far shapes of `RF` were read off the run to 3·10^9 steps, which ends early in start A's
third epoch. Later the far end of the counter changes: followed carry by carry (the far part behind a run of W's,
blank old tape), the far ends of start A's fourth epoch and start E's third pass through about 120 shapes, digesting
their inner groups (`3.2`, `4.8`, `6.8`) like a smaller epoch start, and overflow with `3.3` deep in the counter; the
real start E run already has such a `3.3` at its third overflow. Runs on through these overflows (3,000,000 passes)
do not halt.

`lean/FarEnd2.lean` (kernel) repeats the invariant with the deep set `Dset2` = D + `3.3`, `2.4`, `3.6` (`3.3` forces
the other two: `Rs 3.3 = 2.4`, `MRs 3.3 3 = 3.6`) and 14 short far shapes `RF2` of at most three groups, the closure of
the far parts of `RF`, of those seen at later overflows and of those with which the tail invariant below ends
(`py/slot_farD.py 3 py/slot_farD2_seeds.txt --with33`, kept in `py/slot_RF2.txt`; a first version had 18 shapes of up to
six groups). Since 2.4,
3.3 and 3.6 also begin far shapes, the checks ask for some split of the tape into deep groups and a far shape
(`splitOK`) instead of skipping deep groups. The near windows `R` are unchanged, a deep `2.4` is a new C-turn
(`pass_deep2`), and as before: `inv_step2` keeps the invariant pass after pass, `inv_overflow2` gives slot 2.5 or 2.6
at every overflow from it, `inv_iter2` chains them. The four far ends followed carry by carry enter this invariant
(start A's fourth epoch after 5,224 of its 7,272 carries, checked with the first version) and stay in it until they
overflow. Not shown: that the
real run's excursions lead back into it.

### Far ends with a repeated tail (27 December 2026)

Before the far end of a later epoch settles into `lean/FarEnd2.lean`'s invariant it has the form `S (3.2 2.1)^k E`
(nearest first), with `E` = `5.2 1.3` or `6.8 1.3`: the epoch start writes one unit `3.2 2.1` per old wall or digit it
reads (see the next section), and the carries of the epoch eat them one at a time. `lean/FarTail.lean` (kernel) has the
two moves: a pass that turns before the tail carries the tail along unchanged (`pass_append`), and a pass over an `S`
that passes completely merges the first unit into `3.5` (`pass_eat`). `lean/TailInv.lean` (kernel) builds on them an
invariant for every `k` at once: window of `R`, deep part in `Dset2`, then one of 6 tail states `(S, E)` of `RT` and
the tail. `RT_ok` and `R_empty_okT` check by computation that every pass leads again to a tail state or, once no unit
is left, into `FarEnd2`'s invariant (`step_tail`), and that every overflow from it has slot 2.5 or 2.6
(`overflow_tail`); `tail_iter` chains passes through both invariants. `py/slot_tail.py` (seeds
`py/slot_tail_seeds.txt`, the far ends of start A's fourth and start E's third and fourth epoch starts) computes `RT`
and the far parts with which it ends. In all six predicted later epochs of the Python runs below (three after start A's
overflow at 11,853, three after start E's at 2,210), checked at every pass, the far end is in one of the two invariants
from pass 109 at the latest until the overflow. Not shown: that the real run reaches these invariants after each epoch
start.

### The far invariant while the old tape is read (27 December 2026)

The two invariants above are stated for passes on a blank tape. Two links to the real run were missing: that the
group list reaches them after an epoch start, and that the passes of an epoch, which read the old tape, keep them.

*Entry, for the four known later epoch starts.* `fitXF` checks that a group list is, after at most 3 nearest groups,
a deep part in `Dset2` followed by a far part of the tail invariant or of `RF2` (`fitXF_spec`). With `tIter_window`,
`ep_fit` in `lean/TailInv.lean` (kernel) proves this for the real frames of start A after the overflows at passes
11,853 and 94,887,320 (after 66 and 32 passes, from the first 75 and 42 old top groups) and of start E after 2,210 and
13,988,797 (after 38 and 20 passes, from 45 and 30 groups), whatever lies deeper in the old tape.

*Step, given the groups read.* `lean/OldTape.lean` (kernel) proves `xf_step`: when the groups are a nonempty deep part
in `Dset2` and a far part of either invariant, a pass over the old tape (`spass`) either overflows at the far end
(the deep part passes the carry and only `1.q` is left behind the far part's passing groups) or gives the groups it
read from the old tape (`ReadNew`: `scan 2 0` after a C-turn, `scan 3 2` after an E-turn at a deep `2.1`) in front of
again a deep part in `Dset2` and a far part of either invariant. `core_pass1` identifies the carry with the blank-tape
pass from end 1, so `tail_far_step` and `far_step2` apply unchanged; `core_far` covers turns inside the deep part.

*What is left.* The step needs the groups read to lie in `Dset2`. In the runs they do after the epoch start: in the
known epochs A after 11,853 and E after 2,210 (23,336 and 54,644 passes on a tape cut after 300 W's), every pass from
pass 63 (A) and 44 (E) on reads one `2.2` or nothing; the reads outside `Dset2` (such as `4.1`, `3.1`, `6.4`) all
fall in the epoch start. But reading alone does not ensure it: in a closure over all reading phases with both scan
types and an old tape of W's only, one combination reads `3.2` and one reads an unbounded run of W's. So a proof
has to tie the pass type (C or E, set by the deep part) to the reading phase, as the clock episodes of
`lean/Clock.lean` do for a body of tokens.

### The pass type tied to the reading position (27 December 2026)

The step above needs the groups read from the old tape to lie in `Dset2`, and in the runs some reads do not (`4.1`,
`5.1`, `6.4`, `7.4`); a `p.1` group in front then makes the next pass an E-pass, which reads differently. Reading alone
cannot be bounded: one reading position with the wrong pass type reads `3.2`, another an unbounded run of W's. The
fix is to follow the near groups and the reading position together.

`py/old_read.py` builds the closure. A state is the near groups (the nearest one and every group up to the last one
outside `Dset2`), the old-tape bits not yet aligned with a group, and the state of the old tape still to be read. The
old tape is described by a language: converted groups of `Dset2`, digits at least 4 W's apart except in five clusters
of walls (`3.4 2.3`, `2.3 2.3`, `2.3 2.3 W 3.4`, `2.3 2.3 W 2.1`, `2.3 W^3 2.3 2.3 W 2.1`), then blank cells. Every
pass type the near groups allow is scanned for every way the old tape can go on. The closure has 221 states. In the
four known epochs (start A after 11,853 and 94,887,319, start E after 2,210 and 13,988,797) every pass over the first
20,000 old groups is in one of these states, from the epoch-start fit on (from pass 27 for the last one). The deep part
behind the near groups never has fewer than 10 groups there, and beyond the epoch start the real old tapes are in
the language (the five clusters are the only close digits).

`lean/OldRead.lean` (kernel) proves the step: `scanL_sound` (a scan over every continuation of the old tape covers the
real one), `spass_window` (every pass over near groups, a deep part and a far part is one of the listed outcomes, or
overflows at the far end), `RS_ok` (the 221 states are closed; 12 s) and `rs_step` (a frame in a state with a nonempty
deep part goes by one pass to a frame in a state, or overflows). `ep_entry` proves that the four known epoch starts enter a state with a nonempty deep part (after 66, 32,
38 and 27 passes) for every old tape beyond their windows that is in the language. Still open: that the deep part
stays nonempty, and that later old tapes are in the language.

### Neighbouring digits never come closer (27 December 2026)

For the next epoch's old tape to keep its digits 4 W's apart away from the start window, close digits must not form
in the body. `lean/Clock.lean` (part 4, `bv_atc`, `bv_asstep`) proves this for every digit except walls. Count both
runs `W` and walls `w` as cells, and treat a `ca` as an a and a c at gap -1. A passing a leaves a W behind it and a
passing f leaves a wall behind it, while a stopping b eats the cell just nearer to it. With a bonus of one while
the nearer digit is an a and the farther one is a c or f, every pair value `gap + bonus` is at least what it was,
pass after pass. So a gap never falls more than one cell below any earlier value.

The real epochs agree. With walls left out, the smallest gap in the middle of the body (more than 60 groups from the
far end and 40 from the near end) is at least 11 at every checkpoint from 2,000 to 10 million passes into the
epochs of both starts. Every close pair in the middle involves a wall `2.3`. Walls move outward through the digits
(`w b → f`, then `f → b w`), and the lemma counts them as cells. The open parts are a separation rate for pairs born
close at the near end, and a bound on how close walls come at overflow.

### How fast neighbouring digits separate (27 December 2026)

`lean/Clock.lean` part 5 (`hv_atc`, `hb_asstep`) gives the rate. Count only the W's between two neighbouring digits
and give the pair the value `8 * gap + ph`, with a table `ph` (0 to 14) of the two digits' states, found by
`py/pair_phase.py`. Every carry that reaches the nearer digit raises the value by at least one, so the gap grows by
one W per eight such carries. The exception is a b that stops the carry by eating a wall: its two pairs may lose
up to 3 each. Each wall passes each digit only once, moving outward. Digits are born close at the near end, and a pair is 4 W's apart once its nearer
digit has received about 40 carries, minus 4 for each wall that has crossed it.

Walls at overflow, measured just before the four known overflows: every pair closer than 4 W's lies within the
first 13, 21, 56 and 50 groups from the far end (E 2,209 and 13,988,796; A 11,852 and 94,887,318). Those epochs have
1,086 to 47 million groups. The close pairs there are mostly walls `2.3` and `3.5` digits, the digits that got the
fewest carries, and the reader closure already checks them. What is left is to turn "a pair outside the first few
dozen far groups has had at least 40 carries" into a count that the clock bounds.

### Carries that reach each digit (27 December 2026)

The clock supplies the carry count. Take the part of the body from a digit X out to the top. Every carry that
reaches X lowers that part's potential `Φ` by at most one (`pot_atc`). A carry leaves the top only once `Φ ≤ 1`
(`pot_exit`). So at least `Φ(part from X, 1) - 1` more carries reach X before the next overflow. Add the pair rate
of part 5 and you get a bound on each pair's value at overflow: its value now, plus those carries, minus 4 for
each wall that can still cross X or be eaten by its neighbour. A bound of 46 or more means a gap of at least 4 W's.
`py/pair_cert.py` evaluates this on the real body, using the better ghost bit for each digit.

Only the first few digits from the far end ever fail the bound. Checks:
- E, from passes 22,210 to 1,002,210: the first 6 digits fail (at most 21 tokens from the far end), out of 19 or 20.
- A, from passes 31,853 to 1,011,853: the first 6 digits fail, out of 27.
- The next epochs, until their reading of the old tape ends:
  - E, 14,008,797 to 25,000,000: the first 7 fail (tokens up to 63), out of 28 to 44.
  - A, 94,907,319 to 142,000,000: the first 8 fail (tokens up to 57), out of 32 to 54.

The failing pairs stay the same across each epoch, and they are exactly the far region that the next start window
reads. The bound is now a Lean theorem (`lean/Clock.lean` part 6, `cv_atc`, `cb_asstep`). Take a pair's value
`8 * gap + ph`, plus the potential of the body from the pair's farther digit out to the top. That sum never falls
under a pass, except by at most 4 for the two pairs of a b that stops the carry by eating a wall. The potential is
1 by the time a carry can leave the top (`pot_exit`). `py/pair_cert.py` uses the farther digit's potential, as
the theorem does. With it, the failing pairs are the first 7 to 9 digits from the far end, up to token 116.

Walls are still open. The old-tape rule needs walls 4 W's from digits too, and the lemmas count walls as cells.
At the two later overflows, every wall more than 120 tokens from the far end is at least 8 W's from the next digit
on either side (`py/wall_gaps.py`). Two examples:
- E 13,988,796: 16 to the farther digit, 90 to the nearer.
- A 94,887,318: 8 at the closest.

A wall moves outward one gap at a time. It closes on the farther digit by one W for each stop that digit makes, and
it jumps over that digit when they meet (`w b → f`, then `f → b w`). Right after a jump it sits next to the digit
it jumped. So a proof has to rule out a jump within the last few carries to reach that digit before overflow.

### Two exact laws of the counter, walls included (27 December 2026)

`lean/Value.lean` (kernel) has two quantities that every pass changes by a fixed amount, whatever the walls do.

- **The value.** Read the digits as a number, nearest digit lowest, with a = 0, b = 1, c = 0, d = -1, f = 0. Every pass
  lowers it by exactly 1 (`val_atc`, `val_asstep`). A carry can leave the top only when the value is at most
  2^(digits), and it leaves before the value would fall below 1. So the passes left lie between `value - 2^digits` and
  `value - 1` (`run_val`, `run_val_le`). The potential `Φ` gives a sharper lower bound, the upper bound is new.
- **The cells.** Count every token as one cell, except b. A pass keeps this number, and only the end adds to it, one
  cell per W written (`cells_atc`, `cells_asstep`).

For the part of the body beyond any digit, cells plus value never increases (`sv_atc`, `sv_asstep`, `laws_iter`): a
carry that enters it takes 1 off the value and brings at most one cell. So **every run of W, and every wall's
distance, is bounded from above** by that sum at the time the digit was written (`sv_run`).

### Whole epochs in seconds, and what the later old tapes look like (27 December 2026)

`py/epoch_jump.py` (trusted) does the token pass in jumps, up to the next fused digit or the next carry that leaves the
tokens. It gives the same group lists as `xpass_fast` at the overflows at passes 13,988,797 (start E) and 94,887,320
(start A), and the same overflow times on 1,500 random counters. It carries start E through its overflow near pass
2^333 (about 2 minutes) and start A through the one near 2^161 (about 10 s). **Every overflow finds the old tape used up,
and neither start halts before those passes.**

These runs show that **the old-tape rule of `lean/OldRead.lean` fails in later epochs.** The rule wants walls 4 W's
apart except in five clusters. But each epoch turns an old cluster of k adjacent walls into one of k + 1. Start E
has three adjacent walls 54 tokens (not counting W's) from the far end at its overflow near pass 2^128.5, about 989 W's
deep, and start A has them 75 tokens deep near 2^161. No finite list of clusters will do, so following each wall to
show that it stays away from the digits cannot close the proof.

### A race certificate that does not ask where the walls are (27 December 2026)

What a proof needs is only that the old tape is used up before the next overflow (`lean/Close.lean`). `py/race_cert.py`
(trusted) tests that directly, with two ingredients, both now proved in Lean:

- **A potential for every group list**, not only counter tokens: each group is a map x to 2^D x + B, composed from the
  far end. A pass lowers x by at most 1, and an overflow needs x <= 0. The table B solves the inequalities for the
  ways a group can pass or turn a carry. `lean/GroupPot.lean` (kernel) proves this for all lists of groups `p.q` with
  2 <= p <= 9 and 1 <= q <= 12 in front of a far group `1.q` (`pot_core`, `pot_ovf`, `no_ovf`), and that groups read
  from the old tape never bring a potential of at least 1 down (`pot_read`, `spass_pot`).
- **The requirement of the unread old tape**: the least x that lasts until the tape is used up, taking the worst case
  wherever the front group is not known. The reading position, the leftover 01's and the front group take only 12
  combinations at the reading ends, in a scan of 3,000 old tapes with walls and digits placed at random (script not in
  the repository).

If x is at least the requirement once, the epoch uses up its old tape. **In all nine epochs tried (start A's from pass
113 to its overflow near 2^161, start E's from pass 35 to its overflow near 2^333) this holds from the first pass on**:
x = 2 with requirement 2. On 1,200 random old tapes the certificate held 653 times, and the tape was used up each time.

**The certificate is proved** (`lean/ReadCert.lean`, kernel). `cert n fr y v` reads the old tape y for at most n passes and
knows only a lower bound v of the potential and whether the front group is `p.1`. If it holds at one pass of an epoch,
the old tape is used up at the next overflow, for any groups in a finite set that every pass keeps (`cert_run`,
`core_gc`). So none of the four machines halts if in every epoch the certificate holds at some pass (`never_halt_A_cert`,
`never_halt_E_cert`), with no condition on walls, clusters or distances. The kernel checks the certificate itself for the
new old tapes of start E at pass 35 and start A at pass 113 (`known_ep`); for the later epochs the check is the script's.

What is left for a proof: that every real old tape meets the requirement. This is the hard part. It does not follow
from the certificate of the epoch before: in a separate test of about 24,000 random old tapes (script not in the repository), 3 to 7% of those that pass led to one
that does not. The dangerous case is several `3.3` near the far end with few walls around them, before a long run of
W: they let the run grow, but reading them writes no new digit. The run bound of `lean/Value.lean` limits those runs.

### Reading any old tape at least keeps the digits (27 December 2026)

`py/read_graph.py` (trusted; the bounds are exact for its graph, not proved in Lean) looks at every possible old tape at
once: any row of the tokens W w a d f P F. What a pass reads depends only on the leftover 01's, the rest of a half-read
token and the front group, which take 73 values from the start of an epoch. A bound on what is written against what is
used up is then a question about cycles of this graph:

- For every old tape, the digits written are at least the digits read minus 2.
- With at least one W after every digit, they are at least twice the digits read minus 4, wherever the walls are.
- A `3.3` writes no digit, although it doubles the runs behind it. This is the only way to lose the race.

So where the digits stand apart the potential grows like 4^k and the runs like 2^k in the number k of digits read. In seven
known epochs (three from start A, four from start E; script not in the repository) the potential was more than 16 times
the run at every run of W's read in the steady way, and this ratio grows with depth.
Later epochs look different, see the next section.

The first tokens settle by themselves. Random old tapes were followed for 12 epochs, cut to 16 tokens each time
(`read_graph.py orbits 50`). Of 1,862 starts, 1,039 did not use up a tape within the first three epochs. Of the 823
others none failed later, and their words begin with `1.4 a w f` or `1.4 2.6` and two digits.

A plan for the open part, made before the later epochs were looked at, with the invariant to carry from one overflow word to the next: (1) the bounds above in Lean;
(2) each run of W's is at most C times 2 to the number of digits and `3.3` before it (`lean/Value.lean` has this for
counters without `3.3`); (3) the `3.3` before any place are outnumbered by the digits, up to a constant; (4) digits
beyond the first few are at least one W apart (`lean/Clock.lean`, part 4, bounds these gaps); (5) a finite check of the
first tokens. Step 5 has the least room: the potential there is only about twice what is needed.

### Later epochs, followed with shortened tapes (27 December 2026)

The nine epochs above are the easy ones. `race_cert.py late S T N` (trusted) follows N epochs of a real start and keeps
only the first T tokens of each overflow word, with the run after them. The cut tapes are not the real ones, so this is a
hint, not a check of the real run. The old tape was used up in every epoch tried. The certificate was tried at passes 1 to
60 of each epoch:

| start | tokens kept | epochs | epochs without a certificate | the same up to the cut |
| --- | --- | --- | --- | --- |
| E | 60 | 20 | 12, 13, 14, 17 to 20 | none |
| E | 100 | 28 | 13, 19 to 28 | none |
| E | 160 | 20 | 17, 20 | none |
| A | 60 | 28 | 25 | none |
| A | 100 | 28 | 18 to 28 | none |
| A | 160 | 20 | 19, 20 | none |

- **The failures come from the cut.** The last run of a cut word keeps growing, because the tokens that would break it up
  are missing (139,657 W's after a stretch of runs below 70). With that run shortened to one W the certificate holds in
  every epoch of the table, so the old tape is read safely as far as it was kept.
- At the first passes alone it fails more often: for start E at the first pass after overflow 9, whatever the length kept.
  So the Lean statement asks for the certificate at any one pass of the epoch, not at the first.
- Whether the uncut tapes ever fail is not known, but nothing here points to it.
- The later words settle to a fixed head, `1.4 a w f w w f w^4 f ...` or `1.4 2.6 f f w^4 f w^8 f ...`. Behind it comes a stretch
  of walls and `3.3` with hardly any digit, and it moves outward slowly. So digits do not stay one W apart, and the
  `3.3` are not rare. This is where the race is close, and the plan above does not cover it.

The certificate is one-sided: a failure does not mean an early overflow.

A sharper potential was tried too. It counts a `3.3` as a doubling once a digit and a wall lie beyond it, and it passed 550,000
random single passes (script not in the repository). It held and failed in the same epochs wherever both were compared, so it is not needed so far.

### Every old tape grows by about one per cluster (27 December 2026)

`lean/Grow.lean` (kernel) proves a growth law for the reading of any row of the tokens W a d w f 2.6 P F, with nothing
assumed about it. The size of a group list is its number of digits, plus one for each group that holds a `3.3`, because a
`3.3` doubles what the groups can count. A cluster is a stretch of other tokens between two W's.

- No pass lowers the size (`cap_core`).
- When the old tape has been read, the size of the groups is at least the size of the old tape, plus the number of clusters
  that ended, minus 2 for each cluster ending in P or F, minus 1 for each a or d inside a cluster, minus 2 (`epoch_grow`).

The first cost is real: a `3.3` between two W's comes back as two walls. The second is not needed (next section). With words cut to 100 tokens,
both real starts have no cluster of the first kind from epoch 6 to 28, and no a or d inside a cluster. Random tapes settle
the same way after about eight epochs. But one tape without them can lead to one that has one or two, so this is not a rule
that holds from each tape to the next. `read_graph.py size` compares the law with random old tapes.

### Digits are never lost, and every run of W's is bounded by the size beyond it (27 December 2026)

Four laws, in the kernel, for any old tape of the usual tokens and for every pass up to the next overflow, that frame included.
The reading now also covers the very end of the old tape: tokens, then `0101`'s, then blank (`Runs.ck`, `ck_scan`).

- **Runs** (`lean/Runs.lean`, `run_bound`). `up` is an upper potential: every pass lowers it by at least one (`up_core`), and it
  is at most 4 times 2 to the size (`up_le`). A run of W's gets one longer only when a carry has gone through everything beyond
  it. So a run of `r` W's with the groups `L` beyond it has `r + up L + 2 <= 5 * 2^(size L + n + 1)`, where `n` counts the a's
  and d's inside clusters of the old tape. In random tapes the longest run is 0.88 times 2 to the size beyond it.
- **Digits** (`lean/Laws.lean`, `digits_grow`). Once the old tape is read there are as many digits as before, plus one for every
  cluster that does not end in `3.3`. Nothing is subtracted.
- **Size** (`size_grow`). It grows by one for every such cluster, and falls by one only for a cluster that ends in `3.3` and for
  an a or d right after a `3.3`; the constant is -2. This is sharper than `epoch_grow`.
- **`3.3`'s** (`threes_few`). There are at most as many as before, less those that end a cluster, plus one for every token with
  at most one W between it and the token before, plus 2.

So of the two costly patterns one is harmless, and the other costs a `3.3` but never a digit. The clusters ending in `3.3` are
not rare after every tape: a made-up crowded tape gave a word with about 20 of them near the far end. The real starts have at
most one in each word up to epoch 16 (words cut to 60 or 100 tokens), because their `3.3`'s stand right before a `2.3`
(`P w^k`), and such a pair is kept.
`read_graph.py laws` compares all four laws with random old tapes.

What is still missing for a proof: (1) the potential of the certificate from below, in digits and `3.3`'s; (2) that beyond
every long run of a real tape the clusters outnumber the `3.3`'s that are lost, which needs a bound on how often a digit stops
within one W of a wall; (3) the far end, where the clusters are few and the constants count. Part (3) gets larger with every
epoch: the walls near the far end close up, and by epoch 20 the first 100 tokens form only 2 or 3 clusters. There the
growth law gives almost nothing. The next section describes that stretch exactly.

### The code of the tape: one round is a letter-by-letter rule (27 December 2026)

`lean/Code.lean` (kernel). Write every group `p.q` other than `p.1` as one letter, `p + q - 1` mod 3: W, w (`2.3`) or P (`3.3`). A
group `p.1` is no letter, but adds `p + 1` to the next letter towards the head, so `2.1` does nothing. A digit alone (`2.5`, `4.3`,
`3.4`) then looks like a W, and a digit in a wall like the wall.

- A pass whose carry turns inside the groups does not change this code (`core_code`).
- One round turns any old tape `T` of the usual tokens into `tau T`: when `T` is used up, the code of the groups begins with `tau T`,
  up to the next overflow (`code_epoch`). `tau` reads `T` one token at a time and has six states, a next letter `r` and a flag.
  With the flag set, a W or a raises `r`; otherwise it writes the letter below `r` and leaves w. Any other token writes `r` and
  leaves its own letter. The flag is off only after a W and after a `3.3`.

So the next tape is known without following a carry, up to the places of its digits. On a stretch without digits, `tau` is simple
(`tau_stretch`, `touch`): every cluster gains one w in front, every gap loses two W's, a gap of two closes, and a gap of one W
becomes a P. This is what both real starts do near the far end. Start A, rounds 16 to 18: `P w^9 [11] w^8 P w^12`,
`P w^9 [9] w^9 P w^12`, `P w^9 [7] w^10 P w^12`. `py/tape_code.py` compares `tau` with 16 full rounds of both real starts
(37,000 letters) and with random old tapes, without a difference.

**What the code leaves open** is where the digits are. In 18 rounds of both starts, a digit stands at 0.014 to 1.5 times 2 to the
size beyond it, counted in letters. The upper bound is proved in a similar form for runs (`run_bound`), the lower one is only
measured. Now and then a digit does stop inside the far stretch (start A, round 18: `P w^5 f w^6`). The code does not notice, but
the next round then adds a cluster there. A proved lower bound, together with `tau`, would give the lengths and the size of every round, and so the race between reading the tape and the next overflow.

### How many carries the groups can still take, from below (27 December 2026)

The race of a round is between reading the old tape and the next overflow. `up` bounds from above how many carries the groups can
still take. The old bound from below, `GroupPot.pot`, loses half at every `3.3`, and the far stretch is full of them. Two new
bounds lose nothing there (kernel, for any groups of the closed set):

- **`lo`** (`lean/Lower.lean`). A group of size `c` maps the bound `x` of the groups beyond it to `2^c x + b`, with one constant `b` for
  each of the 84 groups, found by a linear program. A pass lowers `lo` by at most one (`lo_core`), and at an overflow it is at most 0
  (`lo_ovf`). If the groups at the far end can take 5 carries, those in front of them, whatever they are, can take 2 to their
  size (`lo_big`). `up` and `lo` differ by at most a constant times 2 to the size (`gap`). On real tapes `lo` itself is just below 0:
  its constants cost too much in the few groups at the far end.
- **The far end by table** (`lean/FarCert.lean`). 598 far ends of up to 7 groups, each with its own number of carries. In front of
  them the constants of `lo` apply. Again a pass lowers the bound by at most one (`low_core`), and it is at most 0 at an overflow
  (`low_ovf`).

Over 13 rounds of both real starts (words cut to 60 runs of groups) the second bound stays above 0.27 times 2 to the size from round
4 on, and does not shrink from round to round. In rounds 1 to 3 it is smaller, and in round 2 of start A it dips to -0.015.
On the made-up tape `a w f w w f w^4 f w^8 f` it still says 94 when the old tape is used up at pass 25, reaches 0 near pass 150, and
the overflow comes at pass 220.

With it comes a sharper certificate that the old tape is used up in time (`cert`, `cert_el`, `elB_sound`). It feeds
`never_halt_A_cert` and `never_halt_E_cert`, which ask for a certificate at one pass of each epoch, of either kind. Both were evaluated
in Lean at 14 passes of ten rounds of each start, with words cut to 40 runs of groups and runs to 60. For start E after nine rounds
the new one holds and the old one fails; on the word of start A after one round it is the other way round, so both are kept. `py/far_table.py` finds the constants and the table again and compares them with the Lean files.

What reading costs, measured with full rounds behind a fixed far end:

| in the old tape | what is left for the next overflow |
| --- | --- |
| a w | nothing lost, however many |
| a W in a long gap | one carry |
| the end of a cluster | doubled |
| the end of a cluster that ends in `3.3` | not doubled |

So long walls are harmless, and the far stretch, which closes up into one wall, costs nothing. A gap costs at most about 2 to the
size beyond it, and every cluster in between halves that cost against what is left. Only clusters ending in `3.3` work
against this. `tau` writes none on a tape without a, d and F (all words of up to 6 such tokens tried), so it takes one of these
three digits near the end of a cluster. The next section proves
the costs, and bounds how often that happens. A lower bound for the places
of the digits themselves is not proved either; only the upper one is.

### The cost of reading, token by token, and the clusters that end in `3.3` (27 December 2026)

Both are in the kernel, for every old tape of the usual tokens.

**The cost** (`lean/Cost.lean`). The margin `X` is a lower bound for the carries that are left, in units fixed by a table. A token `t` turns it
into `2^sl X - co`, where `sl` and `co` depend on `t` and on what stands before it (`sl`, `coT`; four classes). While `X` stays at least 4, the
old tape is used up before the next overflow (`in_el`). At the end a small amount must be left for the `0101`'s behind the tape.

- A wall `w w w ...` costs nothing, however long (`kp_wall`).
- A gap costs one for each W after its first two (`kp_gap`).
- The first W after a cluster doubles the margin, a `3.3` does so if a token other than W follows, and every digit does so too.
- The other costs are constants, at most 25.

`race_far` is the result for a whole tape: it begins with `a w f w w f` or `g f f`, as in all later rounds, and any `T` may follow. The margin
starts at 15 or 13. If it lasts along `T`, the race is won. The table comes from an integer program over the 564 ways in which one pass can
read; the kernel checks it (`tab_ok`).

`py/read_cost.py margin` follows it along the first 120 tokens of rounds 1 to 16 of both starts. In rounds 9 to 16 it never falls below
where it starts, and it ends between 3.1 and 7.4 times 2 to the number of doublings. The far words change little from round to round, and so does
the margin on them (`far_margin`). In earlier rounds it fails for some words (start A rounds 2 and 5, start E rounds 4, 6 and 8; rounds 1 of
A and 2 of E have another far end). The certificate of `lean/FarCert.lean` or that of `lean/ReadCert.lean` covers those that were tried.

**Clusters ending in `3.3`** (`lean/Ends.lean`). `tau` writes the pair P W at most once for each a, d or F of the old tape (`ends_tau`), and never on
a tape without them. So in the part of the next tape that `tau` writes, at most that many clusters end in `3.3` (`ends_few`). In 12 rounds
of both starts (words cut to 60 tokens) there was at most one, with up to 6 of these digits in the tape before.

**What is left.** The race is now a condition on one word: the margin along `T` must last in every round. For that a gap must be shorter
than the margin in front of it. `run_bound` bounds a gap by a constant times 2 to the size beyond it, and the margin grows by the same powers
of 2 and once more for every cluster that does not end in `3.3`. So deep in the tape there is room, as long as the good clusters
outnumber the bad ones. Bad ones are now bounded by the digits, but the good ones are not bounded from below: near the far end the gaps close
and clusters merge. The next section shows that no bound holds for every tape.

### Made-up tapes with the real far ends that halt (27 December 2026)

Do enough other clusters come before each long gap in every round? **Not for every tape of the usual tokens, and there the machine can really
halt.** The tapes below are overflow frames `1.4 T` on a used-up old tape, written farthest first.

**In the kernel** (`lean/Halting.lean`, run step by step on finite lists):

| tape behind `1.4` | halts after |
|---|---|
| `P W` | 801 steps |
| `a w f w w f` W^40 `P` W^3 `P` W^2 `P W` (`halts_A`) | 65,051 steps |
| `g f f` W^30 `P W P W` (`halts_G`) | 34,393 steps |

The last two begin with the two far ends of `race_far`, the ones both real starts have in every later round we computed. Behind them comes one long gap,
which uses up the margin of 15 or 13, and then clusters that end in `3.3`. So `not_all`: for neither far end does the machine run for ever from
every overflow that begins with it. Longer real far ends do not help: `a w f w w f w w w` W^42 `P W P P W` halts after 68,387 steps, and
`g f f w w w w f` W^56 `P` W^4 `P W P W` after 115,349 (`py/halting_tapes.py steps`).

**Later rounds are not safe either** (by script, `py/halting_tapes.py rounds`):

- `w a` W^10 `d` W^9 `F` W^10 `w F` W^3 wins the race in three rounds and loses it in the fourth, after 50 passes. By then the
  tape begins with `a w f P P W P W w f w w P`: several clusters in a row that end in `3.3`. The result is the same with 36, 60 or 90 runs kept
  between the rounds.
- `F` W^8 `a d` W^2 `P` W^10 `d d` W^5 `P` W^10 `w P` W^2 `P w` W^2 `P w` W^5 `f` W^2 loses round 1 but stays readable, wins round 2, and in round 3
  the old tape becomes unreadable. The machine itself, run step by step, halts after 1,192,966,687 steps.

A lost race alone is not a halt. In samples of made-up tapes most lost rounds left an old tape that still reads (`K` of `lean/Close.lean`),
and the machine went on. We have no tape that wins every round before the one in which it halts, and none was found in about 2,000 tries.

**What this means for a proof.** Two things are certain now. The tokens, the far end and the rules of a pass or a round cannot be
enough, because all of them also hold for tapes that halt. And a proof that the two starts run for ever must use what stands behind their far ends:
long walls with mostly single `3.3`'s in them, where a token follows most of the `3.3`'s, so that they do double the margin. `far_margin` checks exactly
this for the words of round 16. The next section looks for the property that sets them apart.

### What sets the real tapes apart, and a run of 2^66 passes in the kernel (27 December 2026)

**The property** (`lean/Near.lean`, kernel, for every tape of the usual tokens). A cluster of the next tape can end in `3.3` only because of a
digit that stands right behind a cluster now. `near` counts these: an a directly behind a token other than W and `3.3`, a d one W behind
such a token or directly behind a `3.3`, and every F. `tau` writes P W at most once for each of them (`near_tau`), so after a round without
them no cluster of the part that `tau` writes ends in `3.3` (`near_few`, `none_near`). A digit alone in a long gap does no harm.

In the whole tapes of rounds 1 to 4 of both starts, 6 of 458 digits stand there, never more than two in a tape. On the first 120 tokens of
59 rounds there are none in most rounds and never more than two. In the made-up tape of the last section that loses its fourth round, 7 of
the 20 digits do so before the third, and after it 6 clusters end in `3.3` (`py/read_cost.py near`).

**The far end of the real tapes** (by script, words cut to 120 tokens, 59 rounds). The gaps next to the far end lose two W's a round and close, and
every cluster that is reached joins one solid wall `w w w P w w P w ...`. This wall has no gap at all, grows all the time, and every `3.3` in it doubles the margin
when it is read. The gaps behind it that were seen are short: at most 0.005 times 2^(size beyond the gap) from
round 16 (start A) and round 7 (start E) on.

**Why this is not a proof.** No round hands the property on. Where a digit ends up depends on the exact number of carries that reach it,
and `tau` does not know that number. The tapes that halt are those in which digits hit the few places behind a cluster at level after level. For the
real starts this seems to get less likely with every round, but only the exact numbers can rule it out. So a proof along these lines needs a law for
the numbers of carries themselves.

**A long run in Lean instead** (`lean/Jump.lean`). `runJ` runs the counter on lists of groups with counts and does many passes at once: `c` carries
enter a digit in one step of arithmetic, for any `c` (`jR_sound`). `runJ_sound` says that the machine really does at least that many steps. For all four machines:

| | start A (two machines) | start E (two machines) |
|---|---|---|
| kernel, `lean/Long.lean` (in `check.sh`) | no halt in the first 94,887,301 steps | 13,988,786 steps |
| kernel, `py/long_run.py A`, `E` (in pieces, 2 to 4 minutes on 3 cores) | 129,157,102,282,175,215,056 (more than 2^66) | 17,843,673,027,686,536 (more than 2^53) |

Every pass is counted as one step only, so the true numbers of steps are larger. `py/long_run.py` writes the states between the pieces into a
temporary folder and lets the kernel check each piece and the theorem at the end (`lastsA`, `lastsE`).

### Each epoch start reads only a short window of the old tape (27 December 2026)

At an epoch start the frame is `⟨[], y⟩`: no groups, and the old tape `y` = `00101 010010` followed by the converted
old groups, farthest first. Each early pass reads about one old group. `lean/Window.lean` (kernel) makes this exact:
`scanT` is `scan` failing where `scan` would reach the end of its word, `tpass`/`tIter` the passes built from it, and
`tIter_window` says that if `tIter n ⟨gs, w⟩` succeeds then `sIter n ⟨gs, w ++ r⟩` gives the same groups for every
`r`, with `r` (padded with blanks) left behind the rest of `w`. Applied to the last known epoch starts:
`epA4_window` (start A after the overflow at pass 94,887,320, first 42 old groups, 40 passes) and `epE4_window`
(start E after 13,988,797, first 30 old groups, 30 passes) fix the far end the epoch builds, `1.3 5.2 2.1 3.2 2.1 3.2
2.1 3.2^3 3.1 6.2 3.2 4.5` and `1.3 6.8 2.3^2 3.5 2.3 3.2 3.6 3.5 2.1 W 2.3 2.1 4.3`, whatever lies deeper.

In Python runs (not in Lean) the same holds for a whole epoch: from the first 60 to 120 old top groups followed by a
few W's, the run to the next overflow rebuilds the real next top for 57 to 118 groups on both known steps (start A
after 11,853 and start E after 2,210). Iterated two epochs past the known ones, the predicted tops do not change with
the window, the slot alternates 2.5 / 2.6, and in each predicted epoch the far end enters the invariant of
`lean/FarEnd2.lean` before the overflow and stays in it, checked at every pass (start E) or every 50th pass (start A).

## Does it halt?

The only halt is E reading 1, and E is entered only from D reading 1 (D1 = 1RE): the machine stops exactly when the
head in state D reads `1 1` (`halt11`, `halt11_stop`). The sweep rules never do that, so a halt would have to come
from a defect or from the turn at an end. The C simulator runs **10^11 steps** without a halt.

No accelerator used here gets far: the sweeps change the tape everywhere, so `bbtools.cycles` (blocks of 4 or 8
cells) finds no repeated cycle at the tape ends. What the defects do, and whether the oscillation of the two regions
is regular (a counter) or chaotic, is not known.

## For later

Since 5 December: the counter reading of the sister machine applies (digits, walls, W runs, read at B-at-the-right
moments), and the shape screen found no halting tape of the counter shape. Next for a nonhalting proof: (a) the pass
as a transducer on tokens, with run lengths as symbols (one rule per digit move and per wall move); (b) the list of
left parts and what a carry arriving from the counter does to each (the left-end bursts); (c) a closed language
"left part, then any counter word" checked by the Lean CTL module (`tools/lean/TM/CTL.lean` takes any automata).
Earlier plan:
(1) follow the defects from sweep to sweep (they are few: 21 to 48) and write their motion as rules; (2) find the
law of the region sizes (a sampled series every 10^8 steps is cheap with `tmrun every`); (3) an accelerator that
applies whole sweeps symbolically, so that the run can go beyond 10^11.

## Files

- `lean/Rules.lean` (generated by `py/rules.py`): `sweepE`, `sweepD`, `halt11`, `halt11_stop`.
- `py/regions.py`: counts the blocks of each length in tapes printed by `tools/c/tmrun MACHINE STEPS every N`.
- `py/pass_rules.py`: the pass rules, checked pass by pass against the run (`tools/c/tmrun`).
- `py/excursion.py`: the overflow excursion of step 874,896,317, checked front pass by front pass (`tools/c/frontrun.c`).
- `lean/Groups.lean`, `lean/GroupsRaw.lean`, `lean/Pass.lean`, `lean/Front.lean`, `lean/Counter.lean`: the group
  pass (`pass_sound`), the steady front move (`front_run`) and no halt between overflows (`no_halt_until_overflow`); `GroupsRaw.lean` is
  generated by `py/groups_lean.py`.
- `py/group_pass.py`: the group pass, checked against the run (either machine of the pair).
- `py/group_macro.py`: the macro simulator (proved pass plus simulated end moves and overflows), checked against the run.
- `py/old_tape_screen.py`: the layers of the old tape during excursions (front words, frozen fronts), in the
  macro model.
- `lean/Slot.lean`: what the pass writes (`Rs_fst`, `MRs_fst`, `turnC_fst`), the full carry (`full_carry`), the overflow (`overflow_none`), the 1.3 → 1.4 step (`one_three_step`), farther groups kept (`pass_keeps_far`).
- `py/slot_farwin.py` (seeds `py/slot_farwin_seeds.txt`), `py/slot_chainrun.py`: the slot under the leftmost 1.4.
- `py/slot_nearwin.py` (seeds `py/slot_nearwin_seeds.txt`), `py/slot_deepclose.py`: the deep body stays in D.
- `lean/NearEnd.lean`, `py/slot_leanwin.py` (seeds `py/slot_leanwin_seeds.txt`): the near-end invariant `near_inv` and the list `R`.
- `lean/FarEnd.lean`, `py/slot_farcanon.py` (seeds `py/slot_farcanon_seeds.txt`, closure `py/slot_RF.txt`), `py/slot_farD.py`, `py/slot_invcheck.py` (uses `py/slot_R.txt`, `py/slot_RF.txt`): the far part, `step_inv`, and `inv_step` / `inv_overflow` / `inv_iter` (any deep part, 14 December).
- `lean/FarEnd2.lean`, `py/slot_farD.py --with33` (seeds `py/slot_farD2_seeds.txt`, closure `py/slot_RF2.txt`): the same
  invariant with 3.3, 2.4 and 3.6 allowed deep (`inv_step2`, `inv_overflow2`, `inv_iter2`).
- `lean/Window.lean`: the first passes of an epoch start read only a prefix of the old tape (`tIter_window`,
  `epA4_window`, `epE4_window`).
- `lean/FarTail.lean`, `lean/TailInv.lean`, `py/slot_tail.py` (seeds `py/slot_tail_seeds.txt`): far ends with a repeated
  tail, for every repeat count (`pass_append`, `pass_eat`, `step_tail`, `overflow_tail`, `tail_iter`), and the entry
  of the four known later epoch starts into the far invariant (`fitXF_spec`, `ep_fit`).
- `lean/OldTape.lean`: a pass over the old tape keeps the far invariant if the groups it reads lie in `Dset2`
  (`core_pass1`, `core_far`, `xf_step`).
- `lean/Value.lean`: the value and the cells of a counter body, exact under every pass, and the run bound (`val_atc`,
  `cells_atc`, `sv_atc`, `run_val`, `run_val_le`, `laws_iter`, `sv_run`).
- `py/epoch_jump.py`: whole epochs in jumps, checks against `xpass_fast`, wall clusters at each overflow.
- `lean/GroupPot.lean`: the potential of a whole group list (`pot_core`, `pot_ovf`, `no_ovf`, `pot_read`, `spass_pot`).
- `lean/ReadCert.lean`: the certificate (`cert`, `cert_run`) and what follows for the machines (`never_halt_A_cert`, `never_halt_E_cert`).
- `lean/Grow.lean`: the size of the groups against the size and the clusters of the old tape (`cap_core`, `epoch_grow`).
- `lean/Runs.lean`: the upper potential and the bound for all runs of W's (`up_core`, `run_bound`).
- `lean/Laws.lean`: digits, size and `3.3`'s of a new tape against the old one (`digits_grow`, `size_grow`, `threes_few`).
- `lean/Code.lean`: the code of the tape, and the rule for one round (`core_code`, `code_epoch`, `tau_stretch`, `touch`).
- `py/tape_code.py`: the same in Python (`check`, `far S N`, `places`).
- `py/read_graph.py`: the reading of any old tape as a finite graph (`graph`, `check`, `size`, `laws`, `orbits N`).
- `py/race_cert.py`: the race certificate (potential of the groups against the requirement of the unread old tape).
- `lean/OldRead.lean`, `py/old_read.py`, `py/old_read_emit.py`: the reading position tied to the near groups, 221
  states (`scanL_sound`, `spass_window`, `RS_ok`, `rs_step`, `ep_entry`).
- `py/excursion_moves.py`, `py/excursion_families.txt`, `py/excursion_lean.py`, `py/excursion_fam_lean.py`: the end-move
  catalogue and the generators of `lean/ExcursionRaw.lean` and `lean/ExcursionFam.lean`; `lean/Excursion.lean`,
  `lean/XPass.lean`: the extended pass (`xpass_sound`); `py/xpass.py`: its Python twin, checked against the macro model.
- `lean/Scan.lean`: the end move as four token rules (`spass`).
- `lean/Turns.lean`: the turns are always defined on good groups (`spass_total`, `never_halt_A''`).
- `lean/Close.lean`: `spass` is stuck only at an overflow whose old tape does not read as tokens.
- `py/counter_time.py`: the counter's time to the next carry off the top, as a formula of the group list, checked
  against `xpass_fast -frames` and the runs from blank tape, and the potential of `lean/Clock.lean`.
- `py/xpass_fast.cpp -chain E0 E1`: the race test at an epoch start (cut the old tape where it is opened; the cut run
  must not overflow before the real run opens more).
- `py/wall_gaps.py`: wall distances to the neighbouring digits.
- `py/pair_cert.py`: the separation certificate for digit pairs at the next overflow.
- `py/pair_phase.py`: the phase table of the pair values in `lean/Clock.lean` part 5.
- `lean/Clock.lean`: the pass on counter tokens, the reading of the old tape at an epoch start (`run_dig`, `ep_a`,
  `ep_d`, `ep_w`), the exact clock without walls (`run_clock`) and the potential with
  walls (`run_pot`).
- `lean/Union.lean`, `lean/Link.lean`, `lean/Start.lean`: the shared table, the four machines that follow it, the start from
  blank tape; `py/xpass_fast.cpp`, `py/xpass_fast_check.py`: the pass compiled (`-frames` runs given frames to their
  overflow, `-at` prints frames), and its comparison with `py/xpass.py`.
- `py/shape_screen.py`: the shape screen (random counter words, and tapes of the run with runs and digits
  scrambled), run with `tools/c/batchrun.c`.

## Status

Open. Lean (`lean/Blank.lean`): the halting configurations (`step_none_iff`), no halt in 10,000 steps by
the kernel, in 10,000,000 by `native_decide`. Lean (`lean/Rules.lean`, kernel): the two sweeps and the halting
condition. Lean (`lean/Pass.lean`, kernel): the group pass (`pass_sound`). Lean (`lean/XPass.lean`, kernel): one pass with any old tape on the right, overflow excursions included (`xpass_sound`). C (`tools/c/tmrun.c`): no halt in 100,000,000,000 steps.

## Pages


- [`pages/holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/explainer.html`](../../pages/holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/explainer.html)
- [`pages/holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/proof-status.html`](../../pages/holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/lean/check.sh
gcc -O2 -o tmrun tools/c/tmrun.c && ./tmrun 1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA 100000000000
gcc -O2 -o /tmp/batchrun tools/c/batchrun.c && gcc -O2 -o /tmp/tmrun tools/c/tmrun.c
python3 holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py/shape_screen.py random 1 300 2e7 20 abcdwx 0 3 a,ub
python3 holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py/shape_screen.py shrink 1 400 5e7 2 1e9
python3 holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py/pass_rules.py 3e9      # 7 minutes
gcc -O2 -o /tmp/frontrun tools/c/frontrun.c && python3 holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py/excursion.py   # 2 minutes
python3 holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py/group_pass.py 3e8
python3 holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py/group_pass.py 2e9 1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC D
python3 holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py/group_macro.py 874000000 1200000000 7000
/tmp/tmrun 1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA 874031456 at B R 1000000000 | awk '$1>=874031455' | head -1 > /tmp/f874.txt
python3 holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py/xpass.py real /tmp/f874.txt 9000   # 5,909 of 5,909 passes, 4 minutes
python3 holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py/xpass.py syn 21 25 2500                # xpass vs macro on sampled overflow tapes
g++ -O2 -o /tmp/xpass_fast holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py/xpass_fast.cpp && /tmp/xpass_fast A 6e8 && /tmp/xpass_fast E 6e8   # 2 minutes
(cd holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py && python3 xpass_fast_check.py /tmp/xpass_fast 5000 && python3 xpass_fast_check.py /tmp/xpass_fast 3000 -tok)
/tmp/xpass_fast A 6e8 -tok && /tmp/xpass_fast E 6e8 -tok   # 2 minutes
(cd holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py && python3 counter_time.py check && python3 counter_time.py real)   # 15 s
/tmp/xpass_fast A -chain 11855 17800 && /tmp/xpass_fast E -chain 2212 3400 && /tmp/xpass_fast E -chain 13988799 21000000   # 4 minutes
/tmp/xpass_fast A -chain 94887322 142400000   # 25 minutes
(cd holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py && python3 slot_farwin.py 6 slot_farwin_seeds.txt)   # 1 minute
(cd holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py && python3 slot_deepclose.py && python3 slot_nearwin.py 4 slot_nearwin_seeds.txt)
python3 holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py/slot_chainrun.py 2 24 30000   # 30 minutes
./tmrun 1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA 1600000000 every 400000000 > every.txt && python3 holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py/regions.py every.txt
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC`](../1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC/README.md): rename A→C, B→D, C→E, D→B, E→A, F→F; it is this table started in state E

**Same tapes at another pace (observed, not proved).** Leave the states aside and compare only the tape and the place of the head. Then a large part of the first 10^7 configurations of this machine are configurations of the machines below, in the same order and up to the end of the run. The steps at which they occur differ, the tables are not renamings of each other, and equal tapes with different states may be continued differently, so this alone does not tie the halting questions together.

- [`1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---`](../1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---/README.md) (in a mirror): 9,999,977 configurations, the last at step 9,999,986 here and step 10,000,000 there. For this pair Lean proves the tie: both follow one table of seven states until it stops, one of the two halts where it stops, and neither halts exactly when it never stops (`neither_halts_A`, `lean/Link.lean` in the folder of `1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA`)

<!-- end of related machines -->
