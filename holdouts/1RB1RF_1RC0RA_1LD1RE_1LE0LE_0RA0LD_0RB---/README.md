# 1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---

bbchallenge id 75094. A marker 0 drifts through a long alternating sea one cell per sweep while a base-3 counter at the right end counts the sweeps; when the marker reaches the far end a reset sweep starts the next round, one cell wider.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RF |
| B | 1RC | 0RA |
| C | 1LD | 1RE |
| D | 1LE | 0LE |
| E | 0RA | 0LD |
| F | 0RB | --- |

## What it does

Stop the run when the head reaches a new cell on the right. With `a = 10`, `c = 1110`:

    56,958,976  0 a^18 0 a^810 c a^3 c a^13 c a^5 1 a 1^2 C>0
    57,210,619  0 a^99 0 a^729 c a^3 c a^13 c a^5 c a c 1^2 C>0
    57,808,047  0 a^342 0 a^486 c a^3 c a^13 c a^5 c a c^2 1^2 C>0
    58,297,046  E>0 a^850 0^2 a^9 0^5 ...                         (reset sweep)
    58,315,798  0 a^6 0 a^843 c a^8 c^3 a 1^2 C>0

The left part is an alternating sea `0 a^x 0 a^y` (x + y fixed within a round) with one marker 0 after x copies of
`10`. The head shuttles between the marker and the right end; each round trip moves the marker one cell and
updates a counter in the right tail; the tape grows on the right only
when the counter gains a digit. Between right growths the marker moves by powers of 3 (243 x79, 81 x67, 27 x31, 9, 729
in the first 10^8 steps): the tail counts sweeps in base 3. When the marker reaches the end of the sea a long sweep
resets it and the sea grows by one cell, so the width grows like t^(1/3).

The near-duplicate `1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---` behaves the same way.

## Halting

F1 halts; F is entered only from A1 (`1RF`), so a halt needs A on a 1 with a 1 to its right. (An earlier version of
this paragraph named E, which is the state of the twin's table.) In the first 10^8 steps F was entered 75,302 times,
always on a 0, 74,846 times at least 7 cells from both ends (`c/sstat.c`). Open.

## Status

Open. Lean (`lean/Blank.lean`): the halting configurations (`step_none_iff`), no halt in 10,000 steps by the kernel, in 10,000,000 by `native_decide`; `lean/ListBlank.lean`, `lean/ListLong.lean`: no halt in 10^9 steps by the kernel, in 10^21 by `native_decide`. C: no halt in 10^9 steps (`tools/c/triage.c`) and in 10^15 steps (`c/mrun.c`, exact macro simulation). The structure described here is observed, not proved.

## First look

Growth class **power/power** (left: power, exponent 0.309; right: power,
exponent 0.349). After 1,000,000,000 steps: 4,585 cells visited (258 left of the
start, 3,474 right), 2,285 ones.

- left, step 971,116,962: `E>0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 `
- left, step 991,609,360: `E>0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 `
- right, step 971,665,400: `0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0^2 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 `
- right, step 988,347,614: `0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 `



## Accelerated run (13 November 2026)

Observed, not proved: the accelerated simulator `rsim.py` ran 5.26x10^9 steps from blank tape without reaching a halting transition. Its tape, state and head position were equal to those of a plain C simulator at 5 checkpoints, the last at 3.00x10^9 steps. No trip-level jump was used in this run, only the shift rules over repeated words (exact by induction, but the program is not verified).

```sh
python3 holdouts/1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC---/py/rsim_screen.py 1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB--- 400
```

## Two passes, the counter digits, and what a proof has to contain (24 December 2026)

Brainstorm item 11 of 24 December asked three things about this machine and `1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---`: are they the same run, what
are the rules, and do the closed-set tools decide them. Short answers: they are two different runs of one table; the
rules are below and are the same for both; no closed set was found, and the experiments at the end say what kind of
invariant is missing. Everything is reproduced by [`py/passes.py`](py/passes.py) (`rules` is an exhaustive check
against the table; the other commands are bounded runs with the C helpers in `c/`).

**One table, three runs.** This table started in state B is `1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---`, and started in state D it is the mirror image of
`1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB`. So every rule that holds for arbitrary tape holds for all three, including the Coq lemmas of
`1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB/busycoq/G13Rules.v` read in a mirror. The runs themselves stay apart: the tapes at the reset sweeps (head at
the leftmost visited cell) of the three start states have no member in common in 4·10^10 steps each (984, 1,009 and
979 reset tapes; `passes.py samerun`). Two runs that ever met would share every later reset tape.

**The rules: two passes.** The run alternates between a pass to the left and a pass to the right
(`passes.py rules` checks each rule for every surrounding tape):

- *Left pass.* D stands on the second cell of a pair. `10` becomes `01` and `11` becomes `00`, and D goes on to the
  pair on the left. A pair that begins with 0 ends the pass: `01` becomes `00`, `00` becomes `01`, and A starts on the
  second cell of that pair.
- *Carry.* A reads one of nine words, which form a complete prefix code. Five are rewritten and the carry goes on
  behind them: `01` to `10`, `101` to `100`, `1000` to `1010`, `0010` to `1110`, `10010` to `10110`. Three turn it
  round: `000` becomes `001` and `10011` becomes `01000` with D on the cell before the word; `0011` becomes `0000`
  with E on the cell before the word (E on a 1 writes 0 and hands to D one cell further left, which is what shifts
  the pair grid by one cell; E on a 0 starts the carry again). The ninth word, `11`, halts.

So the machine halts exactly when a carry starts a word with `11`. (The left pass over `00` followed by a 1 is the
same event: the pass writes `01` and the carry then reads `11`.)

**The counter on the pair grid.** At the turns of the left pass at the marker, read the tape right of the head in
pairs. A sea is `(01)^k`. A digit is the pair `00` followed by `01`, `11` or `10` (values 0, 1, 2; written `ka`,
`kb`, `kc` below with k the width of the sea in front of it). The carry rules above are exactly "add one in base 3":
`00 01` bounces as `00 11`, `00 11` bounces as `00 10`, `00 10` becomes `11 10` and the carry goes on to the next
digit; the next left pass turns `11 10` back into `00 01`. A carry out of the last digit meets blank tape, which
bounces it as `00 10`: a new top digit of value 2 (99% of the lists end in one). In the first 3·10^8 steps, 92% of the 153,727 turns with a 1 under the head are digit lists of this form
(94% for start B, 93% for start D), with the low digit 0, 1, 2 a third of the time each; the rest are the stretches
after a round end where part of the list sits one cell off the grid (`passes.py digits`).

The marker is a phase boundary: a pair `00` between a sea already shifted by the left pass and one not yet shifted,
and each sweep moves it one pair to the right. Left of it the tape is `0 S (0 S)? (11 S)* (1110)*` with `S` a sea
(33 shapes in all, 98.6% of them just `0 S`). The `11` there are digits the marker has passed: a round does not end
by "resetting" the counter. The marker walks over the low digit and counts on in the next sea with the next digit as
low digit, and only when a round ends on a low digit of value 1 does the left pass run through all the passed digits
back to the left end (the reset sweep), which turns them into digits of value 0 again.

**Which tapes halt.** `passes.py lists`, `marker`, `resets`, `windows`:

- Changing long seas or digit values alone rarely matters: 2,000 lists taken from the run with every sea of 2 pairs
  or more redrawn (2..30 pairs), and 2,000 with every digit value redrawn, never halt in 10^7 steps (a scratch
  test, not in the script).
- Narrow digits (width 0 or 1) are different. Of the 16,065 lists of 3 to 5 narrow digits below a top digit, 46 halt
  within 200,000 steps, for example `0b 0c 0c 0b` and `1a 0a 0c 0b`. No pair of adjacent digits is missing from the
  real run, so the real lists are not kept apart from these by a forbidden pair.
- The real run does carry such clusters, and it is the lengths of the two left seas that keep it away from the halt.
  At step 2,962,044 the digits are `71b 1b 0c 0b 0b 0c` behind a left sea of 250 pairs. With a left sea of 20 pairs
  the same tape halts when the marker distance (71 in the run) is 1, 3, 7 or 9, and for no distance up to 329 when
  the left sea is 200 pairs. A second list (step 2,964,602) halts for distances 10, 12, 16 and 18 only.
- At the reset sweeps the tape is `0 A> (10)^n` and a tail. Of the 617 reset tapes of the first 3·10^8 steps of the
  three runs, 3 (all of start B) halt when n is replaced by a smaller number: by an odd n in 19..53, in 51..85 and in
  13..23, where the run has n = 750, 1,391 and 1,488. No other n up to 1,600 halts for these three, and no n up to
  600 for the other 614. Redrawing every long sea at once gives 4 halts in 7,404 tapes (none for start A).

**What this says about a proof.** The halt is not excluded by the shape of the tape alone: a regular set that leaves
the sea lengths free contains halting tapes, both in mid round and at the resets. In every case seen, a cluster of narrow
digits is dangerous only if a round ends before the counter has carried into it, that is if the round is shorter
than about the place value of the cluster (below 100 sweeps in these cases) and of the right parity; this reading
of the data is not proved. The real rounds are
far longer, because the main sea only grows. So the missing invariant is an inequality between the round length and
the depth of the narrow clusters, plus the round map that creates those clusters; it is not a closed tape language
of the usual kind. That also explains the earlier failures listed under `1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB`.

**Closed-set searches tried here** (all negative):

- `tools/c/ngramcps.c` from blank tape: UNKNOWN at widths 8, 12 and 16 on both sides and at 6 left, 20 right; not
  closed after 3·10^7 configurations at 20/20 and after 6·10^7 at 6/28 and 8/36. The same decider seeded from the real configuration
  at step 10^8 (so that the small early tapes are not in the set): UNKNOWN at 8, 12, 16 and at 12 left, 20 right.
- `tools/py/rcs/rcs.py` with `words=10 P=1 T=2 RUNMIN=2 LITMAX=4 N=3 RAD=4 CHECK=E0`: 834,568 configurations seen
  after 200,000 processed, queue still growing.
- [`py/tcps.py`](py/tcps.py), written for this machine: the n-gram decider on tokens `0`, `1` and `S` = `(10)^m`
  with any m of at least K, so that a sea of any length is one token. Started from the real configuration at step 3·10^6 with K = 3, windows of 6/6 and 8/10 tokens
  reach a halt (the first unreal step glues a wrong digit behind a 10-cell window of narrow digits); at 8/14 it
  passes 3·10^6 configurations. The clusters of narrow digits are longer than any window that stays affordable.

Next steps, in order: the round map on digit lists (which low digit ends a round how, and what the off-grid stretch
writes; the three proved cases `pop_g`, `low2b` and `transfer` of `G13Rules.v` are the on-grid part); then a bound
on the place value of the narrow clusters it creates against the length of the main sea.

## The counter rules, the merge with the mirror sibling, and the one inequality (24 December 2026, second pass)

**The run merges with the run of `1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB`.** This table started in state D is
the mirror image of that machine. The configuration of this machine at step 12,982,974,836,350 (a reset sweep, tape
of about 115,700 cells) is the configuration of the start in D at step 12,947,966,568,891 (the mirror sibling's, mirrored), so from there on the two runs
are one run, 35,008,267,459 steps apart, and the two machines halt or run forever together. Two programs agree on
this: `passes.py merge` (the sea-jumping simulator `c/fastcfg.cpp`: every one of the 18,532 later reset tapes of
this run up to 10^15 steps is a reset tape of the other with that same step difference, and none of the 6,176
earlier ones is), and `c/mrun.c`, which shares no code with it: run on the two machine names to 1.31·10^13 steps
printing every tape extension, the last 175 right extensions of this machine (from step 12,983,136,115,222) are
left extensions of the other 35,008,267,459 steps earlier with mirror-image tapes, and none of the 54,760 before
(up to step 12,981,487,338,549) is. The twin `1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---` (start B) shares no reset
tape with either up to 10^15 steps (24,841 tapes).

**No halt in 10^16 steps** for any of the three starts (`passes.py long`; 51,200 reset sweeps each).

**The counter rules** (`passes.py counter`; proved only by checking every case of the first 3·10^8 steps of each
start, the pass rules under them are in [`lean/PassRules.lean`](lean/PassRules.lean)). At a clean marker turn the tape
is: a sea `(10)^X` up to the head, and right of it the digit list (width, value), the low digit first.

- *Tick.* While the low digit has width at least 1, the next clean turn has X + 1, the low width less by 1, and the
  values plus one in base 3; a carry out of the top makes a new top digit of width 0 and value 2. Exact at all
  424,097 such turns, whatever stands left of the sea. So the low digit's value when the marker reaches it is its
  value plus its width, mod 3, plus the carries.
- *A low digit of width 0 runs out* (next digit of width at least 1; exact in all 2,085 cases, and 7 early cases
  where the jump below does not fit):
  - value 0: it is absorbed. The sea gains 3 pairs and the tick is applied to the next digit.
  - value 2: it becomes a wall `11 10` left of the marker. The sea gains 1 pair, a new sea of 1 pair starts behind
    the wall, and the tick is applied to the next digit.
  - value 1: it becomes a wall as for value 2, the next digit loses one pair of width but is not incremented, and a
    second, inner marker `0` in the leftmost sea moves right by 2·3^k pairs, where k is the number of walls before
    this one (it is created at 2 if there was none). While it moves, the walls are digits of value 0 that count
    up and return to walls: the left part of the tape is the same counter one level down.
- *A round ends* when the marker reaches the top digit. The walls become the new digit list, all of value 0, each
  as wide as the sea before it, and the inner marker becomes the marker. If no digit of value 1 ran out in the round
  the new marker starts at the left end: these are the reset sweeps.

**Which tapes halt.** Only a leftmost sea that is too short for the tail it stands before.

- At the 809 moments where a digit of value 1 runs out (first 3·10^8 steps, three starts), redrawing the leftmost
  sea from 2 to 1,500 pairs moves the landing point of the inner marker over every position, short of the first
  wall and past it. Nothing halts except at 4 moments of start B, and there exactly when the whole leftmost sea is
  18 to 84 pairs, wherever the jump lands (`passes.py inner`). A jump longer than the sea happens in the real run
  (in 10^12 steps of this machine the jump is above 0.6 of the sea 9 times and above the whole sea 3 times) and
  is harmless.
- At reset tapes the halting lengths grow with the run but stay below a fifth of the real length in every case seen. Of 2,597 reset
  tapes between 10^8 and 10^12 steps (every third, three starts), 8 halt for some length above a tenth of the real
  one, and the largest ratios are 0.160, 0.161 and 0.156 (`passes.py ceiling`). Exact scans of four of them: real
  sea 7,342, halts up to 1,178; 22,609, up to 3,674; 22,544, up to 3,706; 22,148, up to 3,514.
- These wide ranges follow the powers of 3. All 8 tapes have a sea between 3.11 and 3.45 times a power of 3 (3^6,
  3^7 or 3^8), and their largest halting length is 0.32 to 0.57 times that power. The prediction for 3^9 = 19,683
  holds: of the 959 reset tapes sampled with a sea from 57,000 to 69,000 pairs (every fourth, three starts, 1.4 to
  2.3·10^13 steps), none with a sea below 61,992 = 3.15·3^9 halts for any length above a twentieth of the real
  one, and 21 from 61,992 on do. The largest is 12,158 = 0.62·3^9 behind a real sea of 68,465 (start B, ratio
  0.178, the largest ratio seen anywhere); for this machine it is 10,696 behind 66,507 (0.161).

**Where the halting lengths come from (24 December 2026, third pass; one case followed by hand, the rest
measured).** The tail of a reset tape is not all on one pair grid. Read from the marker it is digits on the grid,
then one skipped cell, then more digits, and so on; the last stretch, the top, is usually `10 01` or longer. A
carry that arrives at a skipped cell from the low side reads the cells beyond it one cell off, and in every case
followed that is how the `11` comes to be read.

- The case followed: start B, step 33,407,655,544, real sea 7,342, tail of 7 grid digits (base-3 value 190) under
  the top `10 01`. The 7 digits overflow after T = 3^7 - 190 = 1,997 ticks, and that overflow rewrites the top
  onto the grid: with a sea of 3,000 the marker is at 54 + 8·243 = 1,998 when the tail becomes the clean list
  `1001a 30a 0a 1a 0a 1a 0a 1a 1c`. Before that the top is changed once every 3^5 = 243 ticks, and it is harmless
  as long as the carries keep arriving along the original digits. With a sea of 1,178 the marker reaches the first
  digit after 5 of those changes; the round end turns the low digits into walls and digits with other widths, the
  next carries arrive on the other grid, and the run halts near step 4,852,420. With 1,180 the round end lands
  differently and the tail is cleaned at step 2,860,970. So this tape halts only for seas below 0.59·T.
- Measured on the 27 reset tapes of the scan to 10^12 steps that halt for some sea up to 1,500 pairs: writing T for
  the ticks until all digits of the tail (on any grid, top digit included) overflow, the largest halting sea is at
  most 0.59·T in every case (0.59, 0.49, 0.48, 0.48 the largest; two tapes whose range passed 1,500 were rescanned
  exactly: 0.48 and 0.34).
- That T is not bounded by the real sea: about a tenth of all reset tapes have T above the real sea, and in the
  ceiling scan almost none of them halts for a sea above a tenth of the real one. A bound from the digits under the first skipped cell alone fails the other way
  (the halting range can be 50 times that overflow time when the skipped cell is low in the list). So neither
  simple overflow count is the invariant. What a proof has to track is, for each skipped cell, whether a round
  can end between two carries into it; the scans say the real rounds never do, with the margin given above.

**The cleaning time: a one-round criterion that holds, and why it is not yet an invariant (24 December 2026,
fourth pass).** For a tail, let Tc be the number of ticks, behind an endless sea, until the tape is a sea and a
digit list on one pair grid (`fastcfg clean`; 1,998 for the tape followed above). It replaces the overflow counts
tried there, and it tracks every skipped cell at once.

- Every reset tape has one: all 8,137 of the three starts up to 10^12 steps, and all 14,166 of starts A and B up
  to 2·10^13.
- *A sea at least as long as Tc does not halt.* For each of the 8,137 tapes the sea was redrawn to Tc, Tc + 1, ...,
  Tc + 7 and to about 1.25, 1.6 and 2 times Tc: 102,142 tapes, no halt. Below Tc there are halts, up to 0.65·Tc
  (45 of 150,302 seas sampled from 0.55·Tc to Tc).
- *The real sea is always longer.* Real sea over Tc is at least 2.14 at every reset tape after 10^7 steps (1.73
  once before, at step 7,639,491), and below 3 at only 17 of the 14,166. The closest late case is step
  5,694,317,170,935 of this machine: sea 43,695, Tc 20,405, just above 3^9. The margin does not shrink with time
  in this range; it comes back to about 2.1 each time the sea passes about 2.2 times a power of 3.
- *But the condition does not carry itself.* Starting from real tails with the sea redrawn to Tc..1.3·Tc and
  following 12 resets (`passes.py closure`, start B, 446 starts): none halts, yet 262 of the 5,352 later reset
  tapes have a sea below their own Tc. Asking for 2.1·Tc, and in addition for a third of the time until all digits
  of the tail overflow (both hold on the real run), still lets 286 of 848 edge starts leave the set. The next
  tail's Tc is set by how many digits are not 0 when the marker reaches them, and with a redrawn sea that number
  is not tied to the sea any more. In the real run it is, because the widths of the digits are the seas of the
  round before.

So the statement to prove is now exact in one half and open in the other. Half one: a reset tape with sea at
least Tc reaches a clean list before the marker reaches the first digit, and a clean list behind a pure sea does
not halt in that round (checked, not proved; it needs the run-out rules with the next digit of width 0). Half
two: the next reset tape has sea at least Tc again; this needs a property of the digit widths that the real run
has and redrawn tapes do not, and it is not found yet.

**Looking for the property that carries the condition (24 December 2026, fifth pass; nothing closed).**

- The closure failures are partly an artefact: "sea at least Tc" is sufficient for a safe round, not necessary. In
  the worst failure (start B, tape of step 173,823,600, real sea 1,237, Tc 54, sea redrawn to 54) the next reset
  comes after one tick with the tail almost unchanged (`14z 0b 1b 3a 1a 2a 1c`, where `z` is the half-done digit
  `00 00`, and one skipped cell after the first digit); its Tc is 2,022 behind a sea of 55, and it is safe: the two
  resets after it have Tc 6. So a tail whose first digit is half done right after a reset needs its own rule.
- The halting seas of one tail are not an interval. For the tape followed above (start B, step 33,407,655,544)
  the 568 halting lengths up to 1,178 are 11 runs: 2..248, then 262..302, 316..356, 370..410, 424..464 (period
  54 = 2·27, length 41), 478..734, 748..788, 817..827, 1045..1085, 1099..1139, 1168..1178, most of them of one
  parity. Whether a round end is fatal depends on the values the digits have when the marker reaches them, that
  is on the sea length in base 3, not on its size alone.
- Three candidate properties were tested against the real reset tapes and none separates them: the cleaning time
  against the count of digits 2 and 1 in the base-3 form of the previous sea (no relation; log3 of Tc ranges
  over 5 units at fixed counts); Tc = 3^D - v for the D digits under the first skipped cell (true up to a small
  constant, +1 in 321 of 1,315 tapes, but the sea is anywhere from 0.25 to 16 times 3^D); and the sea against
  3^D and v together (no bound in either direction).
- In the tightest real cases the sea grows by exactly 1 from the reset before (912 to 913, 306 to 307, 2,900 to
  2,901) and the same tail value comes back at different seas (Tc 423 at seas 913 and 1,044), so the tail there
  is older than the last round. A property that carries itself has to describe tails that survive several resets.

**What a proof needs now.** One inequality instead of a tape language: a tail that halts behind a sea of up to
W pairs is only ever written by a round whose sea is longer than about 5·W (5.6 in the closest case seen), and
the leftmost sea never shrinks (it does not from one reset tape to the next in 3·10^11 steps of starts A and B).
The reason suggested by the rules: a wall can only come from a digit that is not 0 when the marker reaches it, the
digits above the reach of the round's carries are still 0 and are absorbed, so the depth j of the deepest narrow
cluster in the new tail is bounded by the base-3 length of the round, 3^(j+1) below the sea length, while the
cluster is disarmed as soon as about 0.6·3^j ticks have carried into it. That is the statement to prove; it is
not proved here, and the clean rules above do not yet cover a digit that runs out when the next one also has width 0, nor the
marker turns that are off the grid (6 to 8% of all marker turns).

## The two grids, many ticks at once, and 3·10^24 steps (24 December 2026, sixth pass)

**What the second grid is.** A tail is ordinary digits (`00 01`, `00 11`, `00 10`, and the half-done `00 00`) with
seas between them, split in places by one extra cell `1`. Everything after such a cell is again digits and seas,
read one cell later; the usual top `10 01` is the extra cell and the top digit `00 1`. A tick only touches the
digits it carries through, so the tick rule holds unchanged for the digits before the first extra cell, and the
only events that are not base-3 addition are: a carry that passes all digits before an extra cell (it reads the
word that starts with that `1`: `101`, `1000`, `10010`, `10011`, or `11`, which is the halt), a low digit that
runs out, and the half-done digit.

**The simulator.** `c/fastcfg.cpp` with a last argument `bulk` uses this: at a marker turn whose right side is
`1 (01)^w` and grid digits, it applies k ticks as one addition, with k below the first carry out of the digits it
read and at most w, and it plays every other step as before. The step count of k ticks is exact: a tick with main
sea w that passes j digits of value 2 and turns at a digit of value d costs 4·(w + the seas before the next j
digits) + 8j + 6 (d = 0) or + 14 (d = 1).

- `passes.py bulkcheck`: for each of the three starts the reset tapes of the first 10^14 steps (11,907, 11,966 and
  11,902 tapes) are the same tapes at the same step numbers as in the plain run; for start B also the 24,841 up to
  10^15.
- `passes.py far`: in seven minutes, no halt in 3.3·10^24 steps for this machine (28,311,552 reset sweeps, sea
  4.3·10^8 pairs) and none in 3.7·10^24 for `1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---` (29,360,128 sweeps). These
  two numbers rest on the tick rule and its cost formula being true for every digit list; both are checked on the
  run (above, and `passes.py counter`), neither was proved at the time. The tick rule itself is now proved in `lean/TickRule.lean` (next section).
- The run of start B still shares no reset tape with this one up to 3·10^21 steps (about 3 million tapes each).

This is the round map in executable form: a round is a handful of additions and a handful of special events. It
does not decide the machine. It makes the special events cheap to collect at any scale, which is what the search
for a condition that carries itself needs next.

## The tick rule in Lean, and where the halting word shows up (24 December 2026, seventh pass)

**The tick rule is proved.** `lean/TickRule.lean` (kernel-checked with the rest by `lean/check.sh`, no `sorry`)
proves the counter tick for every number of digits passed. At a marker turn (E reads 0) with the cells
`1 01` after the head, then any list of digits of value 2 (`00 10`, each after a sea `(01)^k` of any width, zero
included), then a sea and a digit of value 0 or 1:

- `tick_zero`: if that digit is `00 01` it becomes `00 11`,
- `tick_one`: if it is `00 11` it becomes `00 10` (through the half-done digit `00 00` and a second carry),

and in both cases the passed digits are `00 01` again, the main sea is one pair shorter, the left side has gained
`10`, E reads 0 one pair to the right, and nothing else has changed. The tape left of the marker and right of the
turn digit is arbitrary. The proof is two inductions on the digit list (`carry_twos` for the carry, `back_passed`
for the left pass) on top of the lemmas of `lean/PassRules.lean`.

What this does and does not cover: every single tick that the many-ticks simulator folds into an addition is an
instance of these two theorems. The folding itself (k ticks are one base-3 addition) and the step cost of a tick
(`4·(w + seas) + 8j + 6` or `+ 14`) are still checked against the plain run only, so the 3·10^24-step figures stay
a computation, now resting on a proved rule plus two checked bookkeeping steps. The run-out and wall rules are
not proved.

**Where carry words that start with 1 are read.** The five carry words that start with 1 are `101`, `1000`,
`10010`, `10011` and the halting `11`. `fastcfg runw` counts, for every time state A reads a 1, which word follows
and whether the step before was E reading a 0. In the first 10^12 steps of start B: `101` 31,891,571 times, `1000`
6,950, `10010` 7,486, `10011` 5,342, and every one of them directly after E read a 0; not once in the middle of a
carry (the same for starts A and D over 3·10^10 steps). This is an observation on the run, not a proved invariant.

**The halting word shows up before the halt, if the tail is cut the right way.** The halt is a carry that starts on
`11`. Cut the cells right of the head, at a turn where E reads 0, into the words a carry will use: `01`, the five
words that start with 1, and digits of 4 cells for everything that starts with `00` (a carry turns on such a digit
until its value is 2 and then passes all 4 cells). `passes.py haltword` tests this cut on reset tapes with the main
sea shortened, each followed for up to 5·10^6 steps:

| start | shortened tapes | halt | `11` enters the cut and stays until the halt | turns before the halt | 400 tapes that did not halt: `11` ever in the cut |
|---|---|---|---|---|---|
| A | 59,003 | 21 | 21 | 4 to 76 | 0 |
| B | 59,135 | 39 | 39 | 2 to 164 | 0 |
| D | 58,841 | 52 | 52 | 2 to 116 | 0 |

So on this sample `11` in the cut is a point of no return: once there it never leaves, and the halt follows. The
halts found come from 15 different reset tapes, so this is evidence and not a proof. In the runs from blank tape
`11` is never in the cut (start B: 33.7 million turns, 3.8·10^11 steps; A and D: 7.6 million turns, 4·10^10 steps).
That adds nothing to the absence of a halt: if `11` never leaves the cut, a run that goes on for long cannot have
shown it.

**What creates it.** Over the same tapes, 311 different 12-cell patterns were seen where the carry turns just before
such a turn; at 8 of them `11` entered the cut, and 7 of those 8 also occur without that. The cells at the turning
point do not decide it alone; it also depends on where the left pass stops, since the next carry starts there.
(A scratch count, not kept as a script.)

**What this leaves for a proof.** The set "no `11` in the cut" excludes the halt but does not carry itself, because
short seas do create a `11`. The number of word patterns in the cut (start B, `fastcfg runw`) does not settle that
question either way: at 512 and 1,024 resets there are 76 and 76 patterns of two words, 353 and 376 of three, 4,231
and 4,941 of five, 25,819 and 36,442 of seven. Longer patterns are still growing, so no closed set was found. What is
excluded is only a set that leaves the main sea free (second pass): it contains halting tapes. Both machines stay open.

*Correction.* The first version of this section said that no invariant of the tape's shape can work, because `11`
sat in the right side at 0.8% of turns (61,705 of 7,928,375). That came from a cut that takes `000` as a word of 3
cells, which is not how the tail is read once the digit has counted up. The conclusion was wrong.

**Save points.** `fastcfg runq START N bulk` saves and resumes its state when `LR_CKPT` is set, for the project's
long-run tool. Killed and resumed twice, it prints the same report lines as the uninterrupted run (start B, to
3·10^22 steps). An uninterrupted run without save points reached 2.51·10^25 steps from start A and 2.67·10^25 from
start B with no halt.

## Skipped cells, zero lists, and a bound that does not carry itself (27 December 2026)

This looks again at the open half of the fourth and fifth passes: what property of the tape keeps the halt away from
one round to the next. Everything here is computed, not proved, and the machines stay open. All of it is reproduced by
[`py/skips.py`](py/skips.py). `|` is a skipped cell; the digit `z` is the half-done `00 00`.

**What a halt needs, in terms of skipped cells** (`skips.py table`, 72 cases). A carry that reaches a single skipped
cell, with ordinary digits behind it, never halts in these cases. It rewrites the digits next to the cell, leaves only
digits of value 0 below, and either removes the skipped cell or moves it at least one place up. The only halting case
is a second skipped cell with nothing but a digit `0a` between the two. (Two skipped cells side by side read `11`
directly.) So the question is when two skipped cells can come that close.

**How the run makes and protects them.** When a round ends on a digit of value 1, that digit becomes `z` with a skipped
cell behind it, the digits passed with value 2 stay as digits of value 0, and those passed with value 0 disappear. While
the digit before the skipped cell is `z`, a second one next to it is not made. In place j (the sea is place 0) the `z`
becomes a `c` after about 3^j ticks, and the carry reaches the skipped cell after about 2·3^j. The danger is a round
that ends between these two times.

**Tapes whose digits are all 0 do not halt, for any sea tried** (`skips.py zero`). Both separate runs pass through such
a tape early: this machine at step 64 (sea 3, tail `0a 0c`) and `1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---` at step 192
(sea 6, tail `0a 0a 0c`). None of 182,000 random tapes of this kind (sea 4 to 1,500 pairs, 1 to 10 digits, widths 0 to 8)
halts within 8 resets. That is a cleaner statement to prove than one about the real tails: *a tape with a pure sea, digits of value 0 and
a top digit of value 2 never halts, whatever the lengths.* It would settle all three machines. It
also corrects the reading of the second pass that short seas are what halts: a short sea is harmless when the digits
start at 0, and the halts seen there come from digit values that a sea of that length would not have produced.

**The bound** (`skips.py law`). In 900,000 resets of each start, to a main sea of 1.15·10^7 pairs, the smallest value of
n/3^j over the digits of value 1 in place j (n the main sea) is the same at every scale: 2.05 to 2.6 for start A.
Start B has the same values with one exception, a digit `0b` in place 9 at n = 29,904, where the ratio is 1.52. So "n is
at least 2·3^j" is a rule of start A in this range and not a law of the table. New top digits appear from n = 0.34·3^j on.

**The bound does not carry itself** (`skips.py step`). Take real reset tapes of 700 to 3,000 pairs, redraw the low
digits at random and the other widths too, and keep those inside the bound (and with the top place below 3n): of 210,000 none
halts within the round, but 3,021 (1.4%) are outside the bound at the next reset, for example `1071: 5b 2b 0a 1c 1a 0a
0a 0c` going to `1072: 0a 3a 4c 1c 1b 0a 0b 1c`. In the examples printed the counter gains almost the whole sea n in one round and loses no
place. In the real run that is balanced by later rounds that drop places, and which rounds do so depends on the lowest base-3 digits
of n. So the missing invariant has to join the size of n, the top digits and the lowest digits of n.

## One inequality that almost carries itself (27 December 2026, second pass)

The section above asks for a property that joins the main sea, the top digits and the widths. This is a candidate.
Everything here is computed, not proved ([`c/ratio.cpp`](c/ratio.cpp)); the machines stay open.

Call a reset tape *clean* if it is `0 A>(10)^n` and digits on one grid: no skipped cell, no half-done digit, low digit
`0a`, top digit of value 2. For the digits below the top, with widths w_i and values d_i, put

    V_i = sum of d_j 3^j over j <= i,        S_i = n + sum of w_j 3^j over j < i,

so V_i is the number the counter shows up to place i, and S_i is the main sea plus the gaps below place i, each
weighted by its place value: about the number of ticks one round can feed into those places. The *ratio* of the tape is
the largest V_i/S_i over the digits that are not 0.

- *Ratio at most 1 never halts, as far as tested.* 9,673,950 random clean tapes of ratio at most 1 (seas 4 to 5,000
  pairs, 1 to 11 digits, widths 0 to 30, six in ten drawn to sit just below the bound) were followed for 30 or 60
  resets. None halts. This contains the tapes with all digits 0 of the section above (ratio 0), so it settles all three
  machines if it is true for every length.
- *It almost carries itself.* Of the 112,975,456 clean reset tapes met on the way, 263 have a ratio above 1 (largest
  1.77): 262 two resets after the start and one three resets after it. Later clean tapes were all back at or below 1.
  Example: `9: 0a 4a 0c 1a 7a 0c` goes to `17: 0c | 0a 0b 6a 0c` and then to `18: 0a 0c 0c 6a 0c`, ratio 24/18.
- *The bound is not far from the truth.* In a second test of tapes with ratio up to 1.35, followed for 4 resets, none
  of 89,516,092 below 1.2 halts; the lowest ratio that halts is 1.2146 (`4: 0a 27b 0a 0c 2a 0b 11a 30c 0c`), 34 halts
  in all.
- *The real runs keep it with room to spare.* From the zero tapes `3: 0a 0c` (this machine at step 64) and `6: 0a 0a 0c`
  (`1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---` at step 192), none of the 100,394 and 100,546 clean tapes in the first
  300,000 resets is above 1; after the first 100 resets the largest ratios are 0.79 and 0.83.

This differs from the bound "n is at least 2·3^j" above by counting the gaps: a digit far up may be nonzero over a short
main sea if a wide gap below it fed it. That is why redrawn widths broke the earlier bound and do not break this one.

**Where the inequality comes from.** One round makes it true, whatever the tape was before.

- From random clean tapes of any ratio up to 1,000, no clean tape one reset later is above 1 (two runs, 16 million clean tapes in
  8 resets). The exceptions are again the ones two resets after the start, and a few after three or four.
- The reason, read off the rules (not proved): the marker goes through the whole digit list in a round, and every digit it passes
  is absorbed or becomes a digit 0. What the new list shows was counted by the inner marker while it moved through the
  leftmost sea, one tick a pair, so it cannot exceed the length of that sea and the gaps it went through.

**The machine cleans up its own tape** ([`c/junk.cpp`](c/junk.cpp)). Of 8,530,700 tapes `0 A>(10)^n` with a completely random tail
(1 to 40 pieces: digits, seas, loose cells), 3,044,107 halt, and all of them within the first 8 rounds: 2,729,648 in round 1, then
231,644, 69,908, 10,732, 1,905, 231, 34 and 5. The other 5,486,593 are still running after 40 rounds or 3,000,000 single steps. Late halts
need long tails. So a halt needs damage that is still being worked off; the runs from blank tape start with none.

**Local patterns.** From round 8 on, 1,453,212 different tapes of such runs were cut into digits with widths 0, 1 and "2 or more". Drawing new tapes
from the windows of W neighbouring items seen there, and keeping (S_i - V_i)/3^i at least as large as the smallest value seen for
the same window, 145 of 30,000 tapes halt for W = 3, 18 for W = 4 and 1 for W = 5. All of those looked at have a digit `0a` or `1a` right before a
skipped cell in the wrong place: allowed behind a tail that starts with `0c |`, fatal in a first stretch such as `0a 1b 0a |`. That is
a condition for a finite automaton. The set is not closed as it stands: 15 to 25% of the drawn tapes give a tape outside it one round
later, mostly by a small amount below a bound, since the smallest values seen are not the true minima.

The next section turns this into one set of tapes.

```sh
g++ -O2 -o ratio holdouts/1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/c/ratio.cpp
./ratio 11 420 300 9 1.0 60; ./ratio 12 420 5000 11 1.0 30          # ratio at most 1 (7 minutes each)
./ratio 13 420 100 8 1.35 4; ./ratio 14 420 2000 10 1.35 4 50       # where halts begin
./ratio 21 60 100 8 1000 8; ./ratio 22 60 5000 10 1000 8 200        # any ratio
g++ -O2 -o junk holdouts/1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/c/junk.cpp
./junk 1 100 30 8 40; ./junk 2 100 1000 14 40; ./junk 3 100 200 25 40; ./junk 4 100 100000 40 40
```

(The runs stop after a set time, so a repeat gives slightly different totals.)

## A set of tapes that every member comes back to (27 December 2026, third pass)

Computed, not proved; if it is proved, all three machines never halt. [`c/turnset.cpp`](c/turnset.cpp) defines the set and tests it.

Take the tape whenever E reads a 0 and the cells right of the head are `1` and a clean digit list (seas, digits 0, 1, 2, top digit 2). The set asks
for three things:

- *Shape.* Left of the head stand seas `(10)^k`, k at least 1, with breaks between them: walls `11`, and the marks `0`, `1`, `011`. A mark comes only
  behind the first sea or behind a wall. The left side ends in `1`, `11` or `111`. (A few limits on small seas are in the program.)
- *Parity.* Left of every mark, the number of pairs `10` plus the number of walls is even.
- *Inequality.* Let D be the sum of the seas from the head back to the first mark, each divided by 3 for every wall between it and the head.
  For every digit that is not 0, the number the counter shows up to that digit is at most D + 1, D or 0, by the ending `1`, `111` or `11`.

What was tested:

- 32,000,000 random tapes of the set (up to 5 seas of up to 300 pairs on the left, up to 7 digits on the right, two thirds of them filled up
  to the bound): every one is in the set again without halting, 99.7% of them at the very next digit list and the rest later (at most 543
  digit lists).
- The first 400,000 steps of the three starts A, B and D: all 5,164 tapes with a digit list are in the set.
- 1,076,130 different tapes with a digit list from runs that start with all digits 0: 959 are not in the set.
- The conditions matter. In earlier versions of the same test, 0 to 2 of 1.5 million tapes halted without the parity rule, and 2 of 36 million with
  a D that also counts seas beyond the first mark.

To never halt it is enough that every tape of the set comes back to the set, so the set need not be closed step by step. *What is missing*
is the proof of that return for all lengths. The returns at the next digit list look like local rules of the kind in `lean/TickRule.lean`; the long
ones run through many digit lists and need an induction.

```sh
g++ -O2 -o turnset holdouts/1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/c/turnset.cpp
./turnset 1 8000000 6; ./turnset 2 8000000 20; ./turnset 3 8000000 60; ./turnset 4 8000000 300    # up to 10 minutes each
```

## The same set at every turn, with two short digits (27 December 2026, fourth pass)

Computed, not proved. [`c/shiftset.cpp`](c/shiftset.cpp) extends the set of the third pass from the clean digit lists to every turn with R = `1...`,
that is, also to the tapes in the middle of a carry that were read as "skipped cells" and half-done digits before.

- *Reading.* Almost all of these tapes are clean lists again if two short digits are allowed next to `0001`, `0011`, `0010`: `m` = `000` and
  `n` = `001`. A short digit shifts everything behind it by one cell. Of 516,618 different turns collected from the runs of set members, 3 have no
  such reading and 0.2% need a `0000`.
- *Before the first short digit* the inequality of the third pass holds as it stands: 254 of the 516,618 turns break it.
- *Behind a short digit* a digit 1 or 2 needs enough sea between it and the previous short digit (or the head): with the short digit at place j and
  the digit at distance k from it, G, the sum of w_i 3^(i-j) over the places in between, is at least 3d for k = 0, 3^(k+1) for a 1 and 3^(k+1) + 4
  for a 2 farther away, up to a constant of at most 2 that depends on `m` or `n` and on the ending of L.
- *Parity.* The pairs `10` and walls in L plus the digits 1 before the first short digit are odd in number before `m` and even before `n`, and the
  other way round if L ends in `111`. The program asks this only where the data are nearly free of exceptions (see its header).

What was tested:

- 10,500,000 random tapes of the set, 6,467,536 of them with a short digit: all come back, none halts. 8,694,267 (83%) are in the set at the very
  next turn with R = `1...`, the rest at most 1,517 such turns later.
- 495,962 of the 516,618 collected turns are in the set, and 1,411,908 of 1,488,063 turns from runs that start with all digits 0.
- The conditions behind a short digit matter. Earlier versions without the sum G, or with a G that counts L, let 5 to 50 of about 11 million tapes
  halt, nearly all with the word `0 1 000 0011` or its other readings (a 1 directly behind a short digit whose own sea is one pair).

*What is missing.* The set is not closed under one turn. Most of the 17% that leave it do so in a few ways: a short digit right at the head is used up
and L ends in a wall sequence with the wrong parity, or the seas behind it are one unit too short. It is not close to closed
either: of 30,000 random members only 3,354 (11%) stay inside for 300 turns in a row. A set closed under one turn would make the proof a
finite list of sweep rules plus an inequality for each; that is the version to look for before writing Lean.

```sh
g++ -O2 -o shiftset holdouts/1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/c/shiftset.cpp
./shiftset 1 3000000 12 0; ./shiftset 2 3000000 40 1; ./shiftset 3 3000000 9 3; ./shiftset 4 1500000 100 2    # up to 10 minutes each
```

## One condition at the start of a round (27 December 2026, fifth pass)

Computed, not proved; if it is proved, all three machines never halt. This replaces the longer lists of rules of the third and fourth pass.
A *round* starts when E reads a 0, everything to the left is blank and the cell to the right is `1`. The right side is then a digit list. The set:

- the digits are zeros, then at most one short digit m = `000` with at least one pair `01` before it, then any digits 0, 1, 2, and the top digit is 2;
- let m stand at place k and let G = w_k + w_(k-1)/3 + ... + w_0/3^k be the sea up to m in units of that place. Every digit 1 or 2 that stands
  at place k + 1 + j below the top has G >= 3^(j+1).

What was tested with [`c/roundset.cpp`](c/roundset.cpp):

- 1,200,000 random tapes of the set, 206,274 of them with a digit 1 or 2 below the top: all are in the set again at the start of a later round, none halts.
  81% are back after one round, 97% after two, all within 7.
- 7,644 tapes where the inequality is tight, all of some small shapes: all are back within 4 rounds, none halts.
- 300,000 random tapes that break only the inequality: 419 halt before they come into the set. So the inequality is needed in some form.
- The run from the blank tape (A) is in the set at step 6. In its first 3·10^9 steps, 421 later round starts are in the set and 20 are not.

*Why it should carry over.* (An argument, not a proof. (10)^k is written k.) One digit hit acts on the left side alone, computed on examples:

- `a 0 b` becomes `a+1 0 b-1` and the head comes back in state A; with b = 0 it becomes `a+1`, less its last 0, and the head comes back in state F.
  So a mark 0 is a countdown, and the number v on the right goes up by one with each hit.
- When the countdown ends, F stands at the lowest digit d of v, after a sea n. If d = 0, the digit turns into two more pairs: n becomes n + 2 + w and v
  becomes v/3 + w, with w the next sea. If d = 2, it turns into a wall `11`: v becomes (v-2)/3 + w and a new sea w starts. At the blank end the
  whole left side is read as the next list, all zeros. If d = 1, `0011` turns into `1000`: that is where m comes from, with u = (v-1)/3 behind it.
- S, the sea so far in units of the current place, goes to S + 2 + w or S/3 + w in the same steps. So v <= S is kept, and when m is made,
  G >= v = 3u + 1. That is at least 3^(j+1) + 1 for every digit of u that is not 0.
- In the next round G hits are available at m, and about 3^(j+1) hits are enough to carry through the digit at distance j. After that u is all zeros
  and v counts hits only, so v <= S holds again.

*What is missing.* The last point for every u and every choice of seas, and the few rounds that start outside the set: nearly all of them differ
only in the last two or three digits, where the list grows at the blank end.

```sh
g++ -O2 -o roundset holdouts/1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/c/roundset.cpp
./roundset 1 700000 60; ./roundset 2 500000 200; ./roundset loose 3 300000 60; ./roundset orbit 3000000000      # about a minute each
for a in "3 2 0" "4 1 0" "5 0 0" "6 0 0" "2 4 0" "3 1 1" "4 0 1" "2 3 2"; do ./roundset tight $a; done
```

## The machine as one map on words (27 December 2026, sixth pass)

The head enters a word from the left in state A and comes back out in state D. Write e(x) for the word it leaves in place of x (0s follow for
ever). These nine rules are the whole machine; `Ev.sound` in [`lean/RoundRules.lean`](lean/RoundRules.lean) proves each of them for every tape:

| word | after the visit | word | after the visit |
|---|---|---|---|
| `000` x | `001` x | `1000` x | `0101` e(x) |
| `0011` x | `0010` x | `101` x | `01` e(`1` e(x)) |
| `01` x | `01` e(x) | `10011` x | `01000` x |
| `0010` x | `0001` e(x) | `10010` x | `01` e(`001` e(x)) |
| `11` x | the machine halts | | |

A round starts with a blank left side and the word `1`x on the right. It ends at the next such start, with the word e(`1`x) (theorem `round`).
The runs from blank tape reach their first round start at step 5 (state A, x = `001`), 13 (state B, x = `01001`) and 0 (state D, x blank):
`start_A`, `start_B`, `start_D`. So all three machines run forever if there is a set of words that holds these three, and with every x a
defined e(`1`x) (`never_halts`). The question is now about this map alone. `py/wordmap.py rules` compares the map with the machine on random words:
48,769 rounds, 12,986 of them halts, no difference.

*The condition in these terms.* The left column says that e adds one in base 3. "g hits are enough for x" means: read x from the left with g hits in hand;
a pair `01` adds a hit, a digit `0001` divides the number by 3 (rounded down), any other digit or a single `1` is replaced by e of the rest until it is
`0001`, each time for one hit; and the hits never run out (a top digit `001` is left alone). A round start x should satisfy this with g = 0.

*One round from an all-zero list.* Let Z be a list of `01` and `0001` only, blank or `001` at its end, and v >= 0. Then v hits are enough for
e(`1` e^v(Z)). (An argument on paper, by induction on Z, and checked for 400 random lists with v = 0..39. Not yet in Lean.) For Z = `0001` Z' and v = 3q the word is `0101` e(`1` e^q(Z')). For
v = 3q + 1 it is `01000` e^q(Z'), and for v = 3q + 2 it is `01` e(`001` e^(q+1)(Z')). In the last two cases what is needed is that 3q hits are enough for
e(`001` e^q(Z')). If Z' starts with `01`, followed by Z", this word is `0001` e(`1` e^q(Z")), which is the claim again with q; if Z' starts with `0001`, one goes on to
the next digit in the same way, with 3p + 2 hits for e(`0` e^p(..)) as the only other form. So a round from an all-zero list ends in a word that satisfies the condition.

*The condition is not closed.* `py/wordmap.py gap` prints an all-zero list whose second round start breaks it; the third satisfies it again.
About 1 in 2,000 random all-zero lists do this. The reason is one form, e(`00101` x) = `0001` e(`1` x), met when a carry crosses two zeros with no `01` between them: both pairs `01`
are used up without giving x a hit. No halt followed in 5 million rounds from random all-zero lists, and the three runs from blank tape satisfy the
condition at each of their first 170 round starts.

*A looser condition.* The condition asks for more than safety needs. Two things may be allowed: digits that stay, if the hits in hand cover the number
they show, and a mark (`0000` or a single `1`) that stays unfinished, if the number behind it is at most 4. Both were read off from the exceptions. At the round starts from random
all-zero lists, with short gaps chosen so that the lost pairs are common:

| condition | round starts | not satisfied |
|---|---|---|
| as above | 3,037,800 | 149 |
| digits may stay | 3,037,800 | 3 |
| and a mark may stay before a number up to 4 | 2,344,200 | 1 |

No start halted. This is still not a closed set. Among random words that never came from an all-zero list, some satisfy the looser condition and halt
(for example 7 pairs and then `000000100100011`), so it also needs a statement about which words can occur.

*How much room there is.* At 281,120 such round starts, 0, 1 or 2 pairs were taken from every run of pairs `01`: none halted within 6 rounds. Cutting only the first run
to 1/2, 1/3, 1/4 or 1/5 of its length: none halted either. At 1/6, 38 did. So a lost pair here and there does no harm, and a proof may give away a factor of
up to about 5 in the first run. What the proof still has to carry along is the reason why the runs are long enough: the first run is at least the number that the round has counted.

*Where a halt would come from.* The head halts on `11`. A `1` comes to stand right behind a digit `0001` when a word `0011`x is read one cell early, since `0` followed by `0011`x is
`0001` followed by `1`x. One hit at that digit makes it harmless. This happens in a run of digits with no pairs between them, 2, .., 2, 1 from the low end, and a number that shows j twos and then a 1 needed at least
2 * 3^j - 1 hits to be written.

```sh
python3 holdouts/1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/py/wordmap.py rules 20000     # then: zeros 400, orbit 170, gap, loose 4000, cut 1500 (up to a minute each)
```

## A number carried with every mark (27 December 2026, seventh pass)

Behind a pair or a digit, a round acts on the rest of the word in a simple way: some hits e, then at most one event. With m = `000`, n = `001`, `!` = a single
`1`, s = `01`, and a, b, c = `0001`, `0011`, `0010` the events are R(x) = e(`1`x), D(x) = e(`001`x), F(x) = e(`0`x). They pass through a word like this
(compared with the map in 321,360 rounds, no difference):

| next token | R | D | F |
|---|---|---|---|
| s x | s R(e(x)) | a R(x) | D(x) |
| a x | s s R(x) | a D(x) | n s x |
| b x | s m x | a s R(x) | b `!` x |
| c x | s D(e(x)) | a s F(x) | b `0` x |

So D and F at a pair lose a hit, and new marks (m, b`!`, b`0`, n) are made only at the places where an event stops. The machine halts only by R at a `!`, that is by D(b`!`x), F(s b`!`x)
or R(a`!`x).

*The statement.* [`c/marknumber.cpp`](c/marknumber.cpp) reads a word from the left and keeps the fewest hits that can come before each kind of event. It
also works out how many pairs must still arrive in front of a place before the number behind it is safe. A round start is accepted if that number is 0 for the whole word.
If the hits can run out at a mark that is not finished, the word that the event leaves is examined in the same way, two events deep.

| tested on | number | result |
|---|---|---|
| round starts from random all-zero lists | 1,395,636 | all accepted |
| the first 170 round starts of each of the three runs from blank tape | 510 | all accepted |
| random words that are accepted | 322,053 | none halts in the next round, 13 are no longer accepted after it |

The looser condition of the sixth pass still let in words that halt at once; none was found here. It is not a proof either: the set is not closed, because of those 13.

*What is argued, on paper only.* When every mark in the word is finished, that is, when it is read as pairs and digits, one hit and each of the three events pass
the statement on, for each of the tokens in the table. The case that is open is an event that reaches a mark before it is finished: R(m x) = s s e(x), D(m x) = a e(`00`x), and the same for n, `!` and b`0`.
Looking further ahead does not close it: with four events instead of two, 12 of the 13 exceptions remain. In the one exception
followed by hand the lost word asks for a safe D at m in front of `0011`, a D that the bounds do not exclude; that word itself ran for 300 more rounds. So the statement gives
too much away there: it keeps the fewest hits before each kind of event, but not which event comes. A proof needs a rule for this case that does not look ahead.

```sh
g++ -O2 -o marknumber holdouts/1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/c/marknumber.cpp && ./marknumber 1 50 words && ./marknumber 1 50 lists
```

### All short words, and the exact carry

Within one round the carry can be followed exactly: with d = 0, 1, 2 for the digits a, b, c, h hits and then an event at a digit leave (h + d) / 3 hits, rounded down, for the rest
(one more for R if 2 is left over), and the remainder says which event follows. [`c/shortwords.cpp`](c/shortwords.cpp) uses this and tests every short word instead of random ones.

*How many pairs a word needs* (`pairs 13 150`). For each of the 2,047 words t of up to 13 cells that do not start with a pair, (`01`)^k t was run for 12 rounds, k = 0..150. For 935 of them the
largest k that halts is at most 16. The other 1,112 halt for at least 147 of the 151 values of k. Nothing lies between. Digits alone are safe for every k up to three digits. With four digits the largest k that halts goes up to 11 (c b b b),
with five up to 47 (c b a b b), and only a few k halt for each word (at most 6 of 301).

*A condition without look ahead* (`test 15 16`). At each place it asks for a number: a pair pays 2, a digit d costs 3d and multiplies what is needed behind it by 3; a mark is fine if the number behind it is small against the hits
that it gets in this round, and if these do not finish it, that number must be 0. All 30,000 round starts tested from all-zero lists satisfy it. Of the 50,160 words with up to 15 cells behind a
first run of 1 to 16 pairs, 17,293 satisfy it: none of these halts in the next round, 28 lose it. The shortest are s c z c, s s c c a and s z z s z `!`.

*What is missing.* In the all-zero lists tested, the only event that had to be allowed at an unfinished mark is R at m or n; forbidding D and F there cost no round start. Fitting the 18 constants of the condition by a random search removed every exception up to
14 cells, but at 16 cells at least 22 of about 18,000 words were still lost. So no choice of constants tried closes the set. The words lost end in a single b or a single mark deep in the counter: after an event at an
unfinished mark the number behind it grows by one, and the condition has no price for that which is right at every depth. The three machines stay open.

```sh
g++ -O2 -o shortwords holdouts/1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/c/shortwords.cpp && ./shortwords test 15 16 && ./shortwords pairs 13 150
```

## Rounds as letters that pass through the cells (27 December 2026, eighth pass)

The word map e has nine local rules (sixth pass). A round x -> e(1x) can be read from left to right: something enters the word, rewrites the cells it passes and moves on. What can be under way is one of eight
letters, each standing for a map on the rest of the word: e, R = e(1x), D = e(001x), F = e(0x), and, inside a digit only, e(00x), e(10x), e(100x), e(1001x). So a run is this: the letter R is sent in again and again, and every
cell reads the letters one after the other and hands letters on.

Let S_k be the endless stream of letters that arrives at cell k, for k beyond the start word. S_(k+1) depends on S_k alone, and the machine never halts exactly when all S_k are defined. Time has gone from the picture: one stream
holds all rounds at once.

**The streams are short.** Write a stream as blocks (h, E): h letters e, then one letter E other than e. In every case seen, S_k is a short list of blocks followed by one block (h, R) repeated for ever. After H = 1000, that is (1000 R)(1000 R)..., the next streams at the cuts are

```
 334D 1001R 1001R ...
 111F  334R  334R 1004R ...
  37R  111D  335R 1005R ...
  13D  111R  112D 1006R ...
```

The first block is divided by 3 at each step (4 cells). A block behind R is passed on almost unchanged, a block behind D or F is divided by 3 as well. [`c/letterstreams.cpp`](c/letterstreams.cpp) does one step in constant time per block:

- `check 200`: the streams of the three starts agree with a plain letter-by-letter run of 200 rounds on the first 401 cells.
- `run 300000`: about 964,000 cells for each of the three starts, no halt; the list never has more than 12 blocks.
- `far 800 1500`: 800 streams (H R)(H R)... with random H up to 3^30, 1,500 steps each: no halt, at most 14 blocks. A Python version did 23 million such steps with H up to 3^40: no halt.

**What the counts look like.** In these runs the count behind a block (h, R) is at least h - 3, unless that block is the first one, and behind (h, D) or (h, F) it is about 3h or more (at least 3h - 4). Two or three places apart the tie is
even closer. Only streams in which a small count follows a large one were seen to halt, such as (126 F)(0 F) or (172 R)(1 R).

**What stops a proof.** One would like a rule "h' >= h - c behind R, h' >= 3h - c behind D and F" with constants that one step carries over to the next stream. `words SEC LEN` starts from the constants seen in real runs, makes random lists that just
keep the rules, leaves out those that halt within 20 steps, and enlarges a constant whenever the next list needs it.

- Rules on neighbours only (`LEN` 1): the constants grow past 50 in 8 minutes, as large as the counts tested. No use when small counts are allowed; for large counts alone they do settle (tenth pass).
- Rules on blocks up to three apart (`LEN` 3): much slower growth (3 to 20 for a pair R, R; 1 to 5 for R, F), but it had not stopped after 11.5 million lists.
- The reason is visible in the lists: a run of small counts behind a large one stays small while the large one grows by one at each step. The rules allow long runs of that kind; none of the real streams seen has them.

So a closed statement needs a bound on such runs of small counts as well. None is proved, and the three machines stay open. The step from one list to the next is proved in Lean (next section); the tie between the counts is not.

```sh
g++ -O2 -fopenmp -o letterstreams holdouts/1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/c/letterstreams.cpp && ./letterstreams check 200 && ./letterstreams run 300000 && ./letterstreams far 800 1500 && ./letterstreams words 25 3
```

## The list of counts in Lean (27 December 2026, ninth pass)

[`lean/ListRun.lean`](lean/ListRun.lean) proves the step from one list of letters to the next, together with the machine steps it stands for.

- `go` sends one letter through a few known cells and returns the new cells, the letters handed on, and the steps made there. `go_sound` proves it from the nine rules.
- `many` sends h letters e at once through cells that are base-3 digits or pairs 01: a digit d becomes (d + h) mod 3 and hands on (d + h) / 3 letters. It counts 4 steps per letter and digit, which is less than the machine makes.
- `Zs.copies` handles the repeated block at the end of the list: once one copy leaves the cells unchanged and hands on exactly one block, all copies do.
- `run_sound`: start with n rounds, follow the list from cells to cells until it is empty. If the count is then C, the machine makes at least C steps without a halt.

With 320 rounds the kernel alone gets past 10^9 steps ([`lean/ListBlank.lean`](lean/ListBlank.lean)); with 2,100,000 rounds `native_decide` gets past 10^21 ([`lean/ListLong.lean`](lean/ListLong.lean), about four minutes with `check_big.sh`). The count grows a little faster than
the cube of the number of rounds: 4.3&middot;10^10 for 1,000, 5.8&middot;10^13 for 10,000 and 7.9&middot;10^16 for 100,000 rounds from blank tape in state D. All three holdouts with this table are covered; the other two by renaming the states, one of them in a mirror.
These are bounded runs: the question stays open.

## Ties between neighbouring counts (27 December 2026, tenth pass)

The eighth pass looked for rules that tie a count to the one before it and found that the constants keep growing. [`c/ties.cpp`](c/ties.cpp) separates large counts from small ones. All of this is testing, nothing here is proved.

**For large counts the ties settle.** Behind the front pair of the list the tie is h' >= w h - t, with w = 1 behind R, w = 3 behind D and F, and

| t | next R | next D | next F |
|---|---|---|---|
| behind R | 3 | 2 | 1 |
| behind D | 3 | 2 | 1 |
| behind F | -1 | -1 | -1 |

`large 3000000 1000` makes lists whose counts are all at least 1,000 and that only just keep the ties. The constants start from real streams; the last change came at list 23,420 of 3,000,000, and no list halted at the next step. So the growth seen in the eighth pass comes from small counts.

**With small counts, lists that keep the ties almost never halt.** `small LO HI BLOCKS SLACK` tries every list of that many blocks whose next counts are the least the tie allows, plus 0 to SLACK, for 60 steps:

- 5 blocks, first count 0 to 12, slack 0 to 2: 2 of 255,879 lists halt, both with first count 1, such as (1 R)(1 D)(2 D)(4 R)(4 F).
- 6 blocks, first count 3 to 14, slack 0 or 1: none of 279,936.

The halting lists seen all lead to (1 R)(0 F)(1 R)(0 F) close behind the front, where the tie behind R allows the count 0. The list before it has (1 D)(2 D)(4 R)(4 F) in that place.

**Adding a list of allowed small patterns is not enough so far.** `windows SEC N K STEPS SEED` keeps the ties for counts of K or more and, for smaller ones, allows only runs of N blocks seen before, first in real streams and then in what the random lists turn into. Each run took a minute:

| N | K | runs of N blocks, real streams | at the end | lists | halts |
|---|---|---|---|---|---|
| 4 | 8 | 2,320 | 25,167 | 2,261,737 | 1 |
| 4 | 8 | 2,301 | 23,453 | 1,745,842 | 0 |
| 5 | 8 | 3,866 | 49,463 | 1,782,271 | 0 |

The ties behind the front pair never had to be widened; those of the front pair were. The one halt is (0 W)(1 D)(2 D)(4 R)(4 F)(25 D), so with N = 4 the set grown this way contains a halting list and is no invariant. With N = 5 no halt turned up, but new runs were still being added at the end.

An exhaustive version was tried as well: for each run of blocks, every state of the cells that can go with it, instead of random lists. It did not close with up to 8 blocks and 5 to 11 letters e remembered. With 1 to 4 million states it still reached the halting pattern, because a longer past had been forgotten. A proof would need a reason
why (1 D)(2 D)(4 R)(4 F) never stands right behind a small front, not only a longer memory.

```sh
g++ -O2 -fopenmp -o ties holdouts/1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/c/ties.cpp && ./ties large 3000000 1000 && ./ties small 0 12 5 2 && ./ties small 3 14 6 1 && ./ties windows 60 4 8 8 1 && ./ties windows 60 5 8 8 3
```

## Lists that start large, and why a finite set of fronts is not enough (31 December 2026)

This continues the tenth pass: lists of blocks (h,E), with the tie h' >= w h - t behind each block. All of it is testing, nothing here is
proved, and the three machines stay open. The *front* of a list is everything up to its last count below K.

**Lists whose counts are all at least 5 were never seen to halt.** [`c/liststarts.cpp`](c/liststarts.cpp) `start` makes lists that only just keep the ties,
with every count at least M, and follows them for 80 steps (120 for M = 1,000):

| M | blocks | lists | halts |
|---|---|---|---|
| 5 | up to 14 | 86,691 | 0 |
| 20 | up to 14 | 54,062 | 0 |
| 100 | up to 14 | 56,367 | 0 |
| 1,000 | up to 27 | 25,183 | 0 |

So the halting lists of the tenth pass need a small count from the beginning. A proof could start from this set, but it has to follow the lists while their front counts run down.

**The three real runs show few fronts.** With K = 5, the first 5.4 to 5.9 million steps of the list show 97, 88 and 85 different fronts (`fronts`; starts D, A, B). The last new one
appears in the first four fifths of the run, and no front has more than 3 blocks.

**The ties alone do not keep the front short.** When all counts are huge, only their sizes matter: a count that passes k digits is divided by 3^k. [`py/limitlists.py`](py/limitlists.py) follows this limit with every remainder
allowed.

- No halt is possible right behind a huge count, at any of the 228 states of up to 14 cells (`halts 14`).
- If T is the last count, in front of it there can be a run of counts of size T/3, and one step can make that run one block longer: 500 blocks after 500 steps, with no end (`runs 15`). So nothing in the sizes and ties
  bounds the number of blocks of one size. In the real runs the base-3 digits of the counts keep such runs short.

**No single constant ties a count to all later ones.** Between blocks two or more apart, `pairs` looks for the least c with h_j >= W (h_i - c) - t, W the product of the weights in between. The neighbour ties settle at once at the
values of the tenth pass. The largest c, for R before R, is 9 for lists of up to 7 blocks, 46 for 22 and 62 for 42 (still rising there): each R in a row may lose 3, so a long run may fall from a large count to a small one.

*What this rules out.* A closed set made only of finitely many fronts and the neighbour ties, or of one constant for all distances, looks out of reach, because runs of any length have to be allowed.
A proof needs either a rule for falling runs of any length, or the digits of the counts.

```sh
g++ -O2 -fopenmp -o liststarts holdouts/1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/c/liststarts.cpp
./liststarts start 5 12 80 25 1; ./liststarts start 1000 25 120 25 2; ./liststarts fronts 1 5 25; ./liststarts pairs 20 25 1     # 25 seconds each
python3 holdouts/1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/py/limitlists.py halts 14     # then: runs 15
```

## Pages

- [`pages/holdouts/1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/explainer.html`](../../pages/holdouts/1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/explainer.html)
- [`pages/holdouts/1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/proof-status.html`](../../pages/holdouts/1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/proof-status.html)



## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/lean/check.sh
holdouts/1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/lean/check_big.sh   # no halt in 10^21 steps, about 4 minutes
gcc -O2 -o mrun holdouts/1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/c/mrun.c && ./mrun 1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB--- 2 1000000000000000
gcc -O2 -I tools/c -o sstat holdouts/1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/c/sstat.c && ./sstat 1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB--- 100000000
python3 holdouts/1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/py/passes.py rules      # then: digits, lists, marker, resets, windows, samerun, counter, inner, long, merge, ceiling, cleaning, closure, bulkcheck, far
python3 holdouts/1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/py/skips.py table      # then: zero 5 55, law A 300000, law B 300000, step 5 50 (about a minute each)
```

## Later

- Decode the tail exactly: which words are the base-3 digits, and the rule for a carry.
- From that, the marker's start position after each reset, and whether E can ever meet `1 1` (the F1 halt).
- The twin `1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---` probably has the same proof.
- BECv1 and IndBEC (5 December 2026): BECv1 fails at its binary carry rules (`HL2`, `HL4`, `HE0`) for this table, and no
  binary counter of that shape exists here. The time limit was its start goal simulating forever. The counter is ternary
  and matches the four digit rules of IndBEC's `side_3ary_Pos_inc_rule`, but it wraps from `T d2^k` to `T d0^(k+1)`, so the
  rule's top-end clauses fail. See [`tools/busycoq_templates/bec/`](../../tools/busycoq_templates/bec/README.md).

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---`](../1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---/README.md): rename A→E, B→A, C→B, D→C, E→D, F→F; it is this table started in state B
- [`1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB`](../1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB/README.md): rename A→C, B→E, C→F, D→A, E→B, F→D and exchange left and right; it is this table started in state D, in a mirror

<!-- end of related machines -->
