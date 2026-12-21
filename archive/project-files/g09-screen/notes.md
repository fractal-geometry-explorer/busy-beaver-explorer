# G09 screen: "blocks + finite tail" recipe on the 17 baseline machines

Worktree /home/user/wt-a (branch g09-a). Scratch: /tmp/claude-0/g09/screen/ (dump.c, comp.py, comp2.py, soup.c).

## Method of the first pass (all 17 machines)

`dump.c`: plain simulation from blank tape, 1e10 steps; after each threshold 1e6 * 2^k the tape is dumped at the
first new leftmost cell and the first new rightmost cell.  `comp.py`: greedy tandem-repeat compression (word length
<= 40, at least 3 copies).  Per snapshot: `len` (visited cells), `raw` (cells in no repeat), `reps` (number of repeat
tokens), `bigfrac` (largest repeat / len).  A bounded description shows as raw + reps staying bounded while len grows.
`comp2.py` repeats this with word length <= 400 (snapshots at 2e9, and time series 1e7 * 3^k for three machines).
Control: on the solved machine 1RB0RD_1RC0LF (two blocks + tail) the tool gives raw <= 31, reps <= 14 at every
snapshot up to 4e9 steps.

Numbers below are `len / raw / reps` at about 1e6, 6.4e7, 4.1e9 steps (word length <= 40) unless said otherwise.

## Negative results (recipe does not apply as it stands)

### 1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---, 1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---, 1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD--- (family of three)
1141/78/107, 9022/474/798, 72405/3611/6129 (the other two within 20%).  Irregular cells and number of blocks grow
in proportion to the tape (about 5% and 8.5% of len at every snapshot); largest repeat is < 0.1% of the tape; with
word length <= 400 at 2e9 the largest repeat is 72 cells.  No big block at all: the whole tape is the unary list
that the README describes.  Recipe not applicable.

### 1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB
927/76/60, 7475/602/544, 60062/2217/5050.  Same picture: list of pieces `1^a 0 (01)^b` with small a, b all over
the tape, largest repeat 64 cells at 2e9.  Not applicable.

### 1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC
3215/211/361, 23349/1181/1205, 65160/3735/3404 (1.1e9).  One block of period 9 holds 34-52% of the tape (4850 copies
at 2e9) but the rest is a soup that grows with the tape (about 11% irregular cells).  Not applicable.

### 1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB
1379/107/82, 11072/768/675, 87901/6125/5332.  `1^n` is 52-53% of the tape at every snapshot, the other half is
soup growing linearly (7% irregular cells, 6% blocks).  Not applicable.

### 1RB0RC_1LC0RB_1LD0LD_1RA1LE_---0LF_1LB1LF
2160/274/203, 18658/1647/2159, 151010/13174/17703.  The period-20 block (README: the archive word) is a constant 34%
of the tape; the remaining 66% is the frozen non-periodic archive (12% irregular cells).  Not applicable: the
unbounded part is not periodic.

### 1RB1LC_1LA0RD_1LA0LA_---1RE_1RB0RF_1RC0RA
1927/103/48, 15815/228/730, 124771/5416/2713.  With word length <= 400 (left end, 1e7..7.3e9): number of repeat
tokens 187, 213, 488, 728, 1212, 2043, 3555: linear in the tape length.  Largest repeat < 1,000 cells.  Not applicable.

### 1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD
1832/225/93, 14190/1848/799, 114027/14415/6424.  Clean zone (period 7, 31-32% of the tape, plus a period-3 zone of
10%) and a soup that is a constant 58% of the tape (13% irregular cells).  Not applicable.

### 1RB1LC_1LA0RE_0LD---_1LB1LD_1RB1RF_0LA0RB
1630/29/82, 13593/978/237, 114457/2651/647.  With word length <= 400 at the left end (1e7 .. 7.3e9 steps): tokens
248, 288, 431, 610, 486, 658, 998 for len 5288 .. 153282: the number of blocks grows roughly like len^0.4, the
blocks are `(period-11 word)^k` with many different k (1970, 1469, 757, 727, ... at 7.3e9).  A growing list of
blocks, not a bounded description.  Not applicable as it stands (a list machine, like the queue below).

### 1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC (queue)
356/44/15, 1735/97/23, 8741/249/53 (8.2e9: 11502/310/64).  The tape is the queue of blocks `1^n` of the README; the
number of blocks grows without bound (53 at 4.1e9, 64 at 8.2e9) and every block is different.  Not the recipe: it
needs the queue's production rule (tag system), which is a different proof shape.

## Candidates (bounded or nearly bounded description) — work in progress

### 1RB1LD_1RC0LA_1LA0RE_1LB1LA_1RF0RB_---0LB and 1RB1RF_1LC0RF_1LE0LD_1RC0LB_---1RA_1LB1RA: one block + bounded chaotic soup
(Not twins by renaming as far as checked, but the same picture and the same word.)
Tape = one block of the period-10 word `1011011011` (rotations) + a soup of 300-580 cells at the other end
(1RB1LD: soup at the left end; 1RB1RF_1LC0RF: soup at the right end).  bigfrac 0.64, 0.93, 0.99 at 1e6, 6.4e7, 4.1e9;
block count N = 6132 (1RB1RF_1LC0RF, 8.2e9) and 5770 (1RB1LD, 8.2e9), N ~ sqrt(t).
`soup.c` (soup = cells beyond the periodic stretch, once per round trip, first 3e9 steps):
 * 1RB1RF_1LC0RF: 25,819 round trips, soup length min/median/max 265/380/497 after the start, mean per tenth of the
   run 350, 368, 359, 378, 393, 391, 379, 401, 379, 392: no growth visible; 25,817 distinct soups (no soup seen twice,
   apart from the first two trivial ones).
 * 1RB1LD: 24,268 round trips, length 279..577, means 417, 384, 408, 424, 412, 402, 401, 390, 401, 402; all distinct.
So the description is bounded in width but the tail does NOT come from a small finite set in the sample: no cycle in
25,000 round trips.  The recipe (finite tail set / tail cycle) does not apply unless the soup map turns out to be
eventually periodic or to have structure of its own.

### 1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD1RF and twin 1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1RF: few huge blocks, several phases
len/raw/reps: 1532/35/18, 12344/17/16, 96197/91/45 (twin 1411/29/12, 12067/87/46, 100399/59/31): bounded-looking.
Tape at "A at left end": `0 (011)^a (101)^3 (011010110101)^B junk (U)^C tail`, a slowly falling (180 -> 161 over
1e6..3.5e10), B, C huge, U one of several words (period 15 `110110110101010`, period 30, 24, 21 seen), sometimes a
third big block.  From 2.5e8 to 2.3e9 steps (5,368 visits of the left end) the tail right of the period-15 block
takes exactly 118 distinct values and repeats with period 118 visits (every one of the 5,250 re-occurrences at
distance 118): a tail cycle exactly as in the solved machines; per visit B grows by about 1 and C falls.
BUT (plain run to 6e10): when C is used up, other phases follow:
 * 2.5e9 .. 5.7e9: a **doubling cascade** `(10)^20 .. (10)^40 .. (10)^80 .. (10)^163 .. (10)^325 .. (10)^652 ..
   (10)^1304` (7, 9, 10, 10, 11 blocks in successive snapshots, sizes in ratio 2) between B and a block
   `(011011010111)^N` that is being eaten: the number of blocks is logarithmic in the tape, not bounded;
 * 7.1e9 .. 1.1e10: a block `1^14570` being eaten next to a frozen cascade;
 * by 1.77e10 the whole left block has been converted (B 11338 -> 959, new `(110110110101010)^9556`), then phases with
   three big blocks (B +1, C -2, D +1 per visit).
 * Accelerated run (the solved machine's accel.py with two changes: words up to 32 cells in `compress`, and repeats
   with fewer than 40 copies are flattened before re-bracketing so that long words with inner repeats are found;
   scratch copy /tmp/claude-0/g09/screen/m12/accel.py): reaches 2.5e11 steps in about 10 minutes, finds cycle rules,
   and shows the cascade phase again at 2.5e11 (`(10)^19 .. (10)^35 .. (10)^73 .. (10)^2327` next to
   `(011011010111)^59715`).  So cascades are a regular part of the dynamics, once per "super-round" (about x10 in
   time each).
 * The clean zone `(011)^a` at the left end is a **finite resource that changes only at phase changes**:
   a = 180 (1e6), 172 (6e7), 170 (2e9), 165 (2.5e9), 161 (1.8e10), 155 (2.5e11).  In the twin a = 14, 16, 11, 7, 5
   (1e6 .. 8e9).  What happens at a = 0 is not known yet (twin being run with the accelerated simulator).

### 1RB1LB_1LC0LD_---1LD_1RE0LA_0RF1RD_1RA1RE and twin 1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE
Word length <= 40: 1746/121/76, 12982/364/509, 97710/3152/4654 (looks unbounded) but with word length <= 400 the
picture changes: one dominant block of a period-41 word (`0 1^5 0 1^7 (00101)^5 0`-like, 54-59% of the tape: 41, 85,
131, 262, 517, 980, 1730 copies at 1e7 .. 7.3e9), 5 to 13 further blocks of at least 1% of the tape with words of
period 13, 18, 23, 28, 31, 43 (all of the form `1^7 (00101)^k` + separators), and a remainder.  Tokens (left end,
1e7 * 2^k): 178, 262, 182, 248, 289, 117, 262, 311, 300, 1355; cells outside the >=1% blocks: 24%, 20%, 14%, 15%,
13%, 4%, 4%, 6%, 4%, 15%.  The twin has the same numbers within 1% (36,367 vs 36,326 cells in the main block at
2.02e9).  So: not a bounded description (the number of blocks and the remainder fluctuate and jump up, 1355 tokens at
5.1e9), a two-level structure (blocks of words that are themselves `(00101)^k` pieces).  The recipe does not apply
as it stands; a list-of-blocks machine like 1RB1LC_1LA0RE.

### soup machines, continued (1RB1LD_1RC0LA, 1RB1RF_1LC0RF)
 * Is the soup a positional counter?  No.  1RB1RF_1LC0RF, 25,819 soups (once per round trip, 3e9 steps): the common
   suffix (far end) of soups d round trips apart has median 367, 344, 288, 212, 149, 81, 40, 21, 21, ... cells for
   d = 1, 2, 4, ..., 128, 256, ...: after about 100 round trips everything but 21 fixed cells at the far edge has
   changed.  A mixing system of about 400 cells, not digits with carries.
 * `orbit.c`: the plain machine, but the block is cut back to 40 words at every new cell on the block side (state
   hashes identical to the uncut run for the first 12,000 events, with the removed words counted: same word count
   1729 / 1714).  About 3,200 steps per event.  Brent cycle search on (state, all cells outside the block):
   1RB1RF_1LC0RF: no cycle and no halt in the first 1.34e8 events checked by Brent's method (last report: `ev 134217728 steps 433556101242 words 19173976 soup 384 maxsoup 629`; with t = 218 N^2
   that block size corresponds to about 8e16 plain steps; soup never longer than 631 cells; stopped by hand); 1RB1LD: no cycle and no halt in 8.4e6 events (1,198,373 words, about 3e14 plain steps; soup <= 631; stopped by hand).  
   Both gain exactly 1 word per 7 new cells on the block side.
Verdict: bounded width but no finite tail set in sight; the recipe would need the soup's orbit to close, and nothing
suggests it does in reachable time.

### 1RB0RF_0LC--- / 1RB1RE_1RC0RF pair, continued
 * Validation of the modified accelerated simulator on the twin (event: state B at the left end): every one of the
   1,995 events printed in the first 3e7 steps agrees with the plain simulator (1,989 are new-leftmost-cell events of
   the plain run with identical tape; the 6 others are arrivals at the left end without a new cell), and at 17
   checkpoints between 3.0e7 and 1.49e10 steps the plain simulator (`at.c`) gives the same state, head position and
   tape at the same step count (17 of 17).
 * Twin, accelerated to 3.3e12 steps (still running): a = 7/8 (to 3.4e9), 5/6 (6e9 .. 1e11), 3/4 (1.5e11 .. 2.3e12),
   then the left end reads `0 011 001101 (101011010110)^B` (a = 0 or 1) from 2.336e12 on.  a falls by 2 at each
   conversion of the left block.  Cascade phases again at 2.3e12 (blocks `(10)^14, 19, 36, 74, 148, 295, 584, 1170,
   2342, 4685, ...`).
 * What happens when the clean zone is used up?  Experiment (plain C, `runfrom.c`): the twin's configuration at step
   3,368,614,121 (`<B> 0 (011)^8 001101 (101011010110)^7448 ...`, just before a conversion) with the 8 replaced by
   a = 8, 7, ..., 0, then 6e9 plain steps each: none halts.  a = 8, 7, 6, 5, 4 end with a rightward-form zone `(100)^k`
   of 6, 5, 4, 3, 2 copies (so a - 2), a = 3 and a = 2 with no zone or one copy, and a = 1, a = 0 end with a **long new
   zone** `(100)^n` (at least 40 copies in the first 128 cells; the conversion wave itself now writes the zone).
   So running out of the clean zone is not a halt in these 9 samples, it starts another kind of phase, and `a` is a
   third unbounded parameter (this is probably where the 180 copies of the first machine come from).

### 1RB0RF_0LC--- / 1RB1RE_1RC0RF pair: what was saved in the repo (worktree /home/user/wt-a, uncommitted)
 * `holdouts/<M>/py/closure/accel.py` (engine, modified as above), `py/closure/screen.py` (rules | cycle | checkpoints,
   twin also `zone`), `c/at.c` (twin also `c/runfrom.c`); README section "Blocks, tail and phases (accelerated run)",
   corrected sentence about the clean zone (it does not grow), status.json: 3 trusted claims + 1 heuristic (twin: 4 + 1),
   one explainer section `blocks`, check commands.  `lean/check.sh`: ALL CHECKED for both; builders run.
 * 1RB0RF_0LC---: `screen.py checkpoints ./at 3e10 20`: 20/20 up to step 30,001,084,280 (after 6 jumps).
   `screen.py rules 3e13 900`: END at 30,000,000,585,416 steps, no halt, 17 rules (15 x 6 events: B+3, `1^n` -18;
   2 x 498 events: B+249, period-30 block -24), all 17 pass the numeric re-check (with the cell-level comparison; the
   original bracket-level comparison of `selftest` reported 3 false failures after the `compress` change).
   `screen.py cycle`: the 118-visit tail cycle proved: (a, B, C) = (42+3x0, 748+3x1, 190+3x2) -> (a, B+354, C-75),
   708 events.  The engine did not use this rule in the real run only because C was too small for 6 applications.
 * twin: `checkpoints ./at 3e10 20`: 20/20 up to step 100,379,549,403.  `rules 2e12 420`: END 2,321,689,940,690, no
   halt, 3 rules, all pass.  `cycle`: 83-visit cycle with the period-30 block proved: (B, C) = (538+3x0, 89+3x1) ->
   (B+249, C-24), 498 events.  A three-block cycle (83 visits: B+83, C-166, D+75, at 1.0e11) was found but NOT proved
   by the engine (moduli 3, 6, 12 do not fit).  Period-15 phase 1.3e8..6.9e8: 2,400 visits, no tail twice.
   Long chained run (part 1 to step 3,353,402,174,766, restart from the printed configuration, part 2 for another
   10,182,804,197,817,313 steps): no halt up to step 10,186,157,599,992,079 (1.02e16); logs in logs/twin_accel_part*.
   The left end reads `0 011 001101` at 2.3e12 and `0 0111 01101` at 1.2e13 (clean zone used up) and the run goes on.
   `zone`: 9 samples a = 8..0, none halts (see above).
 * Verdict: the best candidate of the 17, but NOT a quick win: >= 3 free counts (a, B, C, sometimes D), several words,
   conversions, a logarithmic cascade phase, tails that do not always cycle.

## Ranking (most to least promising for the recipe)

| # | machine | structure | bounded description | cycle / closed set | halting classes seen | verdict |
|---|---|---|---|---|---|---|
| 1 | 1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD1RF | clean zone + 2-3 huge blocks (words of 12/15/30 cells) + tail <= 200 cells; phases | mostly yes; no in cascade phases (log many blocks) | one tail cycle proved as a rule; no closed set | none (no class computation) | recipe needs extension (3+ counts, cascade lemma) |
| 2 | 1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1RF (twin of 1) | same | same | one tail cycle proved; a phase with no tail repeat in 2,400 visits | none; 9 small-zone samples do not halt | same as 1 |
| 3 | 1RB1RF_1LC0RF_1LE0LD_1RC0LB_---1RA_1LB1RA | one period-10 block + mixing soup of 265-631 cells | width yes, tail set no | no cycle in 1.34e8 events | none | not applicable (chaotic bounded engine) |
| 4 | 1RB1LD_1RC0LA_1LA0RE_1LB1LA_1RF0RB_---0LB | same picture as 3 (same word) | width yes, tail set no | no cycle in 8.4e6 events | none | not applicable |
| 5 | 1RB1LB_1LC0LD_---1LD_1RE0LA_0RF1RD_1RA1RE | dominant period-41 block (55%) + 5-13 mid blocks + remainder | no (117..1355 tokens) | no | - | not applicable (two-level list) |
| 6 | 1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE (twin of 5) | same | no | no | - | not applicable |
| 7 | 1RB1LC_1LA0RE_0LD---_1LB1LD_1RB1RF_0LA0RB | growing list of period-11 blocks | no (tokens ~ len^0.4) | no | - | not applicable |
| 8 | 1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC | queue of blocks 1^n (tag-like) | no (queue grows) | no | - | different proof shape (queue law) |
| 9 | 1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC | period-9 block 34-52% + soup | no | no | - | not applicable |
| 10 | 1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB | 1^n (52%) + soup | no | no | - | not applicable |
| 11 | 1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD | period-7 zone 32% + soup 58% | no | no | - | not applicable |
| 12 | 1RB0RC_1LC0RB_1LD0LD_1RA1LE_---0LF_1LB1LF | period-20 block 34% + frozen non-periodic archive | no | no | - | not applicable |
| 13 | 1RB1LC_1LA0RD_1LA0LA_---1RE_1RB0RF_1RC0RA | sea with defects, tokens linear in len | no | no | - | not applicable |
| 14 | 1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB | list of pairs, no big block | no | no | - | not applicable |
| 15-17 | 1RB1RA_1RC0RE.., 1RB0RD_1RC0RE.., 1RB1LE_0LC0RF.. (family of three) | unary list, no big block | no | no | - | not applicable |

Sample sizes: first pass 1e10 plain steps per machine, snapshots at 1e6 * 2^k (about 28 per machine); word length
<= 400 only at 2e9 (all 13 non-candidates) and at 7-10 snapshots for three machines.  "Not applicable" means: no
bounded description at these snapshots, not a proof that none exists at another event or encoding.
