# 1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD

bbchallenge id 125786. A bouncer whose right part is the word 1101 repeated, one more copy every sweep; it turns around at the left end on a short control word of blocks 110 and 100110 that keeps changing irregularly and grows very slowly; a block of 150 copies of 1101 stays frozen in between.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RA |
| B | 1RC | 1RF |
| C | 1LD | 0LC |
| D | 1RA | 1LE |
| E | 1RA | 0LC |
| F | --- | 0RD |

## What it does

Three parts (D at the right end):

    95,631,033    [70-cell control word] (1101)^150 (1011)^5 (0111)^1640 0 D>0
    153,514,749   [84-cell control word] (1101)^150 00 (1110)^3 (1101)^2541 11 0 D>0

- Right part: the word `1101` (in its rotations), one more copy per sweep (+300 copies between samples 300 sweeps
  apart). A, F and B cross it whole (`lean/Rules.lean`, kernel): `A> (0111)^n -> (1110)^n A>`,
  `F> (1101)^n -> (1011)^n F>`, `B> (1110)^n -> (1101)^n B>`.
- A frozen block of 150 copies of `1101`, laid down early.
- A control word at the left end, built of `110`, `100110`, `1 00`, `101`. It is rewritten at every turn, wanders
  between 47 and 115 cells in the first 5.5e8 steps, and grows very slowly.

Over the first 2e9 steps the control word takes 19,905 distinct values in 19,908 sweeps, none longer than 111
cells (trusted count).

## The control word is a counter, not a cycle (24 December 2026)

Item 16 of the 24 December brainstorm asked whether the control word repeats (a translated cycle that the late-cycler
sweep missed). It does not. It is a binary counter, and the rest of the tape is built from two more counting devices.
Everything in this section is measured on runs, not proved; scripts in `py/counter/`.

**The usual form of the tape**, each time the head (state D) reaches a new cell on the right:

    [10110]? d_1 ... d_k  1110 1110 1110  f  (1101)^150 [1]?  0 or 00  (1110)^j  (1101)^n 110  D> 0

- `d_i` is `100110` (digit 0) or `110110` (digit 1), a binary number written most significant digit first; `f` is
  `100` (0) or `110` (1); the frozen block is followed by `1 0` (bit 1) or by `00` (bit 0). The count is
  **Q = 4·(d_1...d_k) + 2·f + (that last bit)**. The optional leading `10110` marks the second half of a width.
- `(1110)^j` is a ternary counter with j digits. Inside a sweep the head bounces between it and the binary counter
  across the frozen block: 3^j bounces, each adding 1 to Q, and then the head gets through to the right part and adds
  one copy of `1101`. So **one sweep is Q → Q + 3^j, n → n + 1**. j was 4 (81 bounces) until sweep 2,571 and has
  been 3 (27 bounces) since.
- Q runs up to 4·2^k − 1 twice for each width k: once without and once with the leading `10110`. Width k lasts about
  2^(k+3)/3^j sweeps, so the control word grows like a logarithm of the step count. That is why 19,905 of the first
  19,908 control words were different.

**The two overflows.**

- With the leading `10110`: Q wraps to a small value, the width becomes k + 1, the marker goes. It costs no more
  than an ordinary sweep.
- Without it: the counter restarts at 0 with the marker added, and the head starts turning copies of `1101` at the
  left of the frozen block into a second ternary counter that gains a digit each time it overflows (27, then 81, then
  243 bounces, ...), while the binary counter counts those bounces. When the binary counter has counted about
  2^k/9 of them the ternary digits are unwound again, the frozen block is whole and Q is a small number. This
  excursion costs about 78·2^k steps and reaches a depth of about 0.63·k + 1 blocks into the frozen block
  (width 13: 9 blocks, width 18: 11, width 24: 16).
- For some widths (5, 14 and 22 among 3 to 29) the unwinding fails and a marker `000` runs to the right through
  the whole frozen block, one block for each bounce. Width 5 is how the frozen block was made: at step 96,697 the right
  part had 148 copies and the marker turned all of them into the block. At widths 14 and 22 the marker crossed the
  block and was taken up by the ternary counter on its right. What that does depends on where that counter stands:
  out of the 162 starting positions tried for width 14 with j = 4, 153 leave the form unchanged, 6 turn j = 4 into
  j = 3 (the real run did this, at sweep 2,571) and 3 leave a different stable form in which one ternary digit is damaged.

**Checked.** `hybrid.py` skips the ordinary sweeps by the rule above and replays only the overflow sweeps cell by
cell. It gives the same sweep number, width and Q as the direct run at every overflow of the first 10^11 steps
(156,070 sweeps, widths 8 to 19, no halt), and continues through width 29 (4.8·10^8 sweeps, about 9·10^17 steps of the
machine): no halt, frozen block 150, j = 3, one more runaway marker at width 22 that left the form unchanged after
five sweeps. Table: `py/counter/overflows.txt`.

**Why this did not decide the machine** (as of the first pass; the three points are answered in the next section).
The excursion needs about 0.63·k blocks of the frozen block, which has 150, so it had to reach the end of the block
near width 235; which widths give a runaway marker was not understood; and the collisions after a runaway had not
been classified.

Reproduce:

```sh
cd holdouts/1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD/py/counter
gcc -O3 -o sweeplog sweeplog.c && gcc -O3 -o gsim gsim.c
./sweeplog 2000000000 > sweeps.txt                 # one line per sweep
python3 hybrid.py "$(awk '$1==1080653{print $2}' sweeps.txt)0" 22   # jump-ahead run to width 22, about 1 minute
python3 probe.py 14        # one overflow with a runaway marker (depth 149)
python3 probe.py 16 8 4 1  # a frozen block that is too short
```

## The excursion rule, and the run to width 1,688 (24 December 2026, second to twelfth pass)

Measured on runs, not proved. Scripts in `py/counter/` (`fast.py`, `verify2.py`, `zonerec.py`, `hybrid3.py`, `gsimx.c`,
`rs2.c`, `gsimk.c`, `cross.c`, `stall.py`); table in `py/counter/excursions.txt`.

**The excursion is exact arithmetic.** Take the overflow without the leading `10110`, at width k.

- The binary counter acts as a mirror. The head enters its last cell from the right and comes back, and it does so
  exactly **B = 3·2^(k−1)** times; after the last return the counter reads all ones (`110110`^k) and the excursion
  is over. Each return adds one to the counter. Checked cell by cell for k = 4 to 10.
- Everything to the right of the mirror is a chain of ternary runs, and one law covers all of them. A run of m
  ternary digits that has been hit i times shows `ACB`[i mod 3] as its first digit and the number floor(2i/3) in
  plain base 3 (least significant digit first) in the other digits, and has passed floor(2i/3^m) hits on to whatever
  is on its right. The digit cells are `1001`, `1000`, `1011` (A, B, C) in the frozen block and `0110`, `0010`,
  `1110` in the other alignment.
- The first run is the 20 cells next to the mirror (3 digits, period 27, i = N − 1 after N returns). The second
  run is the frozen block itself: 149 digits, hit e = floor(2(N−1)/27) times. So after the last return the frozen
  block holds floor(2e/3) with e = floor((2^k − 1)/9) roughly, which is why the depth is 0.63·k blocks: it is the
  number of ternary digits of 2^k.
- Then the head unwinds the digits (one ordinary replay from the predicted tape, which is cheap). Whether a marker
  runs away at the end depends on the digits found, so the runaway widths are computed, not guessed.

Checks: the closed form for the digits against 400,000 simulated returns (no mismatch); the predicted tape after
the excursion against a full cell-by-cell replay for 390 overflows (k = 6 to 20, blocks of 150, 40 and 25), and 728
more with short blocks so that hits pass beyond the block (388 of those do); all agree.

**The run.** `hybrid3.py` skips sweeps by the count rule, computes each excursion by the law above and replays only
the unwinding. Every excursion is computed again with a longer right part (and, once it exists, with two longer second blocks), and
the run stops if the answers differ in anything but those lengths. Starting from the real tape at step 1,080,653:

- Widths 8 to 236: the tape keeps the usual form. The unwinding ends in a runaway marker that changes the tape for a
  few sweeps at widths 14, 22, 39, 49, 60, 77, 87, 115, 144, 152, 171, 182, 188, 196 and 228; each time the usual
  form comes back. The small ternary counter went from 4 digits to 3 at width 14 and to 2 at width 41.
- Widths 237 to 245: the digits fill the frozen block (149 of 149) and hits pass beyond it: 1, 3, 6, 12, 25, 50, 101
  at widths 239 to 245, doubling with each width. The tape still returns to the usual form.
- **Width 246**: after the excursion a marker `000` leaves the block region and travels right through the whole right
  part, one copy of `1101` for each bounce. The right part then has about 1.5·10^74 copies. The binary counter keeps counting, 9 for every 2 copies, so it
  overflows once on the way (width 246 with the marker to width 247). When the marker arrives, the old right part is a
  **second frozen block of 150,770,949,527,755,462,791,108,053,396,729,046,683,945,292,533,386,151,093,043,727,222,282,872,686
  copies**, the small ternary counter beyond it has 4 digits again, and a new right part starts from nothing. This is
  what happened at step 96,697 (148 copies became the first frozen block), one level up.
- Widths 247 to 261: the usual form again, with the second block in it:
  `counter, 1110^3, flag, (1101)^150, v, 0|00 1110 1110, (1101)^(1.5·10^74), 0|10 1110^4, (1101)^n 110`.
  The hits beyond the first block double with each width (407 at width 247, 6,676,508 at width 261). At width 254 the
  unwinding sends a marker across the second block and back, which adds 6.8·10^74 to the count (1.2% of the
  counter's range); the calculation extrapolates this from three block lengths. No other width up to 261 depends on
  the length of the second block. The two shortenings tried (30 and 47 copies) give the same log to width 257.
- No halt anywhere. This pass stopped at width 262 because the zone beyond the first block was still replayed hit by
  hit, which doubles in cost with each width (see the third pass below).

**Third pass: everything beyond the first block is the same law, and the run to width 800.**

- The zone beyond the first frozen block is a chain of the same ternary runs (`zonerec.py`). After a short transient
  (2 to 5 hits, found by replaying 14 hits) the two-digit counter no longer changes and the next block is a run that
  has been hit c − c0 times, c being the hits passed on by the first block. Before width 246 that next block was the
  right part; since then it is the second frozen block. A run that is full passes floor(2i/3^m) hits to the zone after
  it, and that zone is treated the same way. Against replay: 1,209 samples with up to 4,000 hits beyond the first
  block (10 forms of the zone), and 164 samples with second blocks of 6 to 8 copies so that the hits go on into a
  third run: no mismatch. With this in `hybrid3.py` the log is the same as the replayed one through width 262.
- **The real run now reaches width 800 with no halt** (6 minutes). The digits have 504 places there, 149 in the
  first block and the rest in the second. The form is the one of widths 247 to 261 throughout. At 80 of the 554
  widths a marker crosses the second block during the unwinding and is taken up by the counter beyond it; that
  counter has 4 digits until width 325, 3 until width 756 and 2 after (at the first level it went 4, 3, 2 at
  widths 14 and 41 and then stayed at 2).
- **The tower step in miniature.** `hybrid3.py TAPE 247 H W` shortens the second block to H copies after width 247
  and runs on. Five lengths were tried.
  - H = 20 and 25: when the digits have used up the second block they go on into the right part, and at width 272
    (278) a marker crosses the right part, about 7·10^80 (5·10^82) copies, and makes it a **third frozen block**. This is
    the step from two blocks to three, in the same way as width 246 was the step from one to two.
  - H = 8, 30 and 40: before that happens a crossing marker damages the counter beyond the second block (for
    example `00 1110 0110 1100 1110` in place of `00 1110 1110 1110 1110`). From then on a sweep does not get through to the
    right end any more: the damaged counter passes the hits on into the right part, which becomes one more growing
    ternary run, while the binary counter goes on counting. The calculator stops there (no new cell on the right in
    4·10^10 steps), with no halt seen.

**Fourth pass: width 1,688, the damaged form, and the tower step with a two-digit counter.**

- The real run reaches **width 1,688 with no halt** (26 minutes; the log to width 800 is the same with the second
  block shown as 400 copies or as only the copies the digits need). From width 757 on the counter beyond the second
  block has 2 digits and no longer changes, although a marker crosses the second block at 202 of the 1,440 widths
  from 248 to 1,687. At the first level it was the same: 2 digits from width 41 to the end of that level.
- **The damaged form is the run law again** (`stall.py`, `cross.c`). In the three damaged cases of the third pass
  the tape beyond the second block, looked at each time the head enters it, is a fixed prefix followed by a ternary
  run written into the right part that gets 2 hits per entry (two cases, 1,500 entries each) or 2 hits per 9 entries
  (the third case, where two digits of the damaged counter still count; 3,000 entries). So in the damaged form the
  right part stops growing and holds a number that grows with the count of the binary counter, about 0.63 digits per
  width. In two small direct runs (counter width 6, blocks of 8, right part of 20 copies) the form ended when that
  number had used up the right part: a marker crossed it, it became one more frozen block, and sweeps started again.
  (Two runs only. The sixth pass shows that a stall usually ends differently, see there.)
- **The tower step with the counter as it will be.** The same test as before but cut at width 801, where the far
  counter has 2 digits (`hybrid3.py TAPE 800 H W`), with the second block cut to H = 362, 368, 375, 385, 400, 420
  copies (the digits needed 355 of them at width 801). In five of the six a marker crosses the right part and turns
  it into a third frozen block, at widths 814, 825, 836, 879 and 906, each time within a few widths of the digits
  reaching the end of the second block. The right part then had about 10^245 to 10^273 copies. With H = 385 a
  crossing marker damaged the far counter one width before (width 846) and the run went into the damaged form.

**Fifth pass: a marker against each small counter, every case** (`marker_cases.py`, 1 minute).

During an excursion a counter digit is one of three four-cell tokens, and when the binary counter overflows in the
middle of a sweep the counter beyond a block can be in any of its 3^j states (checked: going through the phases of the
sweep gives 3, 9, 27, 81 different forms for 1 to 4 digits). The test puts each state beyond a real marker snapshot (the marker three
copies before the end of the second block) and runs the machine directly.

- All 1,936 runs (counters of 0 to 4 digits, every state, both values of the bit in front, two distances, two
  counts and both forms of the binary counter) reach a new cell on the right again. **No halt.** The outcome depends
  only on the counter state and the bit, not on the distance or the binary counter.
- After at most 5 more sweeps the counter is in a steady form:

  | digits | states | same digits | one digit fewer | damaged |
  |---|---|---|---|---|
  | 0, 1, 2 | 1, 3, 9 | all | none | none |
  | 3 | 27 | 26 | 1 | none |
  | 4 | 81 | 72 | 6 | 3 |

  So a counter of 2 digits or fewer is never changed by a crossing marker. This is why the counters stayed at 2
  digits from width 41 at the first level and from width 757 at the second.
- The only damaged form is `1110 1110 1101 1110`: two digits, one stray copy of the block word, one digit. It sweeps
  normally. Crossed again (27 states): 18 leave it as it is, 9 give `1110 1110 1101 0110`, the damaged form of the
  third pass in which the sweeps stop. Nothing else appears: the family {1, 2, 3, 4 digits, the damaged form, the
  stalled form} is closed under crossings.
- A new level starts with 4 digits (seen at step 96,697 and at width 246). If the states met by markers were evenly
  spread, a level would lose its fourth digit safely with chance 2/3 and be damaged with chance 1/3, and a damaged
  counter is stalled by one crossing in three. The first two levels both got down to 2 digits.

**The picture, and what a proof would need.** All of this is measured.

- The tape is: binary counter, then frozen blocks each followed by a small counter, then the right part. Blocks so
  far: 150 copies (made at step 96,697) and 1.5·10^74 copies (made at width 246).
- At each overflow the binary counter of width k reflects the head 3·2^(k−1) times and the blocks hold, as ternary
  runs, a number close to 2^k/9 written in base 3. A block of n copies is used up near
  width 1.58·n. A few widths later a marker turns the right part of that time, about 2^(1.58·n) copies, into the next
  block. So the next block is expected near width 2.4·10^74.
- The small counters lose digits when a marker crosses a block (4, then 3, then 2) and can be damaged; a damaged
  counter can stop the sweeps. A stall lasts until an overflow of the binary counter unwinds the run in the right
  part; after that the sweeps resume or another stalled form follows (sixth pass).
- For a proof one needs, as lemmas: (1) the mirror count; (2) the run law for a block and for a chain of blocks;
  (3) what a marker does to each small counter; (4) the unwinding after the last reflection, which decides whether a
  marker escapes; (5) the stalled forms and how each ends; (6) what the step to a new block leaves between the
  blocks. (1) and (2) are clean statements checked against replay. (3) is a finite table, checked by direct runs of
  every case. (4) is now a 10-state automaton on the ternary digits, learned from direct runs and exact on all of
  them, for one block; for two blocks only the replay exists. (6) has the same shape in four miniature towers. (5) is
  the open one. The seventh pass found 11 sweeping forms and 16 stalled forms that map into each other with no new
  form appearing, but the crossings are exhaustive only for the sweeping forms; how a stall ends was only sampled,
  and for about half of the samples the calculator cannot yet say. So the induction is over a family of forms that
  looks closed but is not shown to be. No halt was seen in any run that the rules could follow or that was simulated.

**Sixth pass: the three missing pieces** (`escape_rule.py`, `stallphase.py`, `stalldrv.py`).

- **When a marker escapes at the unwinding: a finite automaton.** After the last of the M + 1 reflections the tape
  right of the mirror is 20 cells that depend on x = M mod 27, then the ternary digits of e = floor(2M/27) as the run
  law writes them. Whether a marker then runs through the rest of the block is decided by a deterministic automaton
  with 10 states that starts in a state given by x and reads the digits from the low end; the marker escapes exactly
  when it ends in state 3 (table in `escape_rule.py`). The automaton was built from the machine run on every x and
  every digit word of up to 6 digits (19,683 runs: 10 classes of futures, every transition determined, no
  contradiction) and then checked on the machine run for every M from 27 to 29,999 (29,973 runs, 4,914 escapes, no
  error). On a block with A digits above the word it is the leading digits that decide: the top digit must be B.
  For the real run with one block (widths 8 to 236) it gives escapes at 33 widths (14, 22, 39, 41, 44, ..., 228,
  229), which include all 15 widths where the far zone changed; at the other 18 the crossing shows in the count.
  With two blocks (widths 248 to 1,687) the automaton applied to the second block's digits agrees with the log at
  1,484 of 1,489 widths whatever state it is started in, and at the other 5 the answer depends on the start state,
  which there comes out of the first block and was not modelled. So lemma (4) is a regular condition on the base-3
  digits of a number near 2^k/9. Nothing is known about how often powers of 2 meet such a condition in the long run,
  which is the same kind of question as for the other counter machines of this family.
- **What the step to a new block leaves** (four miniature towers: second block cut to 20 and 25 copies at width 248,
  to 362 and 375 at width 801). After the marker has crossed the right part the tape is, each time: first block, its
  2-digit counter, second block, the old far counter unchanged in digit count (3, 3, 1 and 2 digits), the new block,
  a fresh counter of 4 digits, and a new right part. One tower was then followed for 56 more widths at three levels in
  the usual form; one lost a digit to the damaged form and then stalled, as the table of the fifth pass allows.
- **The stalled form can be jumped** (`stallphase.py`). In the stalled form the entries of the head into the far zone
  are periodic: per period of P entries the binary counter gains a fixed amount and the run in the right part a
  fixed number of hits (for the form `1110 1110 1101 0110`: 18 entries, count + 81, hits + 4). `jump` reads P and the
  two gains off 120 simulated entries and writes down the tape two periods before the overflow. Against direct
  simulation: 15 of 15 jumps. With the overflow added (`stalldrv.py test`: jump, last entries by simulation, excursion
  rule, the counter base moves 3 cells left) the tape at a checkpoint after the overflow is the same as in direct
  simulation in 12 of 12 small cases.
- **How a stall goes on** (`stalldrv.py NAME`, the four stalled miniature towers in `stalled_towers.txt`). The
  overflow of the form with `10110` in front changes nothing. At the next overflow the run in the right part has
  about 6·10^89 hits (tower `tw40`) and the excursion unwinds it. In `tw40` the sweeps then resume, with the right
  part intact and the far counter in a new form (`1110 1101 0011 0110`). In the other three (`tw8`, `tw30`,
  `tw3_385`) the head does not reach the right end in the next 3,000 entries: the far zone now holds two runs in the
  other alignment (digits `0110`, `0010`, `1110`), a first one of 4 digits that changes every second entry, then
  `1100`, then a second one that changes slowly. This is a second stalled form, with the binary counter gaining 4.5
  per entry. (Followed in the seventh pass.) The statement of the fourth pass that a stall ends in a new block does
  not hold in general.
- `hybrid3.py` now handles three levels (sweep periods up to 32, hidden parts of blocks in multiples of 16, crossing
  corrections with periods 2 to 16); its log is unchanged through width 420.

**Seventh pass: the second stalled form, and does the family close?** (`stallphase.py jump2`, `stalldrv.py`,
`family.py`, `stall_ends.py`, `stall_family.py`)

- **The second stalled form is a plain base-3 number.** In the three towers of the sixth pass that did not resume,
  the right part holds a base-3 number written low digit first in the other alignment (`0110` = 0, `0010` = 1,
  `1110` = 2), not a run. Its entries are periodic: in `tw30` every 162 entries add 729 to the binary counter and 8
  to the number (other towers: 27 entries, +27, +8; 81, +81, +96; 2, +9, +24). `jump2` reads the period off 600
  entries and jumps; with the binary counter shortened to widths 11 to 14 it gives the same tape as plain simulation
  in 5 of 5 cases (up to 6,156 entries jumped). The overflow step in this form (jump, last entries simulated, then the
  excursion rule) gives the same tape as plain simulation at a checkpoint after the overflow in 32 of 32 cases taken
  from the three towers with the blocks shortened to 3, 4 or 150 copies and the binary counter to widths 9 to 11.
- **The excursion rule needed one extension and one guard.** A far zone that already holds such a number takes its
  hits periodically as well; `zonerec.zoneG` reads the period off 700 hits (checked against exact reflections at 248
  further hit counts of the zones met in two towers: 247 right, and the one failure is now refused). Testing many small stalls showed that handing the carries
  out of a block to the zone beyond it, as one piece computed on its own, is wrong for some of the new zones: plain
  simulation of the excursion differs from the rule right after the first carry. The earlier checks only covered hit
  counts too small to carry. `zonerec.check_boundary` now checks every such hand-over on a copy with the block
  shortened to 2 and 3 copies, at 1 to 8 carries, and refuses if it fails. With the guard the real run from width
  248 to 331 and from 801 to 901 is unchanged (identical overflow log, 366 overflows), the four towers come out as
  before, and the self test of the sixth pass still passes.
- **The towers.** All three go on from the second stalled form to sweeping again: `tw30` at width 286, `tw8` at
  width 255 (after four overflows in the second form), `tw3_385` at width 848. `tw40` resumed already in the sixth
  pass. The far counters they leave are new forms (for example `0011 0100 1101 0011 1011 1011 0111 0111 0100 1101 00`
  after `tw30`), longer than the usual ones.
- **Sweeping forms under crossings: closed** (`family.py`, plain simulation only). For each sweeping form every phase
  in which the binary counter can overflow is put in front of a crossing marker and run until the zone repeats. From
  the usual 4-digit counter and the forms left by the towers this gives 11 forms (cycles of 2, 8 or 32 zone shapes).
  Three of them are never changed by a marker; the others either stay, lose a digit, or go to one of 16 stalled
  forms (`stall_family.py` prints the counts).
- **How stalls end: sampled** (`stall_ends.py`, `stall_family.py`). Each stalled form was put behind two short blocks
  (12 to 16 and 13 to 18 copies) with a random binary counter near the width where those blocks are used up, 12
  samples per form, and driven until the head reached the right end; the counter it then leaves was swept until it
  repeated. Every outcome that the calculator could compute was one of the 11 sweeping forms or one of the 16 stalled
  forms (a stall can end in another stall, and that one then ends in a sweeping form). No new form, and no halt.
  But of the 192 samples about 90 were refused by the guard and 7 ended in other refusals, so this is a sample, and
  half of it is missing.
- **A false alarm.** Before the guard, the driver reported halts within a few thousand steps after some stalls (14
  of 495 small tapes). Plain simulation of four of them runs on to a new cell on the right instead: the halts came
  from the wrong hand-over described above. With the guard there are none (576 small tapes). The driver against
  plain simulation on small tapes (blocks of 5 to 7 copies, widths up to 20, `stall_ends.py check`): 46 of 46 cases
  that the driver finishes agree, either at the first new cell on the right or, in 6 cases where the plain run
  reaches the right end inside the excursion, at the end of the excursion; 25 more were refused by the guard and 1 by the jump.

**Eighth pass: the refused stall ends computed.** The guard of the seventh pass left about 97 of the 192 sampled
stall ends undecided. Four extensions bring that to 0, each checked against plain simulation:

- **The hand-over at the end of a block** (`zonerec.check_boundary`). Where the guard failed, the last copy of the
  block takes part in the hand-over: with the block one copy shorter and that copy counted as part of the zone beyond,
  the rule is exact (0 wrong of 7,698 hit counts on the first failing zone, against exact reflections). The guard now
  tries 0, 1 or 2 copies and takes the first that passes on the shortened copies. Where the block's boundary only
  settles during the first hits, the check runs on the zone after those hits. Small hit counts (up to 200,000) are
  computed exactly instead of extrapolated.
- **A marker walking through the right part** (`stallphase.jump3`). Some stalls are a boundary marker that moves through
  the right part a fixed number of copies per period while the binary counter counts (for example 4 copies per 54
  entries, count +243). The jump matched plain simulation after 3,294 entries.
- **A number anywhere** (`stallphase.jump5`). In the rest, one window of the right part changes over a period, and it
  is a base-3 number, either plain in the other alignment (its zero digits look like the padding around it) or a run
  written by the run law. The jump reads it at any of the four offsets, checks the period over the last 100 entries,
  and stops two periods before the number would carry out of its window. It matched plain simulation after 10,760,994
  and after 400 entries on the two cases that needed it.
- **Checks.** Self test 12 of 12. Driver against plain simulation on 80 more small stalls (`stall_ends.py check` with
  seeds 9 and 10): 80 of 80 agree (63 at the first new cell on the right, 17 at the end of an excursion inside which
  the plain run reached the right end), none refused. The real run log from width 248 to 331 and from 801 to 901 is
  unchanged.
- **Result** (`stall_family.py 12 4 1 8`). Of the 192 sampled stall ends, 188 are computed and every one lands in the
  27 forms (11 sweeping, 16 stalled); the other 4 are still in their stalled form after 9 overflows (in this form the
  number has a right part of 300 copies to fill, which takes hundreds of widths, and the driver goes one width at a
  time). No sample is refused and none halts. So the family of 27 forms is closed for every sample, but it is still a
  sample: how a stall ends depends on the number in the right part, and that has not been turned into a finite
  statement.

**Ninth pass: the long stalls followed to their end; the family of forms is not a finite list.** The 4 samples of
the eighth pass that were still stalled after 9 overflows are now followed to their end (`MAXW=700` widths), and the
larger searches that this allows show that the 27 forms were only part of the family.

- **Long stalls.** A long stall stays in one regular form for hundreds of widths while a base-3 number in the right
  part grows. The driver replays each excursion only up to its last entry (16 widths in 3 s instead of 40 s), and two
  new jumps cover the cases that stopped it:
  - *Two levels* (`stallphase.jump6`). The number of `jump5` fills its window (21 digits in the first case), wraps
    to 0, and each wrap adds 1 to a second number just above it, one token `1100` between them. With
    V = low + 3^21 * high, the count minus 9V/24 is the same at every wrap (checked on 4 wraps of the real tape).
    The jump watches one wrap by plain simulation, checks it, then jumps with V.
  - *Two levels, short low part* (`stallphase.jump7`). If the low part has only a few digits it wraps several times
    in one sample and `jump5` finds no window; V is then read directly and checked over the sample. Against plain
    simulation: exact after 5,518, 79,518 and 599,518 entries, on three tapes taken from a refused sample.
  - When no regular form shows in a sample (a wrap inside it), the driver simulates 3,000 entries and looks again,
    up to three times.
- **Zones with a number in them** (`zonerec.zoneW`). Where a zone's last part holds a growing number (plain base 3 or
  a run by the run law), the zone after c hits is read off 300 hits and extrapolated. It matched exact reflections
  at 5,000, 20,000 and 150,000 hits. If the number would carry out of its window first, the rule stops two periods
  short and reads the zone again from there (hits act the same way every time, so they compose); if the carry is
  already due and c is at most 3,000,000, the zone is reflected exactly (about 1 s per 100,000 hits, checked at
  260,148 hits on the zone that needed it).
- **The first long stall that ends** (zone `001110011011101110`, width 45) ends at width 57 by making a third block
  of 33 copies, and leaves the zone `1110`, which is not among the 27 forms. Crossed by a marker it gives itself or
  a new stalled zone `0110`.
- **Checks.** Self test 12 of 12 after every change. Driver against plain simulation on 120 more small stalls
  (`stall_ends.py check`, seeds 9, 11 and 12): every case that plain simulation finishes agrees (94 at the first new
  cell on the right, 24 at the end of an excursion inside which the plain run reaches the right end); in 2 the plain
  run was too slow.
- **Result.** `stall_family.py 12 4 1 9.3`: 204 stall ends sampled, all computed, 30 forms (13 sweeping, 17
  stalled), closed. `stall_family.py 36 3 2 9.3`: 936 stall ends, all computed, 45 forms (19 sweeping, 26
  stalled), closed. `stall_family.py 72 3 3 27`: 1,737 stall ends, 1 refused (a worker went over 3 GB), 40 forms,
  closed. No halt anywhere. But the last two searches share only 28 forms; together they have 57. Each search
  closes only because it samples a fixed number of tapes per form; the list keeps growing with the sample.
- **Why it grows: the forms are towers again.** Cut into 4-cell pieces after the first two cells, all 57 forms are
  short words except for one repeated piece:

  ```
  sweeping  00 1101 0011 0100 1110 1110 (1101)^n 1110                          5 forms, n = 3, 4, 5, 6, 8
  sweeping  00 1101 0011 0100 1110 1110 (1101)^n 0011 0100                     8 forms, n = 1 to 7 and 10
  stalled   [00|10] 1101 [0011|1011] [0100|0110] 1110 1110 (1101)^n 0110     19 forms, n = 2 to 6 and 8
  ```

  plus 25 short words (4 to 22 cells). The `(1101)^n` is a block, like the long blocks of the tape, and what
  follows it is a small zone. So a zone is itself a short block followed by a smaller zone: the tape grammar
  repeats one level down, and n is a free number.

**What a closure proof needs.** With the list replaced by this grammar, three statements would close the family:

1. *Crossings, symbolically in n.* For each of the three patterns above (and the 25 short words), a marker crossing
   gives a word of the same grammar, for every n. `family.py` checks this for each n separately; what is missing is
   the step in n, which is the same kind of statement as the run law for the long blocks (a run through
   `(1101)^n` passes n copies at a fixed cost).
2. *Stall ends, as a function of the numbers.* A stall is a linear jump in the binary count and in one or two base-3
   numbers; it ends when the first of a few limits is reached (overflow, a window carry, a wrap). Which one comes
   first is a comparison of numbers, and what each leaves behind is read off a few top digits. That should reduce
   to finitely many cases on the top digits and the phase, each checkable by plain simulation on small tapes.
3. *The excursion rule for all widths* (the run law with `zonerec.zoneR`), so far checked, not proved.

None of these is done. The family is now known to be infinite, but in a regular way.

**Tenth pass: the run law for runs of any length, and what the crossings for every n rest on.**

- **Crossings for many n.** For the two sweeping patterns of the ninth pass, every crossing outcome was computed for
  several n and written relative to n (`(1101)^{n+d}`). Pattern `... (1101)^n 1110` gives the same 3 outcomes for
  n = 8, 9, 10, 11 and 12 when a sweep may take up to 2,000,000,000 steps. With the usual limit of 60,000,000 steps
  per sweep (`family.py`) n = 11 and up look different (27 outcomes, most of them "stalled"), and with the larger
  limit n = 14, 16 and 18 still do: a sweep then needs more steps than that. So *stalled* in `family.py` and
  `stall_family.py` means "a sweep took more than 60,000,000 steps". Some stalled forms of the ninth pass are slow
  sweeps (the driver then follows them exactly), and the form counts of the ninth pass depend on that limit. Pattern
  `... (1101)^n 0011 0100` gives the same outcomes for n = 8 to 18 under the usual limit, but those outcomes include
  stalls, so they may reflect the limit too. Direct simulation cannot settle large n.
- **Why the outcome does not depend on n.** A monitor on the small block (n = 13) shows the marker crossing
  re-entering it 708,590 times and coming back on the same side: the crossing feeds the small block as
  a base-3 counter, as the excursion feeds a long block. So the crossings for every n and the excursion rule for
  every width rest on one lemma: the run law for a run of any length.
- **The run law, proved for runs of any length** (`runlaw_proof.py`, under a second). Digits are the tokens
  `1001`, `1000`, `1011` (0, 1, 2), low digit first.
  - *Carry step:* 8 transitions, each inside one 4-cell token (the head enters at one end and leaves at an end):
    in state A a digit 0 or 1 goes up by one and the head goes back left in D; a digit 2 becomes `0110` and the head
    goes on right in D. In D any digit sends the head back in E unchanged. `0110` entered from the right in E becomes
    `0111` and sends the head right in A. `0111` entered from the right in D becomes digit 0 and the head goes on
    left in D. By induction on the number of 2s at the bottom: a head entering a run of any length from the left in A
    adds 1 to the run's number and comes back in D; in D it comes back in E with nothing changed. This holds as long
    as the run has a digit other than 2 (no carry out of its top).
  - *Left end:* the 24 inner cells and token 0, with the rest of the run replaced by the carry step, form a finite
    system. It repeats after 81 reflections with 4 hits into the rest per period. Over 3 periods it agrees with the
    excursion rule's formula (inner cells `INNER[(B-1) mod 27]`, token 0, and the number floor(2e/3) with
    e = floor(2(B-1)/27)) in all 243 reflections. Since the left part repeats exactly and the formula has the same
    period, the run law holds for every number of reflections and every run length, as long as nothing carries out
    of the run.
- **Still open for the closure proof.**
  1. *Carry out of a run into the zone* (`zonerec.zoneR`): proved only for the zones checked, not as a statement
     for every zone of the three patterns. In an excursion of the sweeping forms the long block never fills, so the
     zone is not hit; it matters where a block is used up (the towers).
  2. *The crossing as a counter:* the marker and the part of the zone before the small block take the place of the
     inner cells. The same finite check (a left part with the run replaced by the carry step, periodic) would prove
     the crossings for every n. It is not written yet: the left part here is the whole marker region, and its
     interface with the zone still has to be cut out.
  3. *Stall ends* as a function of the numbers: not started.

**Eleventh pass: stalls as finite systems.** A stall is the same mechanism as a crossing: the head keeps
re-entering the right part, and each entry feeds a number there while the binary counter on the left counts. So a
stall's law can be proved for every block length and width the way the run law was.

- **Three counter steps** (`lemmas.py`, all checked against the machine). Each is a table of transitions inside
  single tokens, and each gives, by induction on the number of carries, a counter of any length:
  - *run law* (8 entries, as in the tenth pass);
  - *plain base 3* in the other alignment (tokens `0110`, `0010`, `1110`; 5 entries): entering from the left in B
    adds 1, and the head comes back in E if the lowest digit was 1, otherwise in C;
  - *binary counter* (tokens `100110`, `110110`; 3 entries): entering from the right in C adds 1, and the head comes
    back to the right in D.
  They were found by recording, on sampled stalls, every way the head passes one token. For example, over 2,000
  entries the binary counter's tokens are passed in exactly 3 ways, and those are its table.
- **Segment proof** (`segproof.py`). The tape between the left end and the right end is cut into literal cells and
  long parts: the binary counter, blocks that the head always passes whole (a translated cycle confined to one copy,
  checked when used), runs (run law) and plain numbers. Each long part is replaced by its step; anything else stops
  the proof. Then the stall is run entry by entry. If the literal cells repeat, the stall's law (the count and each
  number grow by fixed amounts per period) holds for every length of every block and number, as long as nothing
  fills. On the first sample this gives a period of 12 entries with the binary digits +27 (count +54) and 16 hits
  into the long run. Plain simulation gives the same count gain.
- **Coverage** (`stall_proof.py`, every stall stage of sampled stalls). On 24 samples (seed 2) there are 154
  stages. Of the stages in the first stalled form (run law), 59 repeat and 2 are not covered. In the second form,
  19 repeat, 14 stop where the head enters a number in state F or C, and 2 are not covered. In the general form
  (`jump5`), 16 repeat and 18 show no period within 3,000 entries. The observed periods are 4, 12, 36, 324 and 2,916
  entries. On 6 covered stages, the count gain per period agrees with plain simulation. The remaining stages, where
  no form was found, are stall ends: 19 where the head enters a number in F or C, and 5 where it leaves the tape.
- **Where a halt would have to happen.** A plain digit entered from the left in F halts at once (F reads a 0), and so
  do some plain digits entered in D or E. In the run alignment F passes zeros and turns at the first nonzero digit.
  So the end of a stall, when the head sweeps right in F through a number, is exactly where a proof of non-halting
  has to look. No sample has halted.
- **Still open.** (1) Stall ends: the sweep in F through a number, run with the number's low digits made literal
  one at a time. The outcome then depends on finitely many low digits, which is the "finitely many cases" of the
  ninth pass, but it has not been written. (2) The stages with long or no periods. (3) Gluing it together: every
  stall form and every stall end of the family covered. That would close the family.

**Twelfth pass: the excursion as a chain of counters.** In an overflow the right part, read in the excursion's
alignment, is a chain: the inner cells, the first run (the first block), a short connector, the second run, a longer
connector (often holding a plain base-3 number), the long run, the end. The run law gives the hits into the first run
and how many carries leave its top. What the rest does with those carries is now computed from proved steps only.

- **A full number passes a carry on** (`segproof.forward`, from the tables of `lemmas.py`). A run of all 2s entered in
  A sends a probe in D and then a hit in A on to its right neighbour, becomes all 0 and comes back in D. A full plain
  number entered in B sends B on, becomes 0 and comes back in C. Both follow by the same induction as the steps
  themselves.
- **Reading low digits only when needed** (`segproof.peel`). When the head enters a number in a way no step covers,
  for example sweeping right in F into a nonzero run, the number's lowest digit becomes literal cells and the run
  goes on. This is exact. It only costs symbolic length.
- **The rest of the right part, carry by carry** (`excursion_chain.py`). Each carry is a probe in D, then a hit in
  A, at the left end of the rest. Every part of the rest is run by `segproof`. When the literal cells repeat, the
  check jumps whole periods until a number is two periods from full. On the first sample, each carry adds 2 to the
  second run. Against the zone rule (`zonerec.zoneR`, checked only against reflections): on 24 overflows from 18
  sampled stalls (seeds 3 and 4), at their real carry counts (up to 2,231,918,943 carries), 20 give exactly the same
  right part, each in under 0.2 s. In the other 4, a carry passed on by the second run reaches the connector with the
  plain number and runs to the right end of what is kept; these need the plain number's interplay with that
  connector.
- **What this gives.** For those 20 overflows the whole excursion is computed from proved steps: the inner cycle and
  the run law (tenth pass), then the chain. Together with the stage laws of the eleventh pass, a stall can be
  followed through stage, overflow and next stage without plain simulation and without an extrapolated rule. That
  is a certified driver for samples. It is not yet a statement for every value of the numbers: the low digits at an
  overflow still decide what comes next. The forms of stall stages do not settle into a short list either: over 40
  samples, 234 distinct stage shapes, and 146 with numbers inside literal cells abstracted, still growing.

Reproduce (about 7 minutes to width 800; the miniature towers take a few minutes each):

```sh
cd holdouts/1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD/py/counter
gcc -O3 -o sweeplog sweeplog.c && ./sweeplog 2000000000 > sweeps.txt
T="$(awk '$1==1080653{print $2}' sweeps.txt)0"
python3 hybrid3.py "$T" 800             # the real run; compiles the other helpers itself (1687: 26 minutes)
python3 hybrid3.py "$T" 247 20 272      # second block cut to 20 copies at width 248: third block at width 272
python3 hybrid3.py "$T" 247 30 290      # cut to 30 copies: damaged counter, stops at width 282
python3 hybrid3.py "$T" 800 375 840     # cut to 375 copies at width 801: third block at width 836
python3 stall.py 30 001110011011001110 1500   # the damaged form: 2 hits per entry into a run in the right part
python3 stall.py 40 001110111011010110 3000   # 2 hits per 9 entries
python3 marker_cases.py enum 4                # a marker against every counter state: the table of the fifth pass
python3 marker_cases.py closure 1110 11101110 111011101110 1110111011101110   # the closed family
python3 escape_rule.py learn 6        # the escape automaton rebuilt from 19,683 direct runs (35 s)
python3 escape_rule.py check 27 30000 # and checked on 29,973 more (2 minutes)
python3 escape_rule.py widths 8 236   # predicted escape widths of the real run, first block
python3 stalldrv.py test              # stalled form through an overflow against direct simulation (2 minutes)
python3 stalldrv.py tw40 700 14       # a stalled tower: the second overflow unwinds the run, sweeps resume
python3 stalldrv.py tw30 700 14       # the same, a second stalled form follows, and it ends at width 286
python3 family.py 60 4 usual4=1110111011101110 tw30=11011011010011101110110111011101110100110100   # crossings: closed
python3 stall_ends.py check 9 40      # driver against plain simulation on small stalled tapes (3 minutes)
python3 stall_family.py 12 4 1 9.3    # sweeping and stalled forms together, long stalls followed (about 1 minute)
python3 stall_family.py 36 3 2 9.3    # more samples: 45 forms (2 minutes)
python3 runlaw_proof.py               # the run law for runs of any length: carry step and left end (under a second)
python3 lemmas.py                     # the three counter steps checked against the machine
python3 stall_proof.py 12 1           # stall stages run as finite systems: which repeat (about 10 minutes)
python3 excursion_chain.py 8 3        # overflows: the rest of the right part carry by carry, against the zone rule (5 minutes)
```

## Status

Open. Kernel: halting configurations, no halt in 10^4 steps (10^7 native), the three crossing rules. Halting needs F
to read a 0 (F is entered from B1, at the control word). CTL (K = 2..5) and NGramCPS (widths 2-8, -H, -U) fail.

## For later

The control word is the whole question. Next: record its sequence at each turn (it is short, so a dictionary of the
words seen, and their successors, is cheap), look for a counter structure (blocks 110 vs 100110 look like digits),
and try a CTL restricted to the left part with the right part abstracted as `(1101)^*`. Possibly tractable.

## Reproduce

```sh
./tmrun 1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD 600000000 at D R 100000000 | awk 'NR%300==0'
. /etc/profile.d/lean.sh && holdouts/1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD/lean/check.sh
```

## Deciders tried (F11, 13 November 2026)

None closes. Each reaches a halting configuration in its abstraction, which says nothing about halting.

- n-gram CPS (`tools/c/ngramcps.c`), equal widths on both sides: a halting local configuration is reached with plain up to width 18, history 1 up to width 15, history 2 up to width 13, history 3 up to width 13, LRU history up to width 15 (larger widths ran out of the 150 s or 60 million configuration budget).
- n-gram CPS with every cell tagged by its position mod p: fails for p = 2 up to width 16, p = 3 up to width 16, p = 4 up to width 16, p = 6 up to width 20.
- n-gram CPS where each side also carries the state of a small automaton that has read that side from the far end (every automaton with up to 3 states on both sides, or 4 states on one side), with position mod 1..4 and widths 4, 6, 8: no closed set without a halt in all 120 parameter sets.
- Run-length windows (the K nearest runs of equal macro cells on each side, run lengths kept exactly below T and mod M above): fails for all 72 parameter sets (cells of 1 to 4 bits, K = 2, 4, 6, T = 2, 4, M = 1, 2, 4).
- Two-automaton closed tape language by SAT (a deterministic automaton reading each side inward, n states each, CaDiCaL): no solution for n = 2..8; n = 9 not finished in 150 s.

## Where a halt can come from

`lean/Route.lean` (kernel, written by `py/route.py`): `halt_route`, two steps before any halt the machine is in one
of: A with 0 under the head, 1 right, 0 two right.

## One simulator for the three machines with this table (25 December 2026)

[`tools/trio/`](../../tools/trio/README.md) runs this machine and the other two holdouts with the same table with one
program that keeps the whole tape and the exact number of steps. **No halt up to counter width 6,000, 10^3,612 steps**
(measured, not proved).
It meets the same changes of form as `py/counter/hybrid3.py`, at the same widths (14, 41, 246, 325, 756), and none after 756.
Its tapes and step counts were compared with the machine itself, on this run and on 6,200 random tapes, 2,485 of which halt.

### When the long block fills up (25 December 2026)

The long block (about 1.5·10^74 words) fills up near counter width 2.4·10^74, far beyond any run. A Lean proof shows that a full block of
any length acts on the tape behind it like a short one ([`FullBlock.lean`](../../tools/trio/lean/FullBlock.lean)), so the
filling was computed on short blocks whose power of 3 compares with a power of 2 in nearly the same way: all 81 states of the
small counters with a block of 84 words, and 88 random variants. **None halts.** The full block stays, and a new, far longer
block starts behind it with a new small counter, which is the old form one level up. Not a proof for the real tape.

**Other fillings can halt** (corrected on 25 December 2026). With other leading digits, 1 of 657 made-up fillings of
`1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD` halts, and 0 of 201 and 0 of 150 of the other two machines. Every later filling has
new leading digits, so each may be another chance to halt. Details: [`tools/trio/`](../../tools/trio/README.md#when-the-long-block-fills-up).

### The machine is a map on layers of digit blocks, in Lean (27 December 2026)

The right half starts with the word `011`. It turns the clock's visits into `E^(2^k)` and then `C^(3·2^k)` for the tape behind
it, and at width 1 that tape is already a list of layers of base-3 digit blocks (`0011 0011`), the layered map found for
`1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC`. **The machine never halts if this explicit map, started at width 1, answers every width**
(`machine2_of_layers` in [`Uni.lean`](../../tools/trio/lean/Uni.lean), checked by the kernel, nothing compiled). Run in Python
(`tools/trio/layers.py --machine 2`), the map reproduces what `trio.cpp` saw on the whole tape:
a block of 149 digits, the long block of about 1.5·10^74 digits from width 246, and small counters that shorten at widths 14 and 41, and 325 and 756. From width 326 on, every run of looks either meets a zero block, wipes its block, or is 5 looks on a
counter of at most 3 digits, which can only shorten it. On paper this goes on until the long block fills near width
2.4·10^74; what happens there is the open part.

### No halt before the long block fills, in Lean (27 December 2026)

**The machine reaches width about 2.39·10^74 with its long block of about 1.508·10^74 digits, so it does not halt in the first
2^(2.38·10^74) steps** (`machine2_reaches`, `machine2_runs` in [`Bound.lean`](../../tools/trio/lean/Bound.lean), checked by the kernel, nothing compiled).
In every width the blocks in front are wiped clean, and the counter at the far end, once it has at most three digits, can only get shorter.

What the filling does stays open. On shortened tapes with nearly the real leading digits, none of 200 halts (131 come back to the old form
one level up within 700 widths, the rest not yet). But fillings of other lengths can halt (length 207, the same in two programs), and the leading digits alone do not decide the
outcome; it depends on low digits of 2^k that are not known. Details:
[`tools/trio/`](../../tools/trio/README.md#the-filling-again-with-a-model-of-the-joints-27-december-2026).

**No unknown number was found that halts it at the filling.** With the real leading digits, only the count of looks modulo 54 is unknown in each width. `tools/trio/values.py` tried every
remainder, from 6 widths before the filling to 7 after: 38,124 tapes, no halt. In 864 of them a short block forms behind the full one. Run exactly, on 210 shortened tapes with nearly the real leading digits `trio.cpp` saw 1 short block; it filled again and the tape went back to its usual form, and none halted. So
the question stays open, but the short blocks look harmless there. This is a search on a model, not a proof. Details:
[`tools/trio/`](../../tools/trio/README.md#which-numbers-would-make-a-filling-halt-27-december-2026).

## Pages

- [`pages/holdouts/1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD/explainer.html`](../../pages/holdouts/1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD/explainer.html)
- [`pages/holdouts/1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD/proof-status.html`](../../pages/holdouts/1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD/proof-status.html)

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE`](../1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE/README.md): rename A→B, B→C, C→D, D→E, E→A, F→F; it is this table started in state E
- [`1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC`](../1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC/README.md): rename A→E, B→A, C→B, D→C, E→D, F→F; it is this table started in state B

<!-- end of related machines -->
