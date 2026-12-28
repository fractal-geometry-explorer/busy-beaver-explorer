# 1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC

bbchallenge id 154101. One of the six-state holdouts whose halting from blank tape is open. Decoded: it is a
**binary counter V at the left end that gains 39 or 42 (alternately) every 8 sweeps**, with a 3-bit sweep counter
and a long block (1011)^m at the right end that grows by one copy per sweep. **Proved in Lean: the machine can halt
only during a B-overflow transient** (the moment, once every second doubling of V, when V overflows in phase B), and
not during the first one: every sweep that does not start such a transient (all shallow and deep sweeps, and the
A-overflows) is proved for all counter values, widths and block lengths, and the run from blank tape through the first
transient is evaluated. What is left is one lemma (`H` of `nonhalting_of_transients`): that every B-overflow
transient ends in a steady visit again.

A dedicated pass (15 November 2026) decoded the transient completely ("The odometer" below) and found that this
lemma is **not a routine induction**: the transient runs a binary counter against a base-3 counter written over the
long block, the state it leaves behind depends on the width in a number-theoretic way, and the clean-up that follows
has to finish before the binary counter runs out, with a margin that is not obviously positive in every epoch. An
exact accelerated simulation follows the model to 1.1*10^17 steps (16 transients, widths 13 to 28) with no halt and no
exception. **Halting is open**; the earlier wording "almost certainly never halts" is withdrawn: no halt is in sight,
but there is no argument either that the clean-up always succeeds.

**7 December 2026: the transients tabulated, and the lemma fails.** With the counter L cut out, the whole epoch is a
finite computation: the transient leaves the block value **v(w) = 8·⌊(2^(w+1) − 7)/81⌋** (checked for w = 13..1200),
the window's phase and digits t are periodic in w with period 54, and the clean-up is a fixed sequence of sends.
This model reproduces all 16 transients below exactly. It says the clean-up leaves a travelling `2 1` at 57 of the
widths 13..400, **the first at w = 36** (about 10^22 steps): the pattern walks the 4·10^10-word block, arrives
about 15,000 bounces before the next B-overflow, and turns the far end into a small base-3 counter followed by a
growing row of `1001` words. No sweep reaches the blank end again, so **the hypothesis `H` of
`nonhalting_of_transients` is false** for the run from blank tape (in the model; the w = 36 clean-up and the birth of
the end counter are confirmed on the real machine, L included). A whole-tape model then follows the run through
the new regime to w = 2,359 (beyond 10^700 steps) with no halt. Halting is still open. See "The transients tabulated"
below.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RF |
| B | 1LC | 0LB |
| C | 1RE | 1LD |
| D | 1RE | 0LB |
| E | 1RA | 0RE |
| F | --- | 0RC |


## What it does

A *visit* is a moment when the head stands in state C on the blank cell just right of the tape. At almost every
visit (all but a few dozen per epoch, see below) the tape is, left to right,

    0^inf  [1]  U(b_top) ... U(b_1)  b_0 0 1   M(t)   I(i)   (1011)^m 1 0   C>0

* `U(b) = b 0 1 1 0 1` is one binary digit b of a counter **V** (`b_top` first, `b_0` written as `b_0 0 1`);
  the width w is the number of digits. In **phase A** there is no lone 1 in front and the top digit is 1
  (2^(w-1) <= V < 2^w); in **phase B** there is a lone 1 in front and V < 2^w is arbitrary.
* `M(t)` is a fixed 45-cell word with one variable cell (index 11), the bit **t**:
  `M(0) = 110110111010011101110111011011101110111011101`, `M(1) = 110110111011011101110111011011101110111011101`.
* `I(i) = U(i_2) U(i_1) i_0 0 1` is a 3-bit counter **i** of the visits.
* `(1011)^m 1 0` (the same as `1 (0111)^m 0`) is the long block; m grows by 1 every visit.

**The rule** (visit to visit; m -> m+1 always):

* i < 7 (*shallow* visit): i -> i+1, nothing else changes.
* i = 7 (*deep* visit): i -> 0, t -> 1-t, and V -> V + 39 if t = 0, V + 42 if t = 1 (so V gains 81 every 16 visits).
* *A-overflow* (a deep visit in phase A with V + c >= 2^w): phase B, same width, V -> V + c - 2^w. The digits are
  rewritten shifted by one cell and a lone 1 appears in front, so the left end moves out by one cell.
* *B-overflow* (a deep visit in phase B with V + c >= 2^w): a transient of 8 to 32 visits in which the words do not
  parse (M carries a small extra counter near its cells 3 and 20-22), then steady phase A with **one more digit**. The
  left end of the tape moves out by a few cells. The two overflows are the only times the tape grows on the left
  (left records at steps 5,976,790 and 76,113,822 are A-overflows, 30,029,339 and 228,643,991 B-overflows).

Epochs seen (visit at which steady phase A or B starts, width):

| visit | 280 | 1040 | 2688 | 4271 | 7535 | 10711 | 17191 | 23624 | 36576 |
|---|---|---|---|---|---|---|---|---|---|
| phase, w | A 13 | B 13 | A 14 | B 14 | A 15 | B 15 | A 16 | B 16 | A 17 |

Each epoch lasts about 2^(w-1)/81*16 visits, so the epochs double in length, the width grows like log of the visit
count, and the left end grows like log(steps) (the triage's "fixed").

**Each sweep in pieces.** A visit is `back` across the block (4m+8 steps), a *middle* part that never touches the
block and turns around in M and I, and `forth` across the block (4m+5 steps):

    back:    L (1011)^m 1 0 C> 0^inf          ->  L C> 1 (1001)^m 10011 0^inf
    middle:  L X C> 1 R                       ->  L X' 1 F> R
    forth:   L 1 F> (1001)^m 10011 0^inf      ->  L 1 (0111)^m 01110 C> 0^inf

The shallow middles take 7, 19, 7, 31, 7, 19, 7 steps (i = 0..6) and only look at I and the last cells of M. A deep
middle adds c = 39 or 42 to V: it adds c-32 to the five low digits and, on a carry, runs the carry left through k
1-digits to the next 0-digit (12k + about 1440 steps); the head never goes left of that 0-digit's first cell.

## The odometer (one description for steady sweeps and transients)

The visit-level words above stop parsing in a B-overflow transient. A second decoding, at the level of single
*bounces* of the head inside the left part, covers everything. Fix the **seam**: the first cell of M (a fixed cell
of the tape from visit 280 on; at a visit it is 4m + 62 cells left of the head). Then the tape is

    0^inf   L (3-cell words x01)  |seam|  window (63 cells)   block (4-cell words)   0^inf

**Left of the seam: a binary counter L, +1 per bounce.** L is a row of words `x01` (x = 1 or 0: a word 1 or a
word 0). The head enters from the window in state B or D on the last cell of the nearest word. It runs left over
the words 1 to the nearest word 0, turns that into a word 1, and comes back, rewriting the j words it crossed as
1, 0, 1, 0, ... (from the far end toward the seam); it leaves in state **A** if j is even and **E** if j is odd. If
there is no word 0, a new word 0 is added on the blank tape and the parity is the other way round. This is a binary
counter in a redundant form with four phases:

| phase | words (from the far end) | when full |
|---|---|---|
| A | digits at even places, fixed words 1 between, top digit 1 | becomes B, head leaves in A |
| B | a lone word 0 on top, then as A | becomes A', head leaves in **E** |
| A' | digits at odd places (the fixed words 1 moved by one place) | becomes B', head leaves in E |
| B' | lone word 0 on top, then as A' | becomes A with one more digit, head leaves in **A** |

So the head normally leaves L in state A (*A-mode*: the steady sweeps), and between the overflow of phase B and
the overflow of phase B' it leaves in state E (*E-mode*: the transient's exit sweep, 3 * 2^w bounces or so).
`lean/Dense.lean` proves these rules for all word rows (`inc_zero`, `inc_ones`) and the four overflows for every
width (`ovf_A`, `ovf_B`, `ovf_A'`, `ovf_B'`), kernel-checked.

**The window** is 63 cells of finite control: G' (28 cells), four base-3 digits t0..t3 (4 cells each: `0011` = 0,
`0001` = 1, `0111` = 2), and a slot I (19 cells). In A-mode G' runs through a cycle of 81 bounces; twice per cycle
(39 and 42 bounces apart) it passes a carry on, which is the "+39 / +42" of the visit rule; 16 times per 81 bounces
the head is sent on across the block to the right end (16 visits). In E-mode G' has a cycle of 3 bounces
(`0110 1100 0101 ...`, `0110 1100 1101 ...`, `0110 1101 1101 ...`), and every third bounce adds 1 to the base-3
number t0..t3; a carry out of t3 crosses I, which then sends the head into the block 8 times in state A.

**The block** from cell seam + 63 is a base-3 counter with 4-cell digits, lowest digit first: `0110` = 0, `0010` = 1,
`1110` = 2, and `0000` = h (a half-done digit; the blank tape behind the block reads as h too). Two kinds of
*send* enter it (`py/block.py rules` shows them by direct simulation):

* **A-send** (head enters in state A): the number gains 1; the head returns in B (D if the lowest digit was 1).
* **E-send** (enters in state E): the head passes the zero digits; the lowest nonzero digit d decides: 1 -> h and
  back; h -> 0 and back; 2 -> 0 with the digits above it gaining 4 (base 3: +11); at the blank end a new zero digit
  is appended. **A visit is exactly an E-send on an all-zero block**: this is why the block grows by one word per
  sweep and why steady sweeps are simple. (`(1011)^m 1 0` read from the seam side in 4-cell words is the row of
  zero digits.)

**What a transient is.** At the B-overflow, L flips to E-mode with the block all zero. For about 3 * 2^w bounces
the window counts in base 3 and feeds carries into the block as A-sends, so the block's low digits become a base-3
number that depends on 2^w (the block digits at the end of E-mode, lowest first, were `2122102`, `10220111`,
`10221222`, `201202221`, ... for w = 13, 14, 15, 16, ...). When L overflows phase B' the head leaves in state A again,
with t0..t3 and the block's low digits arbitrary. The *final loop* then normalises them in A-mode: the E-sends that
would be visits on a clean block instead reduce the nonzero digits (value v -> floor(v/3), +4 when v = 2 mod 3, with
the half digits in between), until the block is all zero and the first true visit happens. In every transient seen
the final loop took 123 to 366 bounces (8 to 23 sends) and ended at a steady visit.

**Why the remaining lemma is hard** (all checked by simulation, none proved):

1. *The block is not safe under arbitrary sends.* `py/block.py halt`: from an all-zero block, the sends
   A, E, A, A, A, E, A, A, E (in this order) make the head come back in state C instead of B or D, after which
   nothing above applies. The real run never does this because of the timing of the window, so a regular-language
   invariant (CTL, n-gram CPS, which all fail on this machine) cannot work: the proof must carry the exact relation
   between the window's phase and the block's digits.
2. *The normalisation map has a fixed point.* v -> floor(v/3) + 4 at v = 5 (digits 2, 1): a block that starts the
   final loop with `2 1` in its two lowest places does not clear in a few sends; the pattern moves one word per send
   to the far end of the block (m + 1 E-sends, about 5 * m bounces; `c/seam.c`, start from a phase-B overflow at
   w = 9 with the block digits overwritten by `21`: 492 bounces for m = 60, 1,182 for m = 200, against 48 to 87 for
   other digits). In those small tests the run still reached a steady visit. In the real run 5 * m is of the same
   order as the number of bounces L has left before its next overflow (both are a constant times 2^w), so whether
   such an event stays harmless at every width depends on the constants and lower-order terms, which were not
   worked out reliably, and whether it ever occurs is a question about the base-3 digits of numbers tied to 2^w. It
   has not occurred in the 16 transients seen.
3. *Capacity.* With a short block (m <= 7 at w = 13) the transient does not come back to a steady visit at all.
   `Steady` keeps `w <= m`; the transient needs about w/2 block words, so this one is easy.

So a proof needs: the E-mode loop as an exact base-3 count (window and block together) over about 2^w rounds for a
general width, the block language of the final loop including the travelling pattern, and the arithmetic that the
final loop ends before L's next overflow. That is well beyond the generated case analyses used so far.

**Exact accelerated run.** `c/odo.c` simulates the machine from blank tape and skips only the walk over the zero
digits in front of the first nonzero block word during E-sends (4 steps per word each way, restored unchanged on
the way back in state B or D; if the head ever comes back in another state the skipped words are written out and
the run continues step by step, and the event is counted as a violation). Checked against the plain run: identical
tape hashes at 223 checkpoints (every 1000th crossing of the seam) up to 3 * 10^9 steps (`odo 3000000000 plain
1000` against `odo 3000000000 x 1000`, the `hash` lines). Result: **no halt and 0 violations in 1.1 * 10^17 steps** (165,831,169 visits). The transients:

| w | E-mode starts (step) | visit | E-mode ends (step) | visit | block digits at the end (lowest first) | final loop: bounces, sends |
|---|---|---|---|---|---|---|
| 13 | 30,029,418 | 2,655 | 31,860,224 | 2,687 | 2122102 | 204, 10 |
| 14 | 228,644,076 | 7,502 | 232,865,098 | 7,534 | 10220111 | 324, 9 |
| 15 | 1,187,789,872 | 17,182 | 1,193,487,148 | 17,190 | 10221222 | 204, 8 |
| 16 | 5,362,247,128 | 36,567 | 5,373,782,908 | 36,575 | 201202221 | 243, 13 |
| 17 | 22,745,507,638 | 75,363 | 22,773,545,992 | 75,379 | 1121112201 | 162, 11 |
| 18 | 93,720,808,906 | 153,025 | 93,757,592,880 | 153,025 | 2210002212 | 204, 12 |
| 19 | 380,387,678,892 | 308,334 | 380,461,247,202 | 308,334 | 02110012021 | 324, 17 |
| 20 | 1,532,691,992,766 | 618,966 | 1,532,839,129,606 | 618,966 | 010010211101 | 123, 13 |
| 21 | 6,154,027,202,248 | 1,240,322 | 6,154,639,000,782 | 1,240,354 | 211020100012 | 324, 13 |
| 22 | 24,662,934,679,398 | 2,483,046 | 24,664,317,806,198 | 2,483,086 | 1001112000211 | 243, 21 |
| 23 | 98,747,845,084,466 | 4,968,554 | 98,750,612,122,968 | 4,968,594 | 00222211001001 | 243, 16 |
| 24 | 395,183,745,842,638 | 9,939,571 | 395,186,100,037,864 | 9,939,571 | 00122200102002 | 285, 20 |
| 25 | 1,581,113,902,753,070 | 19,881,568 | 1,581,119,883,563,878 | 19,881,576 | 002122102011011 | 366, 20 |
| 26 | 6,325,229,745,281,072 | 39,765,613 | 6,325,239,162,062,610 | 39,765,613 | 001022011122022 | 243, 15 |
| 27 | 25,302,513,135,250,962 | 79,533,775 | 25,302,537,058,976,020 | 79,533,783 | 2220121222121121 | 204, 10 |
| 28 | 101,213,336,369,863,186 | 159,070,174 | 101,213,394,397,973,264 | 159,070,190 | 02022102220200201 | 162, 23 |

(The visit numbers differ by 0 to 40 between start and end: those are the "transient visits" of the older
description; the block digits and the final-loop lengths show no pattern in w.)

## The transients tabulated (7 December 2026)

Tools: `py/epochs.py` (the window and block with L replaced by a reflector, cell by cell), `py/rlmodel.py` (the
whole tape through every regime), `c/lonly.c` (L alone). Results: `results/transients-w13-400.txt`,
`results/rlmodel-w13-2359.txt`.

**The model.** L is replaced by a reflector: every time the head enters L (in state B or D) it comes back at the
seam in state A or E, and the window and block are simulated cell by cell. That is exact as long as L keeps its law,
and L's law is simple: from an E→A flip at width w (L = `11 (01)^(w-1) 0` in 3-cell words), the head leaves L in
state A for exactly 3·2^w bounces, then in state E for exactly 3·2^w bounces (the E-mode of width w+1), and so on
(`c/lonly.c`, entering in B or in D, w = 13..26; the moves are `inc_zero`, `inc_ones` and the overflows of
`lean/Dense.lean`). The model reproduces the 16 transients of the table above (digits, clean-up bounces) and the block
length at every flip (2,675, 7,522, 17,178, 36,563, ... words, as `c/odo.c` prints them).

**E-mode is an exact odometer.** From each of the 18 window phases G' in which E-mode starts, the window (G' and
t0..t3) repeats with period 243 bounces after a pre-period of a few bounces, and each period makes 32 A-sends, each
of which adds 1 to the block. So the block's value at the end of E-mode is a closed form:

    v(w) = 8·⌊(2^(w+1) − 7)/81⌋          (w = 13..1200, no exception)

that is, 2^(w+4) − 81·v(w) = 8e with e ≡ 2^(w+1) (mod 81), 7 ≤ e ≤ 87. The window phase at the start of E-mode and
the digits t at its end are periodic in w with period 54 = ord_81(2), from w = 13 on (18 phases, 36 values of t). So
the lowest k base-3 digits of v are periodic in w with period 2·3^(k+3); only the high digits carry the
"number-theoretic" dependence on 2^w. The window never depends on the block: the window-only recurrence gives the
same t as the whole-tape model at all 948 widths compared.

| w mod 54 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | ... |
|---|---|---|---|---|---|---|---|---|---|
| t at the flip (t0 t1 t2 t3) | 2 1 1 0 | 1 2 0 1 | 2 1 0 0 | 1 1 0 0 | 0 2 2 0 | 1 2 2 1 | 0 1 2 0 | 0 0 0 2 | (`epochs.py table`) |
| e | 22 | 44 | 7 | 14 | 28 | 56 | 31 | 62 | doubling mod 81 |

**The clean-up.** After the flip the window sends one burst of A-sends (8, 16 or 32, fixed by t) and then a burst of
8 E-sends every 39 or 42 bounces. An E-send acts on the lowest nonzero digit (1 → h → 0 in two sends; 2 → 0 adding 4
to the digits above), so the digits are cleared from the bottom with a carry of at most 6; the clean-up succeeds
unless the carry that leaves the top digit is 5 (`2 1`, the fixed point), which then travels one word per E-send.
Over w = 13..400 the clean-up travels at **57 widths: 36, 38, 41, 44, 46, 57, 71, 74, 76, 84, 95, 101, 104, 112, ...**
(15%; the naive estimate above was about 1/9). The outcome has no law in w mod 54: every residue class has both outcomes
(`results/transients-w13-400.txt`). So there is no clean-up invariant to find; the lemma is false at w = 36.

**What happens at w = 36.** The block then has 40,722,649,898 zero words. The `2 1` crosses them in as many E-sends
and arrives 2,950 E-sends (about 15,000 bounces) before L's next B-overflow; the margin grows from one epoch to the
next, so every later travelling pattern also arrives in time. At the far end it builds an **end counter**: 5 words
over `1100`, `1101`, `0100`, `0101`, followed by a row `(1001)^k`. Each E-send now increments that counter instead of
appending a zero word; with k counter words the row grows by 2 words every 3^(k−1) E-sends (measured for
k = 1..5), and no sweep reaches the blank end again:

    w = 36, end of A-mode:  ... 0^40722649898  1100 0101 1100 0101 1101  (1001)^71  1000  0^inf

`python3 py/epochs.py flip36` runs the real machine (with the real counter L) from the w = 36 flip for 6,000
bounces (1,007,910 steps; block shortened to 82 words, which only shortens the walk) and finds window and block
equal to the model cell for cell, including the end counter.

**After w = 36** (`py/rlmodel.py`: the whole tape as runs of 4-cell words, a run crossed in one state rewritten in
one go, and repeating bounce patterns continued in one jump after three identical repeats). Every epoch still cleans
the low digits or sends one more `2 1` across the zero run into the end counter. The end counter has 5 words from
w = 36, 4 from w = 74 and 3 from w = 317: an arriving `2 1` can turn its top word into a row word. No halt, no head
state other than B or D entering L, no stray word in the low part, up to w = 2,359 (more than 10^700 steps). What
the end counter does when it has no words left is not known (fed E-sends with no counter word in front, the row
`(1001)^k` turns into another counter of `1000`/`1011` words, synthetic test).

**The end counter is stable at 3 words** (`py/endcounter.py`, `results/endcounter.txt`). Fed E-sends, a counter of
k words cycles through 3^(k−1) states and adds 2 row words per cycle. An arriving `2 1` is absorbed within about 40
E-sends (the disturbance it makes in the row is repaired locally, not carried along the row); from a 5-word counter
it removes a word at 7 of the 81 phases, from a 4-word counter at 1 of 27, and **from a 3-word counter at none of the
9 phases** (every arrival leaves phase 1 of the cycle). The clean-up itself, tried on 4,800 random digit strings of
1 to 60 digits under all 36 values of t, always ends clean or with exactly one travelling `2 1`. So, in the model, the
run from w = 317 on is a fixed finite set of local events repeated forever: the E-mode closed form, a clean-up that
is clean or sends one `2 1`, its walk across the zero run (time margin grows every epoch), and an absorption that
keeps the 3-word counter. That is the shape of a non-halting proof.

**The clean-up for every digit string** (`py/cleanup_closure.py`, a finite check). (1) For all 36 values of t the
window makes all its A-sends (0, 8, 16, 32 or 40 of them) before its first E-send, and whenever a send comes back,
window cell 62 holds 1, so a return in B and a return in D act alike: the window never depends on the block. (2) An
A-send adds 1 to the block's number (all strings to 9 digits; a run of 2s is crossed uniformly, 1110 → 1101 in
state A, and restored to 0110 on the way back). (3) E-sends on `0^a X D`, with D an arbitrary row of digits not yet
touched: starting from X empty, the fronts X reachable form a closed set of 36 words strings (at most 5 words:
`1`, `2`, `h`, `21`, `h101`, `20001`, ...), every send comes back in B or D, and the head never crosses an internal
run of three zero words rightwards (which justifies cutting such runs to three, and runs of uniformly crossed 2s to
four). (4) Once D is all zeros, 35 of the fronts clear and `21` moves up one word per send. So the clean-up after
every transient ends with a clean block or with exactly one travelling `2 1`, for every width. Left for a proof:
the window passes are now composed into bounces in `lean/Bounce.lean` (checks 2 to 4 are now `lean/Block.lean` and
`lean/Cleanup.lean`; the end counter's cycle and 9 arrival cases are `lean/Endc.lean`), the closed form (E-mode's 243-bounce cycle; L's 3·2^w law is now `lean/Lmode.lean`), and the travel-time margin.

**What this changes.** `nonhalting_of_transients` cannot be used: its hypothesis fails at w = 36 (in the model). A
non-halting proof now needs (1) the closed form above in Lean (the E-mode odometer and L's law), (2) the clean-up as a
carry automaton, (3) the end counter and its row, including what an arriving `2 1` does to it, and (4) whatever
happens when the end counter runs out. A halt, if any, is past w = 2,359.

**The collision (7 December 2026).** `py/epochproof.py` is the epoch-level model that the Lean proof follows
(window counts from the orbits, the clean-up as the T3 map, travel, arrival by symbolic sends, visits by the
counter's cycle). It reproduces `results/rlmodel-w13-2359.txt` (zero run, counter words, row lengths) and runs to
w = 2,359 in seconds (`results/epochproof-w13-2359.part1.txt` and `.part2.txt`, split to keep files under 1 MB). From w = 36 on the zero run in front of the end counter
stays at Z = 40,722,649,898 words (an arriving `2 1` turns into two of its own zero words), while the number that
E-mode writes into the block has about 0.63 (w + 1) base-3 digits. Near **w = 6.45 * 10^10** the number reaches the
end counter. In a small test (three digits 2 in front of the 3-word counter) an A-send carries into the counter and
comes back in B, but what the following epochs do is not known. So the pieces above can at best prove that no halt
happens below that width; a full proof needs this sixth regime.

**No halt up to width 63,629,140,425 (7 December 2026).** `lean/EpochG.lean`'s `no_halt_bound` proves it: the run
reaches the E→A flip of every width up to 63,629,140,425 (each epoch of width w is 6·2^w bounces, so this is more than
2^(6·10^10) steps). The formal clean-up (`cleanupG`, `lean/EpochB.lean`) drops a top digit of the number whenever the
number fits in one digit fewer, as it does in the machine, so it needs only 12 free zero digits above the number
(n + 12 ≤ Z0) instead of n (an earlier version kept all n digits and stopped at width 31,814,570,200). The bound is now
just below the collision width (about 6.45·10^10); past it nothing is proved.

**No halt up to width 64,543,873,000, and a halting branch at the filling (25 December 2026).** `lean/Filling.lean`'s
`no_halt_filling` replaces the crude digit bound by `Z0 - 12` digits, proved for every width up to 64,543,872,999 from
the fraction 8,875,904 / 14,067,975 just above log_3 2 (the kernel compares 2^14,067,975 with 3^8,875,904), so the
run reaches the E→A flip of every width up to 64,543,873,000. Exact leading digits (`collision/filling/lead.py`)
show that the clean-up of the number reaches the end counter from width 64,543,873,016, five widths before the first
carry. Followed with the machine's own sends at the end and every possible number of visits, one branch in 27 halts
at width 64,543,873,020 (the end becomes `1101 0110 1101`; `front_halt`), and the independent simulator `trio` halts
the same way on a scaled tape with nearly the same leading digits when its end is put on that branch. Which branch
the real run takes depends on the end counter's phase and the visits modulo 3, that is on the clean-up counts of the
last few dozen epochs, each of which needs all 4·10^10 base-3 digits of a number near 2^(6.45·10^10). Nothing here
computes that (it was done on 27 December, see "The real tape passes the filling" below), so the machine stays open. See `collision/README.md`, "The filling".

**After the collision (7 December 2026, exploratory).** `collision/` holds exact simulations of the far end once the
number overflows (no proof). Each epoch then sends floor(aE/3^Z0) carries into the end counter (1, then 2 or 3, then
doubling). Carries on the full counter run a one-way transducer through the base-3 tail behind it, visits reach the
tail through the counter's trips, and for plain-digit tails every single send changes the counter the same way
whatever the tail holds. With the row's true end kept (`collision/rowend/rle.c`), a burst of carries clears within a
few dozen sends to at most one defect that walks to the row end; there a second structure forms (`2`, four digits
over `0111 / 0011 / 0001`, then zero words that keep growing) and the row stops growing. Sixteen realistic runs
settle this way and a 5,000-epoch stress run with a much harsher schedule builds further nested counters; nothing
halts. Halts exist only for orders of carries and visits that the real schedule does not produce, and no invariant
is known yet. See `collision/README.md`.

**The far end's shapes (9 December 2026).** The question left open above, whether an arriving `2 1` always finds
enough zero words at the far counter, is settled for the far counter itself: `lean/FarGad.lean` proves that an arrival
needs at most 4 zero words after the block whatever lies beyond them, and the exact far-end simulation
(`collision/farend/`) finds at least 85 even with arrivals only 3,000 trips apart. But the far end does not keep the
far counter's shape. 70,000 simulated arrivals show four shapes (the far counter; the counter with a digit behind
a zero word; the counter followed by `1011` and a Block-coded number U that only counts up; and an absorbing shape
with the words `1101 1011` that turns each overflow into four E-sends), and arrivals at three of them are now proved
for any tape behind. The third shape is dangerous: its next overflow halts the machine if U ≡ 1 (mod 3) (proved,
`s3halt<k>`). Trips add 6 to U, so U ≡ 0 is kept, and every arrival tried keeps it too; no halt has been seen. U also
grows forever, so if that shape lasted long enough it would collide with what lies beyond it, as the main number did.
So a single no-halt theorem now needs, besides the pieces listed in the collision notes, the far end's shape
automaton (four shapes, the transitions above, U ≡ 0 (mod 3) kept by arrivals for every U, not just U < 3^5) and an
argument for the up-counter shape: either that it is always left, or an induction over levels.

**The up-counter for every U (9 December 2026, evening).** `lean/UpCounter.lean` settles the up-counter shape's
arithmetic for every U. The rule above was slightly off: an overflow of the block sends twice into U (U gains 12)
and leaves the block's top digit at 1, so U ≡ 0 (mod 3) is kept by trips (proved for every U) and by the 121
arrivals at the shape (proved for every U). Trips that come back in B are absorbed by the row word in front, which
drops from 1 to 0, and the shapes with no block that this produces close up into an absorbing gadget (proved). One
new danger: an arrival within about 3^j trips of an arrival that left a `0000` top word halts (19 proved cases). Real
arrivals are an epoch apart, so a proof has to use that gap.
`lean/Gap.lean` (10 December) gives that gap: only the lowest nonzero digit of the tail number moves, at most one
digit per trip, so two arrivals at a row of m words are at least m - 2 - L0 - b trips apart (L0, b: log3 of the
carries and the number of bursts in between), which is far more than the 27 trips the trap needs.

## Evidence

* `c/visits.c` simulates the machine, parses every visit and checks every consecutive pair against the rule:
  up to 2*10^10 steps (70,664 visits) all 61,515 shallow, 8,780 deep and 5 A-overflow pairs follow it, with 0
  exceptions; the 4 B-overflow transients (visits 2656-2687, 7503-7534, 17183-17190, 36568-36575) all end in steady
  phase A one digit wider (the A-overflows are at visits 1040, 4271, 10711, 23624, plus a fifth up to 2*10^10).
* `py/counter.py check` runs every middle case symbolically (bbtools.symtm) and compares with the rule.

## The B-overflow transient

A deep visit in phase B whose carry runs through all digits to the lone 1 (all digits above the low five are 1)
starts a transient that the steady words do not describe:

* **The overflow visit and the transient visits.** The digits all become 0 and V's top 1 reappears in a shorter form
  (`1 0 1 1` in front of the zero digits), and a small extra counter is written into M (cells 3 and 20-22 change).
  The shallow visits go on as before; each deep visit of the transient increments that counter instead of adding to
  V. `py/glue.py transients` runs all 81 possible B-overflows (t, the five low digits, digit 5 when they carry)
  symbolically from `0^inf 1 (U(1))^(k+3) [U(b5)] low M(t) I(7) (1011)^(m+40) 1 0 C> 0^inf`, for all k and m: each
  goes through 0, 8, 16, 32, 40 or 48 transient visits (22, 18, 14, 18, 8 and 1 cases) to its *exit visit*, where the
  run needs a case split on the number of zero digits: the exit visit's inner counter carries into them. 78 of the
  81 exit configurations are different. (In the run: visits 2656-2687, 7503-7534, 17183-17190, 36568-36575.)
* **The exit visit** is a single sweep of about 140.5 * 2^w extra steps (1,157,646 at w = 13, 2,311,558 at w = 14,
  4,606,788 at w = 15, 9,205,384 at w = 16). The head stays in the digit/M region and runs an inner loop of rounds of
  about 140 steps. In the digit cells sits a binary counter C (digits `110100` = 0 and `110110` = 1, i.e. the U words
  read from another cell, a fixed word `110111`, and a low bit `010011`/`011011`): **each round adds 3 to C**. To its
  right a second counter counts the rounds, written in M's cells as four base-3 digits (`0011`, `0111`, `0001`, with a
  lazy carry) and continued over the first copies of the block (`1100` -> `1101`, `0100`, `0101`). At w = 13
  (visit 2688) C starts at 14 with 13 bits, reaches 8189 after 2,725 rounds, overflows at round 2,726 (C = 0, and its
  leading `10` becomes `100`: one more bit, the left end moves out by one cell), counts 0, 3, ..., 16383 = 2^14 - 1 in
  5,461 more rounds (the leading cells become `110`), and the loop ends at the next overflow: 8,188 rounds in all.
  A shorter final loop and a clean-up follow, and the sweep ends at a steady phase-A visit with **one digit more**
  and V = 2^w + 203, 2^w + 323, 2^w + 203, 2^w + 242 in the four cases seen (t and i not necessarily 0).
* The block must be long enough for the second counter: with the visit-2687 tape and m <= 7 the exit visit ends
  early (no halt in 3*10^8 steps from those tapes). In the run m is about 2^w / 5, far more than the ~w/2 copies used;
  `Steady` keeps `w <= m` for this reason.

## What is proved (Lean)

* `lean/Rules.lean`: `back` and `forth` for every m and every tape L.
* `lean/Counter.lean` (generated by `py/counter.py lean`, 169 theorems): the 7 shallow middles `shallow0..6`, and
  162 deep middles `deep_<t>_<lo>[_<b5>]_<z|s>`: for t in {0,1}, every value lo of the five low digits, digit 5 when
  there is a carry, and the carry crossing 0 (`z`) or k+1 (`s`, for every k) 1-digits, for every tape L left of the
  0-digit that stops the carry.
* `lean/Overflow.lean` (generated by `py/glue.py overflow`, 81 theorems `ovA_<t>_<lo>[_<b5>]`): the A-overflow
  middles, `0^inf (U(1))^(k+1) [U(b5)] low M(t) I(7) C> 1 R` to `0^inf 1 (U(0))^(k+1) [U(b5)] low' M(1-t) I(0) 1 F> R`.
* `lean/Visit.lean` (by hand): the visit configurations `vis m (Xv pre b0 ds t i0 i1 i2)` (digits as a list of bits,
  `pre` blank in phase A or a lone 1 in phase B), `visit` (back, a middle, forth: one visit), the invariant `Steady`
  (at least 6 digits above b_0, block at least as long as the counter is wide), and `BStart`, the B-overflow visits.
* `lean/Steps.lean` (generated by `py/glue.py steps`): every visit as a theorem on these configurations (`vs_i`,
  `vd_...`, `va_...`), the dispatch on the low digits and the run of 1-digits above them (`deep_case_<t>_<lo>`), and
  **`steady_step`: a steady visit that is not a B-overflow is followed by a steady visit** (kernel).
* `lean/Steady.lean`: `start` (blank tape to visit 280, step 1,882,602, `native_decide`), the induction `reach_from`,
  and
  * **`halt_needs_B_overflow`**: if the machine halts from blank tape, the run reaches a steady visit that is a
    B-overflow first (native: the start-up);
  * **`halt_needs_later_B_overflow`**: one at step 31,879,658 or later (the run to visit 2688, past the first
    transient, is evaluated by `native_decide` too);
  * **`nonhalting_of_transients`**: if every steady B-overflow visit is followed by a steady visit, the machine never
    halts from blank tape.
* `lean/Dense.lean` (by hand, kernel): the counter L of the odometer description, for arbitrary rows of words and
  any tape to the right: `inc_zero` (nearest word 0 behind j words 1: 6j + 5 steps, leaves in A or E by the parity
  of j), `inc_ones` (no word 0: a new one on the blank tape), and the four phase overflows `ovf_A`, `ovf_B`, `ovf_A'`,
  `ovf_B'` for every width. Not yet connected to `Visit.lean`'s words (the two descriptions cut the tape at
  different cells).
* `lean/Block.lean` (by hand, kernel; 7 December 2026): the block as a row of digit words `0110`/`0010`/`1110`
  (0/1/2, lowest first, `blk (num n v) R`), for any tape left and right: `asend` (an A-send adds 1 to the number,
  every carry chain, returns in B or D), `ezeros`/`zback` (E crosses a run of zero words and comes back), and
  `esend` (an E-send on `0^a d ...`: 1 becomes h, h becomes 0, 2 becomes 0 and adds 4 to the number above).
* `lean/Cleanup.lean` (by hand, kernel): the clean-up at the level of numbers. Taking off the lowest digit is the map
  `T3(u) = u/3 (+4 if u%3 = 2)` (`one_step`), whose only fixed points are 0 and 5 = `2 1`; with a rank that `T3`
  lowers, **`cleanup`**: E-sends take `0^a num(u) 0^K` (K at least `rk u`, which is at most u + 4) to all zeros or
  to `0^a' 2 1 0^K'`, and **`travel`**: each further E-send moves `2 1` up one word. Not yet tied to the window
  (that all A-sends come first is the finite check of `py/cleanup_closure.py`).
* `lean/Endc.lean` (generated by `py/endc_lean.py`, kernel): the 3-word end counter in front of the row
  `(1001)^m 1000`, for every m and behind any number of zero digits. `trip`: F entering the row crosses it and
  lengthens it by one word. **`phase_step`** / **`counter_cycle`**: each E-send moves the counter to the next of its
  9 phases, and 9 sends add 2 row words. **`arrival`**: a `2 1` reaching the counter at any of the 9 phases (with at
  least 5 row words) becomes two zero digits within 29 E-sends, and the counter is back at a phase with 3 words.
* `lean/Window.lean` (generated by `py/window_lean.py`, kernel): the window cut into G' (28 cells), t (16) and I
  (19), and every *pass* (one stay of the head in one region) of every window state the run model reaches (4,311
  states: A-mode from the 36 flips, E-mode from the 18 phases): 185 passes of G', 167 of t, 17 of I, each for any
  tape left and right. The passes of I that begin with the head coming back from the block hold for a return in B
  and in D alike, so the window never depends on the block. The schedule (in A-mode, t hands I to the block in state
  C, which makes E-sends, only from t = 0 and restores t = 0 on the way back; every other value makes A-sends or
  none) is read off this table by the generator, not yet stated as one Lean theorem.
* `lean/Lmode.lean` (by hand, kernel): **L's law**, `epoch_L`. L as a binary number in its four phases (`fA`,
  `fB`, `fA'`, `fB'` of `bin n v`); whatever the tape right of the seam does on each bounce (`RB s R R'`: entered in
  s, it hands the head back to L in B or D), from the flip of width w (`Lf w`) the first 3·2^w bounces are entered
  in A and the next 3·2^w in E, and then L is at the flip of width w + 1. Stated for any invariant `P k R` of the
  right side that each bounce keeps.
* `lean/Chain.lean` (by hand, kernel): the block lemmas as counted chains of sends (`Sends`): `asends`,
  `one_stepN`, **`cleanupN`** (the clean-up with its exact number of E-sends `ccnt`, where it stops `fate` and how
  many digits it takes off `stp`), `travelN`.
* `lean/Bounce.lean` (generated by `py/bounce_lean.py`, kernel): the window passes joined into **bounces**. For
  each of the 4,311 window states (node i, window `win<i>` = G' ++ t ++ I, mode A or E), `bounce<i>`: whatever the
  block does on each send (`Sends ss c c'`, a chain of `RB` facts about the block tape), the bounce entered in the
  mode takes `app win<i> c` to `app win<j> c'`, j the successor, and hands back to L in B or D. 5,685 passes in all;
  33 bounces make sends (8, 16 or 32, all in one state). **`bounce_at`** states the same for every node number
  `i < 4311` through the graph as data (`bounceMode`, `bounceSends`, `wins`, `bounceSucc`, a tree indexed by the
  bits of i). **`orbitsA_facts`** / **`orbitsE_facts`**: the 36 A-mode orbits (from GF ++ t ++ I0, t a flip value)
  and the 18 E-mode orbits (from G' ++ 0 ++ I0) as pre-period + cycle (`Orbit.at k`); bounce k leads to bounce k + 1
  for every k, the cycles have length 81 (A) and 243 (E), every bounce is in the orbit's mode, and the pre-period
  sends only in that mode while the cycle sends only in the other (so no E-send precedes the last A-send in A-mode,
  and vice versa). **`sends_uniform`**: every bounce's sends are all A or all E. The data facts are checked by
  `decide +kernel`; `#print axioms bounce_at` lists only `propext` and `Quot.sound`.
* `lean/Epoch.lean` (by hand, kernel): **a whole epoch with the block left open**. `epoch`: from the flip of width
  w (`Lf w`) with the window at the start of an A-mode orbit `oA`, and `oE` the E-mode orbit starting where `oA` is
  after N = 3·2^w bounces, the machine reaches `Lf (w + 1)` with the window at bounce N of `oE`, provided the block
  tape gets through `cnt oA .A N` A-sends, `cnt oA .E N` E-sends, `cnt oE .E N` E-sends and `cnt oE .A N` A-sends,
  in that order. Built from `epoch_L` and `bounce_at`. `cnt o s N` counts the s-sends of the first N bounces along
  o; **`cnt_closed`** gives it in closed form (pre-period sum, whole cycles, part of a cycle).
* `lean/Base.lean` (by hand; the run by `native_decide`): **the start-up**, `base`. From blank tape, at step
  31,860,224, the run is at the E→A flip of width 13 (`Lf 13`, state A at the seam) with the window at the start of
  the A-orbit `oA13` (t = `0111000100010011`) and the block `2122102` (base 3, lowest first; v = 1616) followed by
  2,668 zero words and blank tape. The 31.9 million steps are evaluated by compiled code (`base_eval`), so `base`
  trusts Lean's compiler as well as the kernel; the matching of the tape to these forms is kernel-checked.
* `lean/Sched.lean` (by hand; tables from `py/sched_tables.py`, kernel): **the window schedule for every width**.
  `oA w` / `oE w` (w ≥ 13): the A-orbit at the flip of width w and the E-orbit after it, by (w - 13) mod 54
  (`oA 13 = oA13`). `join1`: A-mode ends where E-mode starts; `join2`: E-mode ends at the flip of width w + 1 (2^w
  mod 81 has period 54, checked over the 54 residues). The epoch's four send counts `aA`, `eA`, `eE`, `aE` as closed
  forms (`cntF`) equal to `cnt` (`aA_eq` ...); A-mode's A-sends and E-mode's E-sends come only from the pre-period
  (`aA_pre`, `eE_pre`), and `aA w` is 0, 8, 16, 32 or 40 (`aA_vals`). Values at w = 13, 14, 40, 60, 66-68 checked by
  `decide` and equal to `py/epochproof.py`'s (all of w = 13..60 agree in `py/sched_tables.py`).
* `lean/Endk.lean`, `lean/Arrive.lean` (generated by `py/endk_lean.py`, kernel): the end counters with 3, 4 and 5
  words (`pk k i`, cycles of 9, 27 and 81 E-sends, two row words per cycle), **`visits`** (any number of E-sends,
  counted), the arrivals of a travelling `2 1` that the run makes (all 9 phases of the 3-word counter, all 27 of the
  4-word counter, the 7 phases of the 5-word counter that occur; table `arrD`, `arr_ok`), the plain end
  (`visits_plain`) and the birth of the first counter (`arr_plain`, width 36). `Chain.lean`'s `cleanupN` now needs
  only that the clean-up stops within its fuel and has `stp` zero digits above it.
* `lean/EpochB.lean` (by hand, kernel): **the block through one epoch**. `FS`: the data at a flip (width w, the
  number v with n base-3 digits, K more zero digits, the end: blank or a k-word counter at phase i with m row words);
  `Flip s` the configuration. `blockStep` takes the A-mode's A-sends, all `eA + eE` E-sends (the clean-up `ccnt`; if
  it stops at the pair, its travel and arrival `arrv`; then visits `visE`) and the E-mode's A-sends, which write
  `aE w` into the zero digits; **`blockStep_sound`**: `blockStep s = some s'` gives `Reaches (Flip s) (Flip s')`
  (from `epoch`, `join1`, `join2`). The four counts in closed form per residue (`tabs_ok`, `aA_f` ...: `aA` and `eE`
  are constants, `eA = 16·⌊(3·2^w - p)/81⌋ + q`, `aE = 32·⌊(3·2^w - p)/243⌋ + q`). `runB_sound`, `base13`.
  (`Chain.lean`'s `cnt` is renamed `ccnt`, since `Epoch.lean` has a `cnt` of its own.)
* `lean/EpochG.lean` (by hand, kernel): `run318`: the 305 block steps from width 13 to width 318 (20 s), where the
  3-word counter has come to stay with Z0 = 40,722,649,898 zero digits in front of it. `clean_term`: the clean-up
  of any u < 3^n + 6 stops within n + 10 steps at 0 or at the pair. `gstep`: from any flip with the 3-word counter,
  Z0 digits in front of it and at most `nb w = 16(⌊w/25⌋ + 1) + 4` digits in the number, the block step goes through
  and gives a flip of the same kind, for every w ≤ 63,629,140,424 (then nb w + 12 ≤ Z0: `gok_term`, the clean-up
  dropping top digits needs at most 12 zero digits above the number). **`no_halt_bound`**: for every W from 318 to
  63,629,140,425 the machine reaches the E→A flip of width W.
* `lean/Filling.lean` (by hand, kernel): `two_pow_W2`: 2^64,543,872,999 ≤ 3^(Z0 - 12), from
  2^14,067,975 ≤ 3^8,875,904 and 2^3,699 ≤ 3^2,334 (checked by the kernel) and 64,543,872,999 = 4588 · 14,067,975 +
  3,699. `gstep2`: `gstep` with the bound `Z0 - 12`. **`no_halt_filling`**: for every W from 318 to 64,543,873,000
  the machine reaches the E→A flip of width W. `front_halt`: a visit that crosses zero digits and meets `1101` and
  then a 0 cell halts (the last step of the halting branch of the filling).
* `lean/Carry.lean` (kernel; chains generated by `py/carry_chains.py`): the collision's carries at the end. With the
  3-word counter at phase 7 (`1100 1100 1101`), a tail of base-3 words (0 = `1000`, 1 = `1001`, 2 = `1011`) and the
  row behind it, one A-send runs a one-way transducer through the tail (`pT`/`qT`: P: 1→2 stop, 0→1 then Q, 2→0 then
  Q; Q: 0→2 stop, 1→0 stop, 2→1 stay) and comes back in D: **`carry`** for every digit list, **`carries_ok`** for c
  carries, counted. **`chain0` … `chain8`**: from a clean end (counter, then the row) at any phase, at most 4 A-sends
  reach phase 7 with the tail still empty and the row 0 to 5 words longer (`rowTrip`: phases 1, 2, 5, 8 send the head
  over the whole row, which gains one word per trip).
* `lean/Tail.lean` (kernel; sends generated by `py/tail_steps.py`): the 3-word end counter's 17 sends (A and E at
  each phase; the A-send at phase 7 is the carry) for every tail. The head leaves the counter to the right only in F
  and comes back in C (a trip, `Trip T T'`): 11 sends leave the tail untouched, the A-sends at phases 1, 2, 5, 8 make
  4, 2, 1, 1 trips and the E-sends at phases 2 and 6 one each. Trips: `Trip.ones` (skip row words), `trip_rowend`
  (`1^m 0` to `1^(m+1) 0`), **`trip_defect`** (`1^a 2 0 1^(b+1)` to `1^(a+1) 2 0 1^b`), local rules `0 x` to
  `0 x*`, `0 x*` to `1 x`, `2 0 y`, `2 1 y`, `2 2 1`.
* `lean/TripE.lean` (kernel): a trip is the block's E-send. Reading the tail lowest first with `1001` = 0, `1000` = 1,
  `1011` = 2 (`cw`, `tnum`), a trip skips the zero digits and at the lowest nonzero digit does 1 → h (the next word
  marked, `tnumM`), h → 0, 2 → 0 with the number above gaining 4 (four E-runs `incE`, each +1): **`trip_esend`**,
  for every v with v + 4 < 3^n, `Lo` and `gain` as in `Block.lean`.
* `lean/Far.lean` (kernel): the far counter (`1011`, a block with `0011` = 0, `0001` = 1, `0111` = 2, then Z zero
  words `0110`, then blank): **`far_trip`**, a trip adds 2 to the block, for every block and Z, an overflow adding
  a zero word on the blank (`zwalk`); `far_trip_val`: N' + 3^k·ΔZ = N + 2, N' < 3^k (k = 0: Z grows by 2).
* `lean/NormMap.lean` (kernel, no imports; written in the collision thread): the clean-up map `g u = u/3 + 4` if
  `u % 3 = 2`, else `u/3`; **`reach`**: every orbit reaches 0 or the fixed point 5; **`reach_log`**: from
  u < 3^k + 6 within k + 4 steps. `lean/NormLink.lean`: one step of `g` is one trip (`norm_two`, u % 3 = 2) or two
  trips through the half digit (`norm_one`, u % 3 = 1) on the tail `3^j·u`.
* `lean/FarArr.lean` (kernel, about 2 minutes; arrivals generated by `py/far_arrive.py`): `far_trip_gen`, a trip
  through the far counter with any tape after its block, each overflow one E-send into it (`ESendB`; `zwalk_es` for
  zero words, **`region_esend`** for a Block-coded region: `Block.esend`'s arithmetic). L5, `farr<i>`: a walking
  defect `2 0` arriving at `farT ds Z` (all 121 blocks with k ≤ 4, any Z) gives the standard far shape after two
  trips: `1^2 1011`, a block of k (110 cases), k - 1 (8) or k - 2 (3) digits, then a region (Block-coded except in
  those 3, where it holds `0110` and then block words), then zero words; up to 4 zero words are absorbed. L6,
  **`form`**: a walking defect `1^a 2 0 1^b` at the row end becomes the far counter `farT [0,0,0,0] 0` in b + 2
  trips.
* `lean/FarGad.lean` (kernel, about 1 minute; generated by `py/far_gadgets.py`): the far end with **any tape behind
  the words a step touches** (that tape only receives E-sends, `ESn w X X'`). **`garr<i>`**: an arrival at the far
  counter `1011 ds` (all 121 blocks) needs only c ≤ 4 zero words after the block and sends w ≤ 5 E-sends into
  whatever follows them. **`harr<i>`** and **`garr4x<i>`**: arrivals at two other far shapes found by simulation (a
  digit behind one zero word; the words `0110 1101 1011`), needing no zero words. **`x4`**: an E-send into
  `0110 1101 1011 X` is four E-sends into X; `hole`, `hole_trip`, `x4_trip`: the trips of those shapes.
  **`s3halt<k>`**: a trip into `1011 2^k 1011 0010` halts (see `collision/README.md`, "The far end's shapes").
* `lean/UpCounter.lean` (kernel, about 1 minute; generated part by `py/up_counter.py`): the up-counter shape
  `1011 ds 1011 U` for **every** U ≡ 0 (mod 3). `csend0`, `incrU`, **`up_trip_num`**: a trip adds 2 to the block
  (`incC`: an overflow leaves the top digit at 1) and 12 to U per overflow, back in C. **`uarr<i>`** (121 blocks):
  arrivals send C-sends then E-sends into U and keep its lowest digit 0 (`up_sends`). **`TripB.row`**: a trip that
  comes back in B turns the row word in front from `1001` into `1000` and comes back in C. `sa..sd`: the shapes
  with no block, their trips and arrivals. **`tarr<i>`**: 19 arrivals that halt if they come within about 3^j
  trips of an arrival that left a `0000` top word.
* `lean/Gap.lean` (kernel): `step_bound`, `burst_bound`, `run_bound`, **`front_le`**/**`arrival_gap`**: from a clean
  tail, after t clean-up steps and b bursts of at most 3^L0 carries, v < 2·3^(L0+t+b), so the walking defect's front
  is at most L0 + t + b words in; checked against exact trips by `collision/farend/gap_check.py`.
* `lean/Blank.lean`: the halting configurations (only F reading 0 halts), no halt in 10^7 steps.

No `sorry`; `#print axioms nonhalting_of_transients`, `#print axioms no_halt_bound` and `#print axioms no_halt_filling` list only `propext`, `Classical.choice`, `Quot.sound` and the
`native_decide` evaluation of the start-up.

## Status and the remaining gap

(7 December 2026: the hypothesis below fails at w = 36 in the epoch model; see "The transients tabulated". The text
of this section is the state of 15 November.)

Open. Non-halting is exactly the hypothesis of `nonhalting_of_transients`: each B-overflow transient ends at a
steady visit. The dedicated pass that was meant to prove it found instead why it is hard (see "Why the remaining
lemma is hard" above): the transient leaves the block with base-3 digits that depend on the width
number-theoretically, the block is not safe under arbitrary sends (so no regular invariant), and one digit pattern
(`2 1`) turns the short clean-up into a walk along the whole block whose length is of the same order as the binary
counter's remaining room.

What can be said honestly: the run follows the odometer model exactly for 1.1 * 10^17 steps (16 transients, each
ending in a steady visit after at most 366 bounces); no halt was found; a halt, if any, lies inside or right after a
B-overflow transient at width 29 or more (Lean proves this only for the first transient; beyond it the claim rests
on the exact simulation). There is no heuristic argument of the usual kind either way: each transient is one more
draw of block digits, the dangerous-looking draws have a positive density in a naive model (about 1/9 for the pair
`2 1` in the lowest places, though none occurred in 16), and what such a draw does at large width is not known.

### Next steps

- Decide what a travelling `2 1` pattern does at realistic sizes: start `c/seam.c` (or an `odo`-style accelerated
  version of it) at an E->A flip with the block overwritten, for w = 13..25 and m as in the run, and see whether the
  run reaches a steady visit, flips to E-mode with a dirty block, or halts. This is the cheapest experiment that
  could change the picture (a halting mechanism, or evidence that the pattern is harmless).
- Find the closed form of the block digits at the end of E-mode as a function of w (the number of E-mode bounces
  is fixed by L, the window counts them in base 3 with period 3 * 81, the carries become A-sends): then the question
  "does the low pair ever equal 2 1" becomes an explicit one about 2^w in base 3.
- Lean: connect `Dense.lean` to the window (a finite table: 81 A-mode and 3 E-mode window steps, provable by
  `decide` once the window is a `List Bool` of length 63) and prove the A-send / E-send rules of the block by
  induction on the zero prefix. With these, `steady_step` could be re-proved in a few lines and the E-mode loop
  becomes an induction over L's increments.
- Accelerate further (skip whole steady epochs with the visit rule) to see more than 16 transients.

Tape samples (periodic notation, `w^k` is the word w repeated k times; `X>b` is the head in state X on symbol b; a long middle is cut with `...`):

- step 10,000,000: `10 011^3 010011^7 011^2 010 011^5 1011011^2 1011^3 0111^4 010011^2 011^3 1011^1192 C>1 1001^236 1`
- step 100,000,000: `100110^2 110^4 100110^2 110^6 10 011^5 010 011^3 1011011^2 1011^3 0111^4 010011^3 0111^3998 011 A>1 1001^907 1`
- step 1,000,000,000: `110^4 100110^3 110^6 10 011^11 0100 1^3 011^2 10^2 0111^3 011^2 1011^4 011^6 1011^1088 10 B>1 0110^14656 011`

## Deciders tried (F11, 13 November 2026)

None closes. Each reaches a halting configuration in its abstraction, which says nothing about halting.

- n-gram CPS (`tools/c/ngramcps.c`), equal widths on both sides: a halting local configuration is reached with plain up to width 18, history 1 up to width 14, history 2 up to width 13, history 3 up to width 11, LRU history up to width 13 (larger widths ran out of the 150 s or 60 million configuration budget).
- n-gram CPS with every cell tagged by its position mod p: fails for p = 2 up to width 16, p = 3 up to width 20, p = 4 up to width 20, p = 6 up to width 20.
- Run-length windows (the K nearest runs of equal macro cells on each side, run lengths kept exactly below T and mod M above): fails for all 72 parameter sets (cells of 1 to 4 bits, K = 2, 4, 6, T = 2, 4, M = 1, 2, 4).
- Two-automaton closed tape language by SAT (a deterministic automaton reading each side inward, n states each, CaDiCaL): no solution for n = 2..8; n = 9 not finished in 150 s.

## Where a halt can come from

`lean/Route.lean` (kernel, written by `py/route.py`): `halt_route`, two steps before any halt the machine is in one
of: E with 0 under the head, 1 right, 0 two right.

## One simulator for the three machines with this table (25 December 2026)

[`tools/trio/`](../../tools/trio/README.md) runs this machine and the other two holdouts with the same table with one
program that keeps the whole tape and the exact number of steps. **No halt up to counter width 6,000, 10^3,611 steps**
(measured, not proved).
It meets the same changes of form as `py/rlmodel.py`, at the same widths (36, 74, 317), and none after 317. Its 16 flip steps up to 101,213,336,369,863,186 are those of `c/odo.c`.
Its tapes and step counts were compared with the machine itself, on this run and on 6,200 random tapes, 2,485 of which halt.

### When the long block fills up (25 December 2026)

The long block (40,722,649,898 words) fills up near counter width 6.45·10^10, far beyond any run. A Lean proof shows that a full block of
any length acts on the tape behind it like a short one ([`FullBlock.lean`](../../tools/trio/lean/FullBlock.lean)), so the
filling was computed on short blocks whose power of 3 compares with a power of 2 in nearly the same way: all 162 states of the
small counters with a block of 99 words, and 30 random variants. **None halts.** The full block stays, and a new, far longer
block starts behind it with a new small counter, which is the old form one level up. Not a proof for the real tape.

**Other fillings can halt** (corrected on 25 December 2026). With other leading digits, 1 of 657 made-up fillings of
`1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD` halts, and 0 of 201 and 0 of 150 of the other two machines. Every later filling has
new leading digits, so each may be another chance to halt. Details: [`tools/trio/`](../../tools/trio/README.md#when-the-long-block-fills-up).

### The first twelve cells right of the seam, in Lean (27 December 2026)

[`Prefix3.lean`](../../tools/trio/lean/Prefix3.lean) (kernel only) proves that from width 2 on the twelve cells right of the
seam divide the clock's visits by three, for every width: of the `3 * 2^k` visits in `A`, every third goes on twice in `E`;
of the `3 * 2^k` visits in `E`, two of each three go on in `F`. So the machine never halts if the tape behind them,
`1001 1001 1001 1` after 508 steps, answers `2 * 2^k` visits in `E` and then `2 * 2^k` in `F`, each coming back in `C`
(`machine3_of_answers`).

[`Digits3.lean`](../../tools/trio/lean/Digits3.lean) (kernel only) peels off the next four words, a block of three base-3
digits and a top digit, for every width: `E` visits count in it and pass on one look in `C` per 27, `F` visits wipe it within
six visits and then each go on as two visits in `E`. So the machine never halts if the tape behind, `0011 0001 0001`
after 1,998 steps, answers an explicit word `sched (2^k)` of looks and `E` visits in every width, each coming back in `B`
(`machine3_of_sched`).

[`Block3.lean`](../../tools/trio/lean/Block3.lean) (kernel only) peels off the next four words, four base-3 digits
`0011 0001 0111`, for every width from 7 on: `E` visits count in them and pass on one `E` per 81, looks wipe them within
eight looks and then go on unchanged. So the machine never halts if the tape behind, `0110 0110 0000 0110 1100 0100 1100 01`
after 48,182 steps, answers an explicit word `sched3 (2^k)` in every width (`machine3_of_sched3`). The fourth layer is
decoded too ([`Long4.lean`](../../tools/trio/lean/Long4.lean)): from width 13 the tape behind is `(011)^6`, which
multiplies every visit by 8, and one long block of base-3 digits. **The machine never halts if an explicit map on lists of
digits, started at width 13, never breaks off** (`machine3_of_model`; the start is evaluated by compiled code, the rest by
the kernel). Run in Python, the map does not break through width 29 (`tools/trio/model4.py`). Whether it ever does is the
open question. It does break at width 36, where the wipe of the low digits leaves a pair `2 1` that walks the whole block
of 40,722,649,898 digits; past the end the tape becomes a list of layers, each copies of `011` and a block of digits, and
[`Layers.lean`](../../tools/trio/lean/Layers.lean) proves the same reduction for any list of layers (`machine3_of_layers`).
The step where a small block loses its top digit (first at width 74) is in Lean too. Run in Python
(`tools/trio/layers.py`), the layered map goes on with no break through width 14,286, the blocks shortening at widths 74
and 317 as in the exact run. On paper (checked by `layers.py --invariant`), it never breaks before the long block overflows
near width 6.45·10^10: in every width the long block is wiped clean, the small counter can only lose digits, and the third
block is wiped clean. Past that point is open.

### No halt before the long block fills, in Lean (27 December 2026)

**The machine reaches width 64,543,872,998 with its long block of 40,722,649,898 digits, so it does not halt in the first
2^64,543,872,998 steps** (`machine3_reaches`, `machine3_runs` in [`Bound.lean`](../../tools/trio/lean/Bound.lean), checked by the kernel, except the start at width 13 by compiled code). This bound is not new for this machine: `no_halt_filling` reaches width 64,543,873,000 by another route. New is that the same proof covers all three machines.
In every width the blocks in front are wiped clean, and the counter at the far end, once it has at most three digits, can only get shorter.

What the filling does stays open. On shortened tapes with nearly the real leading digits, none of 200 halts (119 come back to the old form
one level up within 700 widths, the rest not yet). But fillings of other lengths can halt (lengths 217 and 248, the same in two programs), and the leading digits alone do not decide the
outcome; it depends on all digits of 2^k. Details:
[`tools/trio/`](../../tools/trio/README.md#the-filling-again-with-a-model-of-the-joints-27-december-2026).

### The real tape passes the filling (27 December 2026)

All 4·10^10 base-3 digits of 2^64,543,872,940 were computed, and the real tape was followed through the filling with them. **It does not halt there**:
at width 64,543,873,025 the old block has lost one digit and a new, far longer block grows behind it. The halting branch of 25 December
(1 in 27, width 64,543,873,020) is not taken. The new counter behind the new block can be in 81 states, and which one is not known; 57 of the 81 come back to the
old form one level up by width 64,543,873,302; the other 24 were followed for about 45 to 285 widths behind the filling, without a halt, and then given up. This is computed, not proved in Lean. Details:
[`tools/trio/`](../../tools/trio/README.md#the-real-tape-of-the-third-machine-passes-its-filling-27-december-2026).

**The state of the new counter does not matter.** It cannot be computed (it depends on the wipes of all earlier widths), but starting from all 81 states
and trying every remainder of the unknown number of looks gives a closed list of 411 forms, none of which halts (`tools/trio/tailsys.py`). So, as a
computation and not a proof, the machine does not halt before the new block fills, near width 2^64,543,873,030.

**The closed list is now a proof.** `second_block_runs` in [`Behind.lean`](../../tools/trio/lean/Behind.lean) (checked by the kernel, nothing compiled): from any tape of the
form that comes after the filling, whichever of the forms stands behind the new long block, the machine does not halt before that block fills.

**From blank tape to that list, in Lean, with 14 computed numbers.** `blank_reaches_list` in [`Passage.lean`](../../tools/trio/lean/Passage.lean): the run from blank tape comes to a
tape of the closed list, whatever the state of the counter, and `blank_runs`: no halt in the first 2^(2^64,543,873,018) steps. Both assume `Counts`, 14 statements that say how
many looks clear the long block in 14 widths, 13 of them only modulo 54. Each depends on 4·10^10 digits; `pow3` has computed them, Lean has not. So the whole statement rests on that
computation and is not a complete proof. The numbers cannot simply be dropped: with other values the machine would halt in width 64,543,873,020 (`values.py`, a model). The 7 of the
widths 018 to 024 seem to be enough. After the second long block fills nothing is known. Details:
[`tools/trio/`](../../tools/trio/README.md#from-blank-tape-to-the-closed-list-in-lean-27-december-2026).

## Pages

- [`pages/holdouts/1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC/explainer.html`](../../pages/holdouts/1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC/explainer.html)
- [`pages/holdouts/1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC/proof-status.html`](../../pages/holdouts/1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC/lean/check.sh   # about 12 minutes
cd holdouts/1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC
gcc -O2 -o /tmp/visits c/visits.c && /tmp/visits 20000000000     # the model against simulation, about 90 s
python3 py/counter.py check                                       # the symbolic middle cases
python3 py/glue.py check                                          # the A-overflow middles
python3 py/glue.py transients                                     # the 81 B-overflows up to their exit visits
gcc -O2 -o /tmp/odo c/odo.c
/tmp/odo 3000000000 plain 1000 | grep hash > /tmp/p.txt; /tmp/odo 3000000000 x 1000 | grep hash > /tmp/a.txt
cmp /tmp/p.txt /tmp/a.txt && wc -l /tmp/p.txt                     # 223 equal tape hashes: the skipping is exact
/tmp/odo 4000000000000000                                         # the 16 transients, exact, accelerated (needs 2 GB)
python3 py/block.py rules; python3 py/block.py halt               # the block's send rules; an unsafe send sequence
gcc -O2 -o /tmp/seam c/seam.c && /tmp/seam 9 0 0 200 400000000 7 21 0000 0   # the travelling 2 1 pattern
python3 py/glue.py overflow > lean/Overflow.lean; python3 py/glue.py steps > lean/Steps.lean   # regenerate
python3 py/far_arrive.py --check     # FarArr.lean's arrival tables
python3 py/tail_steps.py --check     # Tail.lean's send lemmas
python3 py/carry_chains.py --check   # the carry transducer against simulation; Carry.lean's chains
python3 py/epochs.py check          # the 16 transients, v(w) = 8*floor((2^(w+1)-7)/81) and period 54 to w = 1200 (20 s)
python3 py/epochs.py flip36         # real machine from the w = 36 flip against the model (1 s)
python3 py/epochs.py table 400      # results/transients-w13-400.txt (about 15 minutes)
python3 py/rlmodel.py 2359          # results/rlmodel-w13-2359.txt (about 2 hours)
gcc -O2 -o /tmp/lonly c/lonly.c && /tmp/lonly 13 1 24 && /tmp/lonly 13 3 24   # L alone: 3*2^w bounces per mode
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE`](../1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE/README.md): rename A→C, B→D, C→E, D→A, E→B, F→F; it is this table started in state D
- [`1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD`](../1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD/README.md): rename A→B, B→C, C→D, D→E, E→A, F→F; it is this table started in state E

<!-- end of related machines -->
