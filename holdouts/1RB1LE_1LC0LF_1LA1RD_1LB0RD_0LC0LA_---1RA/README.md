# 1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA

bbchallenge id 5088. One of the six-state holdouts whose halting from blank tape is open. It is a binary counter (overflows doubling in time) in epochs.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LE |
| B | 1LC | 0LF |
| C | 1LA | 1RD |
| D | 1LB | 0RD |
| E | 0LC | 0LA |
| F | --- | 1RA |

## Status

Open. Lean (`lean/`): a token model that covers every case (`Tokens.lean`): **the machine halts if and only if the token
run reaches an E frame whose first gap is 1 and whose second gap is not 0** (`halts_iff`, `mstep_none_iff`); the laws
that let it jump exponentially far (`Jumps.lean`); a checked simulator built on them, with no halt in 2^83 steps by the
kernel and in 2^455 steps by `native_decide` (`FastRun.lean`); a faster one, with no halt in 2^817,512 steps by `native_decide`
(`Runs.lean`, `LongRun.lean`). A regular list of gaps is safe until the word on the
right is used up again, so **a halt needs an irregular list at such a time, later than step 2^83** (`Safety.lean`), and with only digits
right of the head and no nonzero gap left of it, the next such list is regular (`Digits.lean`). C++
(`c/tokens.cpp`): no halt in 2^25036 steps. The overflow and epoch laws below are measured, not proved.

## Token model

A frame is the tape when A reads a 0: gaps on the left (gap g = g cells 0, then a 1), p ones right of the head, then
blocks (block b = a 0, then b ones). The rules (nearest token first, a missing block counts as 1, then 0):

| frame | next frame |
|---|---|
| p ≥ 1 | the p ones become p gaps 0 |
| p = 0, blocks b ≥ 2, x | new gap b - 2, p = 3 + x |
| p = 0, blocks 1, x | E walks back with 4 + x ones behind it |
| E, gaps 0 0 | one block is written, E goes on with 1 one |
| E, gaps 0, g ≥ 1 | the gap falls by 1, p = 0 |
| E, gap 2 | used up, E goes on with 2 ones |
| E, gap g ≥ 3 | the gap falls by 3, p = 1 |
| E, gaps 1, 0 | the 1 is used up, p = k + 1 for k ones behind E |
| E, gap 1, next gap ≥ 1 or none | **halt** |

A block `1^(4d+1)` is a digit d. One trip of the head over the word right of it applies a map that does not depend on
the left (`trip_zero`, `trip_succ`): `d 0 e r -> 0^(2d) (e+1) r` and `d (c+1) s -> 0^(2d+1) (c+1) s'`, where s' is s
after 2^c trips. So 2^d trips merge `d 0 e` into `d+e+1`, and 2^d trips over `d (c+1) s` are 2^c trips over s
(`trips_merge`, `trips_pass`). The left tape counts with them: 2^b trips take the first gap down by 4 and the first digit
from b + 1 to b + 2 (`count_up`), or push a gap 3 and take the digit from b + 2 to b + 1 (`count_down`).

**What the deep run shows.** The word right of the head is used up at about 2^50, 2^86, 2^156, 2^235, 2^458, 2^738,
2^912, 2^1932, 2^3022, 2^4211, 2^9638, 2^15828 and 2^25036 steps. Each time the last block of the tape leaves a block that is 2 mod 4 behind it (2,
then 6, 10, ...), the only blocks that are not digits. When such a block comes to the front an odd number of gaps 0
is pushed and the residues mod 4 of the gaps no longer protect the machine from the halting pattern.

**Regular lists are safe** (`lean/Safety.lean`, proved). Call a time when the word is used up and p is odd and at least 7 a
reset. Only gaps and p ones are left then. Call the list of gaps regular if its nonzero gaps are 3 mod 4 with multiples
of 4 gaps 0 between them, before the first and after the last; one more gap 0 at the far left end is allowed, and the bit
says whether it is there.

- `safe`: from a reset with a regular list, any odd p ≥ 7, the machine cannot halt before the next reset. So one
  irregularity alone does no harm; two must meet, and the first has to be left over at a reset.
- `halt_needs_irregular`: a halt from blank tape comes after a reset with an irregular list, later than step 2^83
  (`native_decide`: later than step 2^455).
- `regular_can_halt`: it may halt after the next reset, for example from the single gap 7 with p = 7.

The proof is a closed tape language: two automata with 209 and 135 states read the two sides of the head, and 5,670 triples
of a state and two automaton states are closed under every step, contain no halt, and can be left only at the next reset or
into an endless loop (`loop_not_halts`). `py/safety.py` finds them in a few seconds; the kernel checks them in about 20.

**After a digit moment the next list is regular** (`lean/Digits.lean`, proved). Between two resets there are often times
with only gaps 0 left of the head, n of them with n = 0 or 1 mod 4, and only digits, at least one, before a last block that
is a positive multiple of 4. Call such a time a digit moment.

- `digits_safe`: from a digit moment the machine cannot halt before the next reset, and the list there is regular. The digits
  and their number do not matter.
- `digits_then_two`: so a halt after a digit moment has to pass two resets at least.

So an irregular list can follow a regular one only when there is no digit moment between them. The proof is a second closed
language, 95 and 74 automaton states and 920 triples. The converse is nearly true: of 90,732 random runs from regular
lists (`resets.py moments`) the next list was regular in all 74,859 with a digit moment and in 9 of the 15,873 without.

**The law of the resets** (`py/resets.py`, measured, not proved).

- *It almost always disappears in time.* Write A(m) for a reset with p = 4m + 3 and B(m) for one with p = 9 and 4m gaps 0
  next to the head. For m ≥ 2 the next list is clean again, and the next reset is

  | bit | A(m) | B(m) |
  |---|---|---|
  | 0 | B(m) | A(m + 2) |
  | 1 | A(m - 1) | B(m) |

  This held at all 15 steps of the real run since 2^13 steps (the resets are A2 B2 B2 A4 B4 B4 B4 A6 A5 A4 B4 A6 A5 B5 B5
  B5), and
  6,342 times out of 6,342 from random lists that end like the real ones (`... 3 0^36 3 0^32 3 0^12 3 0^8 3 0^36 3`).
- *It needs a long right end.* From random regular lists that end in `3 0^(4z) 3`, m = 2 to 6 (`resets.py ends`), the
  law fails always for z = 0, in 59% of the trials for z = 1, 13% for z = 3, 2% for z = 5 and 1 of 3,159 for z = 9. The
  real run has had z = 9 at every reset since about step 2^22. So the law is not a theorem about all regular lists; a proof has
  to use how long the list is.
- *With two more runs of the real right end no failure is left.* Lists that end in `3 0^8 3 0^36 3`, or in one of three longer
  parts of a real right end, with every choice of up to 4 further gaps (3 or 7, runs of 0, 4 or 8 gaps 0): the law held in all
  24,880 trials, and every one had a digit moment (`resets.py tails`). With `3 0^36 3` alone it failed for 5 of 6,220.
- *The right end freezes.* From A(6) at the real right end, more and more of it is the same at the next reset (`resets.py
  frozen`): the last 72, 89, 102, 310, 355, 858 and 1,737 gaps at seven resets in a row, with 37 to 1,134 digit
  moments between two resets.
- *The counter and the list separate.* Fix the list without its bit b (and without the last 4m gaps 0 of a B(m)), with a
  right end as long as above. `resets.py split` varies b, the kind and m = 1 to 6 for 13,606 random lists: all 244,908 next
  resets are the ones of the table with
  - the next bit b or 1 - b, the same choice for every b, kind and m: the list alone decides whether the bit changes;
  - the next list the same word W_b for every kind and m, after the prefix `3^(e-3) 7` at the far left end, e = m' + b with m' the
    next m (no prefix for e = 2).

  So the long list never feels the counter, only the bit, and the counter feels only whether the bit changes. (m sits in
  the last block of the tape, which the head carries along unread until the digits are used up.) The table holds for B(1) too.
- *The bit is as good as random.* In 3,735 random runs of four resets (`./tokens bits`) the 16 patterns of changes came 198 to
  298 times each, 233 on average. So no rule in sight keeps the machine away from A(1).
- *A(1) is where the law stops.* The list after it, always B(1), is irregular: in the lists looked at it ends in
  `3 0^37 3 0^4`, with one gap 0 too many. Two irregularities can meet then. Whether that halts depends on the right end. Halts within two
  resets of A(1), from random lists that end in `3 0^(4z) 3`:

  | z | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
  |---|---|---|---|---|---|---|---|---|---|---|
  | halts | 0 | 1,055 | 165 | 109 | 39 | 6 | 3 | 1 | 1 | 0 |
  | visits | 3,907 | 3,922 | 3,839 | 3,900 | 3,896 | 3,961 | 3,874 | 3,949 | 3,856 | 3,959 |

- *With the real right end the machine recovers from A(1).* `./tokens recover` starts at A(1) with random lists whose right end is
  that of the real run for some runs of gaps 0, and stops at the next regular list with m ≥ 2:

  | runs of the real right end | visits | halts |
  |---|---|---|
  | 1 (`3 0^36 3`) | 693,855 | 6 |
  | 2 (`3 0^8 3 0^36 3`) | 540,177 | 0 |
  | 3 (`3 0^12 3 0^8 3 0^36 3`) | 395,346 | 0 |

  In the last two rows the next list but one after A(1) was regular in all but 492 visits: A(2) or B(m) with m ≥ 6 for bit 1,
  A(3) or B(1) for bit 0. (1,149 visits were cut off after 300,000 moves.) The real right end is 36 8 12 32 36 12 20 24 200 ...
  and does not change any more, and the whole list has 151,257 gaps, where these random ones have a few hundred.

So the bits do not seem to decide the question: even if m falls to 1, the machine recovers in every trial with a right end this
long. With fair bits the chance to fall from A(m) to A(1) is 0.618^(m-1) (the root of r² + r = 1), about 6% from the last reset
seen (B(5) with bit 1, which leads to A(7)), and a halt after it has a chance below 1 in 300,000 (none in 935,523 visits),
so a halt has a chance below about 1 in a million.

**Is a long right end enough? No** (`lean/LongEnd.lean`, proved). Take the last eight runs of gaps 0 of the real run and put
one more run 0^180 and a gap 175 to their left. `long_end_fails`: from its reset A(5) the machine reaches a reset with an
irregular list. So the far part of the list matters too. What was measured on the way:

- *A chain of smaller resets* (`resets.py chain 9,2,3,8 2`). Before the digits are used up the machine passes frames with an odd p,
  a regular list and only digits on the right. When the gaps are 3 with at least 8 gaps 0 between them, each of these takes one
  run 0^(4z) off the right end: p becomes 4z + 1, the digits get `1^2 0^(2z-4)` more, and the far end of the list gets a share of
  z - 1 of the weight. The rest of the list comes back as it was.
- *What a digit word is worth.* Let the capacity of a word be the sum of its digits with alternating signs plus half their number.
  A trip does not change it (`d 0 e -> 0^(2d) (e+1)` and `d c s -> 0^(2d+1) c s'` both keep it), and a word allows about
  2^capacity trips.
- *When it fails* (`resets.py heavy`). Let z_1, z_2, ... be the runs in groups of four gaps 0, from the right end, and z the last run, with a
  gap 4y - 1 behind it, y within 5 of z. With four and with eight runs of the real right end the next list was irregular only
  for z ≥ sum (z_i - 1) + 2: 0 of 3,939 and 0 of 428 lists below that, 13% from there on at first and all of them 14 above. So it takes
  a run and a gap that both weigh as much as everything to their right. The irregular lists that came up by themselves, about 1 in
  4,500 runs with two or three runs of the real right end, have this shape: `3 0^8 3 0^36 3 0^8 3 0^16 7 0^8 7 11 3 0^88 87 ...`.
- *It need not halt.* In 245,227 such lists, followed for up to four resets, there was no halt.
- *The real run is far from it.* In its lists from 6,594 to 151,257 gaps one run weighs more than everything to its right, the
  0^200 with 45 + m there, and the gap behind it is 3. Every other run beyond the first few is lighter by 28 or more.
- *Gaps and zeros balance.* At every reset looked at the sum of (g + 1)/4 over the nonzero gaps is the number of groups of four
  gaps 0 (without the last ones of a B(m)) plus m - 1 (m - 2 in some short lists): 30,913 = 30,909 + 4 at the last one.

## What it does

**Overflows.** An overflow is a time when E is at the left end of the tape and the tape reads
`E>0 1 0 1^(4n+1) 0 ...` (it comes 10 steps after a time with `E>1 1 0 1^(4n-3) ...`). Within an epoch n goes up by
one per overflow, so the left block grows by 4 cells, and the gaps follow

```
D(n+1) = 2 D(n) + 20
```

except at the overflows where the word to the right changes shape: in the epoch from step 513,974,658 the
correction is 20 at 33 of the 42 overflows up to step 6.4·10^9, and 36, 4, 112, -228, 80, 312, -304, 4 at the others
(`py/overflows.py`).

**Two phases in an epoch.** Write the tape at an overflow as `E>0 1 0 1^(4n+1) 0 w`. At the start of an epoch w
begins with a second block of the same length and a run of `0 1`s: `1^(4n+1) 0 1^(4n+1) (0 1)^r ...`, and each
overflow grows both blocks by 4 and uses up one `0 1` (`1^13 0 1^13 (0 1)^20 ...`, `1^17 0 1^17 (0 1)^19 ...`, from
step 513,975,146). When the run is used up (step 516,857,786: `1^61 0 1^65`) the second block stops at `1^61`, and
from then on each overflow changes w only further right, where a block `1^(4j+1)` grows through another run of
`0 1`s, one `0 1` per overflow (`0 1 0 1 0 1 0 1 0 1^9`, `... 1^13`, `... 1^17` at steps 6.06·10^8, 6.99·10^8,
8.83·10^8), and then a third level. So w is a slowly changing word of higher digits, each level a block walking
through a run of `0 1`s, the structure of a counter of counters.

**Epochs.** At steps 327,783, 378,432,855 and 513,974,658 the left block falls back to `1^5`
(`E>0 1 0 1^5 0 1^5 ...`) and a new epoch starts with a longer word; the width jumped from 238 cells at 10^8
steps to 419 at 10^9.

**Halting.** Only F0 halts; F is entered only from B1 (`0LF`), 11,363,688 times in 10^8 steps, always onto a 1.

## A faster proved run (27 December 2026)

**No halt in the first 2^817,512 steps** (more than 10^246,095), proved in Lean with `native_decide` (`runs_far`, `lean/LongRun.lean`,
1 minute, 5 GB). The C++ simulator stopped at 2^25,036. The kernel alone now gives 2^233 steps (`runs_kernel2`, `lean/Runs.lean`).

The program is `tools/lean/TM/DigitWord.lean`, proved in the kernel. It also runs the four machines with the table of
[`1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF`](../1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF/README.md), whose rules are the token rules above except near the ends of the tape.
`lean/Runs.lean` shows that the token rules here contain the ones it needs. It adds four things to the jumps of `Jumps.lean`:

- a digit crosses a whole stretch of gaps at once, because the trips it asks of the word behind add up to one number (`eat_sound`,
  `climb0`), and beyond the last gap it climbs for as long as the word behind allows (`climb_inf`);
- when the word behind can make only T of the 2^a trips a digit asks for, those T trips are made at once, and every binary digit 1 of T
  leaves one gap (`desc_sound`);
- `ask n s` answers n trips over a word s, or says after how many the word fails and in what frame; when a trip fails inside a digit,
  the rest of it is run on the spot, so no word is read again to find out how far it goes (`ask_ok`);
- equal neighbours in the lists of gaps and blocks are kept as one run.

The run takes 70 laps, a lap being one stay away from the blank left end.

## How far it was run

Token simulator (`c/tokens.cpp`, `py/tokens.py`): 2^25036 steps in 16 minutes, 2^4211 in 16
seconds; the same simulator checked in Lean:
2^455 steps. The faster simulator in Lean (section above): 2^817,512 steps in 1 minute. C cell by cell (`tools/c/tmrun.c`): 10^10 steps (n = 105 at step 6,419,556,126).

## Open questions

- The law of the resets as a theorem. By `digits_safe` the part about regular lists is reduced to one question: does the run
  from a reset with a long right end always reach a digit moment? The right end freezes, so its shape could be known, but
  no proof is in sight, for two reasons.
  - On the way there blocks that are 2 mod 4 are made and used up again and again, and the question is whether the last one is
    used up in time. That depends on how many trips the word on the right allows, which is exponential in its digits, and
    not on residues. A closed language cannot see it: from regular lists left of random digit words the next list is
    irregular in 5% of the trials with 3 digits and still in 2% with 11 (`resets.py words`).
  - The law stops at A(1), and nothing in sight keeps the bits from leading there.
- A long right end is not enough (`long_end_fails`). The statement to prove is: from a list in which no run of gaps 0 and gap
  behind it both weigh about as much as everything to their right, a digit moment is reached, and the next list has the
  same property. The first half looks within reach of an induction along the chain of smaller resets. For the second half there
  is no idea yet: new runs and new gaps are made at the far end at every reset, and nothing known bounds them by the part that
  is copied. The same has to be shown for the irregular list after A(1).
- The overflow law and the epoch change as theorems; both should follow from the jump laws.

## Earlier approaches

- Run-length frame map (`py/frames.py`, `lean/Pieces.lean`, `lean/Cases.lean`, `lean/Frames.lean`): frames
  are the two sides of the head as lists of runs; 165 cases, each proved by a symbolic run for all parameters
  and all lists, so the frame map is sound (`rlNext_sound`); the run from blank tape reaches its first frame and
  the first 100,000 frames exist (`native_decide`). Open: that the table is defined on every frame the machine reaches.
  That needs an invariant of the run lists closed under the table; `NGramClosure` in `bbtools.listframe` (n-grams
  of runs, lengths cut at 4) did not close for 1RB0RC_1LC0RE with n = 3 (the over-approximation reaches a frame
  that halts) and ran out of time with n = 4.
- Frame maps with scalar parameters (the method of 1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC) do not close here:
  `py/shapes.py 1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA 10000000 7` finds 316,491 distinct tape shapes at head turns in 10^7 steps, growing tenfold
  per decade (32 for that machine). A proof needs frames with a list parameter (the counter's digit word), and
  Lean pieces that act on the word by induction.

## First look

Growth class **fixed/power** (left: power, exponent 0.133; right: fixed,
exponent 0.088). After 1,000,000,000 steps: 420 cells visited (349 left of the
start, 50 right), 244 ones.

- left, step 698,523,614: `E>0 1 0 1^85 0 1^61 0 1 0 1 0 1 0 1 0 1 0 1^13 0 1 0 1 0 1^5 0 1^5 0 1 0 1 0 1^9 0 1 0 1^5 0 1^5 0 1^5 0 1 0 1^5 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1^13 0 1^5 0 1^5 0 1 0 1^5 0 1 0 1^5 0 1^9 0 1 0 1^5 0 1 0 1 0 1 0 1 0 1 0 1 0 1^5 0 1^5 0 1 0 1 0 1^5 0 1^5 0 1^5 0 1^5 0 1 0 1 0 1 0 1 0 1 0 1 0 1 `
- left, step 883,072,970: `E>0 1 0 1^89 0 1^61 0 1 0 1 0 1 0 1 0 1 0 1^17 0 1^5 0 1^5 0 1 0 1 0 1^9 0 1 0 1^5 0 1^5 0 1^5 0 1 0 1^5 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1^13 0 1^5 0 1^5 0 1 0 1^5 0 1 0 1^5 0 1^9 0 1 0 1^5 0 1 0 1 0 1 0 1 0 1 0 1 0 1^5 0 1^5 0 1 0 1 0 1^5 0 1^5 0 1^5 0 1^5 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 `

## Pages

- [`pages/holdouts/1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA/explainer.html`](../../pages/holdouts/1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA/explainer.html)
- [`pages/holdouts/1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA/proof-status.html`](../../pages/holdouts/1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA/lean/check.sh
holdouts/1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA/lean/check_long.sh     # the long run with compiled code (1 minute, 5 GB)
```
