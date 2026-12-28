# 1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD

bbchallenge id 52486. A six-state holdout, decided outside: it never halts (section below). Group G01.
**Family:** Glider collider with a unary counter (0111)^n at the slow end.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LC |
| B | 1RC | 1RA |
| C | 0RD | 1LE |
| D | 1RE | 1RF |
| E | 1LC | 0RB |
| F | --- | 1RD |

## Decided upstream (28 December 2026): never halts

busycoq's maintainer proved it directly in the BB6 branch: [`verify/BB164.v`](https://github.com/ccz181078/busycoq/blob/befa55e/verify/BB164.v) (commit befa55e), theorem `TM164.nonhalt`.
Compiled here the same day (Coq 8.20.1 at 9400a31, 82 s; only these axioms: PrimInt63 (machine integers); PArray (primitive arrays)). The proof reads the left side of the tape as stacks of binary words. Each request from the head gets a reply that does not depend on the rest of the tape; the finitely many kinds of row are generated and checked by computation, and an induction on the cost shows that every request is answered, so the run goes on forever.
The proof was not read line by line here, and `coqchk` was not run.

The rest of this file is this repository's own work, written while the question was open.

## What it does

The head shuttles out from the right end over the background word `1110111110`, which it rewrites in a second phase and back (proved in Lean). It turns back at a defect or passes it depending on the defect's shape, and the excursions follow the ruler sequence of a binary counter whose bits are the defects. At the left end sits a unary counter `(0111)^n`: n grows by one at each of the rare events at that end (17 events between 3929 and 2.27·10^9 steps, n from 6 to 22). Between the ends, domains of another pattern grow at the right end and dissolve into gliders that travel left.

### A counter fed by gliders

![defect picture](../../pages/holdouts/1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD/defects.png)

One row every 2 visits of the head to the right end, in state B (time runs down), 3·10^7 steps; dark where the background of period 10 is broken. The left end of the tape is at the left.

Almost everywhere the tape repeats `0 1^3 0 1^5`. At the right end, now and then, a patch of a different pattern starts growing with the tape (the black wedges). When a wedge stops growing it is eroded from its left side, and the erosion sends gliders to the left (the thin lines). At the left end the tape reads `0111 01 (0111)^n`: a number n written in unary. It goes up by one at each event at that end:

| step | n |
|---|---|
| 3929 | 6 |
| 5610 | 7 |
| 11471 | 8 |
| … | … |
| 471362435 | 20 |
| 980924104 | 21 |
| 2265696633 | 22 |

A binary counter. The head does not cross the whole tape each time. Leaving the right end, around 2·10^8 steps, it turns back after about 900 cells on every other excursion, after about 15,600 on every fourth, 22,900 on every eighth, 26,600 to 29,500 on every sixteenth and beyond: the ruler sequence 1, 2, 1, 3, 1, 2, 1, 4, … of a binary counter whose bits are the defects, each letting the head through on every other visit. The left end, and with it the unary counter, is reached only when every bit lets the head through: an overflow.

A halt needs F reading 0, which the background never offers. Whether some glider can bring the right pattern to the head is open.

## What is established

| level | claim | where |
|---|---|---|
| kernel | **The halting configurations.** The machine stops exactly when it reads the symbol of a halting transition (F0); the generated statement covers every configuration. | `step_none_iff`, `lean/Blank.lean` |
| kernel | **No halt in the first 10,000 steps.** The list simulator of the shared library, proved to agree with the machine's semantics, runs 10,000 steps from blank tape without a halt, evaluated by Lean's kernel. | `blank_runs_kernel`, `lean/Blank.lean` |
| native | **No halt in the first 10^7 steps.** The same run, evaluated by compiled code. | `blank_runs_native`, `lean/Blank.lean` |
| trusted | **No halt in the first 10^9 steps.** The C simulator `tools/c/triage.c` runs 10^9 steps without a halt; at the end 64,251 cells have been visited and 50,921 of them hold a 1. | `holdouts/triage.json` |
| kernel | **The sweeps over the background.** Right: B crosses `(1110111110)^n` in 22n steps, leaving `(0111010111)^n`; left: C crosses the same word, leaving `(1101110101)^n`; and the two rules that restore the word from the other phase (18n steps each). | `b_sweep`, `c_sweep`, `a_sweep`, `c_sweep2`, `lean/Rules.lean` |
| trusted | **A unary counter at the left end.** Each time the left end grows (steps 3929, 5610, 11471, 15584, 50005, 101010, 405859, 851096, 2437041, 6477694, 16747343, 27831296, 79148713, 162337150, 471362435, 980924104, 2265696633) it grows by exactly one cell, and the tape there reads `0111 01 (0111)^n 0101…` with n one more than at the previous event (n = 6 at 3929, 22 at 2265696633). | `py/analyse.py records` |
| trusted | **Excursions follow a binary ruler sequence.** Between consecutive visits of the head to the right end in state B, near 2·10^8 steps, the head turns back after about 900, 15,600, 900, 22,900, 900, 15,600, 900, 28,500, … cells: the ruler sequence of a binary counter, each defect passing the head on every other visit. | `py/analyse.py excursions` |
| heuristic | **Domains and gliders.** In the defect picture, regions of a different pattern (black wedges) grow at the right end; when one stops growing, it is eaten from its left edge and sends gliders to the left; gliders slow down near the left end. The intervals between counter events grow irregularly (ratios 1.4 to 4). | the picture `pages/holdouts/1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD/defects.png` |
| heuristic | **Growth shape: exp/sqrt.** Left of the start, the visited part of the tape grows like the logarithm of the step count: each new cell costs a roughly constant factor more time, the signature of a counter or of a Collatz-like map whose values are written on the tape (fitted exponent 0.049). Right of the start it grows like the square root of the step count, the signature of a head sweeping back and forth across the whole tape and adding a cell or a few at the end of each sweep (a bouncer-like shape) (fitted exponent 0.495). | `tools/py/bbtools/triage.py` |
| open | **Does it halt from blank tape?.** Not known. Next step: show that newborn breaks at the left end always separate, or find data that brings two together. | README.md, Further work |

Levels: kernel = checked by Lean's kernel; native = Lean with `native_decide`; trusted = a computation in this repository (C or Python) that is not formally verified; heuristic = an argument or an observation of pictures, not a proof.

## Data and breaks: the exact structure (27 December 2026)

This replaces the picture of gliders and domains by exact rules. On almost all of the tape **every other cell is a `1`,
and the cells between are free bits**. When the head passes over such a stretch it moves the bits by two cells and
complements them, whatever they are, so a pass out and back changes nothing (`left_pass`, `right_pass`, for every word).
The background `1110 111110`, the wedge `1110` and most of the "walls" above are only different words of bits.

All that happens, happens at the **breaks**, where the rhythm `1 x 1 x` slips by one cell: two neighbouring `0`s, or
any even run of `1`s between two `0`s. There are very few: 27 breaks on a tape of 1.2 billion cells. Read with the head
on the right, the bits behind a break being `e₁ e₂ …`:

| situation | what the head does | Lean (`lean/Breaks.lean`, every `j`) |
|---|---|---|
| free right end | turns back; the word gets the bits `1 0` more | `right_end`, `right_trip` |
| break, then `0^j 1 1 1` | turns back at the break; the break moves right by `j + 2` bits | `break_bounce` |
| break, then `0^j 1 0` | goes through to the left | `break_pass` |
| from the left, second bit after the break `1` | goes through to the right | `break_right`, `break_right'` |
| break whose run of bits ends at another break | **halts** | `breaks_touch_halts` |
| two breaks with `(10)^k` between them, one choice of data around | **halts**, for every `k` | `any_distance_halts` |

Not in Lean: a break followed by `0^j 1 1 0`, the remaining cases from the left, and the left end.

- **Why the ruler sequence.** A break lets the head through at about half of the visits, so the next break to the left is visited half as often and moves half
  as fast. This is why the distances between the breaks double.
- **Birth.** When the head gets through all of them it reaches the left end, the unary counter goes up by one, and a new
  break appears next to it. After the tenth birth the bits beside the counter are always one of two words,
  in turn (`111|10110110101111` and `10101111|1011011010101011101111`, `|` = break).
- **Death.** The first break moves faster than the tape grows; when it reaches the right end it disappears and
  leaves the tape without a break there. This is one wedge cycle.

`c/breaks.cpp` runs only the breaks. It agrees with the plain table on the whole tape at each of 6,000 round trips
from record 2002 (mode 5: five births, two deaths), and it runs 300,000,000 round trips in 5 minutes without a halt: the tape is then 1,200,002,445 cells long, with 30 births and 27 breaks. That is nine times as many cells as the 2.67·10^15 steps of `c/wrun.cpp` reached.

**Can it halt?** Only if two breaks come close enough, as far as seen: in random data a break alone never halted. Along the run the breaks move apart.
A finite proof was looked for and not found: the bits between the breaks become irregular as breaks pass over them, so
the set of words of a fixed length did not stay closed (it kept growing until the search was stopped), and in a long stretch `(10)^n` a break that arrives
in the wrong phase jumps across the whole stretch in one visit. New breaks start 3 to 22 bits apart, so births are the
likeliest place for a halt; the next section shows that they are orderly.

```sh
g++ -O2 -o /tmp/breaks holdouts/1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD/c/breaks.cpp
/tmp/breaks 2002 6000 5           # 1 s: compares with the plain table
/tmp/breaks 2002 30000000 1       # 30 s, 120 MB
/tmp/breaks 2002 8000000 3 6000   # 25 s: births on a shortened tape
```

## Many round trips at once: no halt in 10^400 steps (27 December 2026)

`lean/FarBreaks.lean` (kernel only) and `lean/FarRun.lean` (`native_decide`, `lean/check_far.sh`).

**The idea.** A break is a small reader: it takes bits from the gap on its right and gives bits away to the gap on its
left (`mv`, 16 moves; `mv_ok` proves each of them for all bits and every tape around them). It never touches the bits of
the next gap. So a break can work through its whole gap first and only count the visits it owes to the breaks on its
right; they are made when it runs out of bits (`Ch.node`, `pull`, `pull_loop`). Bits are kept as words with counts, and a
word that brings the reader back to its state is crossed any number of times at once (`per`). Three things are run by the
plain table on a window: the left end with its newest breaks, breaks that come close to each other, and the last steps
of a break at the right end.

**What it proves.** If the program `far i n P` finds a 1 at least `P` cells to the right, the machine has made `P` steps
from blank tape without a halt (`far_ok`). With `P = 10^400` it does (`far_400`). The true step count is about the
square of that.

**What the long run shows** (observed with an earlier version of the program in Python, to a tape of about 10^157 cells):

- Each gap is half as long as the next one, to better than 1 in 1,000 for the long gaps.
- Almost all bits lie in repeats of one word, `10101` in one of its rotations. Between the repeats stand short words, and
  there are few of them: about 3 to 5 runs and rests in each of the longest gaps, about 10 on average over all 490 gaps
  of the longest tape. The average grew slowly along the run, from 3 at 14 gaps to 6 at 171.
- From one death of a break at the right end to the next the tape becomes three times as long, and two or three breaks are
  born at the left end.

So the long gaps are regular, and the irregular part is the list of short words, which is made near the left end. The run
does not say that breaks stay apart for ever: the question is still open.

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD/lean/check_far.sh   # 23 minutes, 1 GB
```

## Can the breaks be proved to stay apart? A local rule is not enough (27 December 2026)

`py/gaps.py` (nothing here is proved in Lean).

**The measure.** Break A reads the gap on its right and writes the gap on its left, which the next break B reads. Over a
stretch of data A passes the head `p` times, and B needs `v` visits to read what A wrote. If `v - p` never fell below a
constant, B could not catch up with A over long data. An induction over the breaks would need exactly this.

- **On the real data it holds with room to spare.** In 457 gaps (514,196 bits, 60 tapes between round trips 2,000 and
  43,300) `v - p` grows by 0.17 to 0.37 per bit in every gap of 200 bits or more, and never falls by more than 2 inside a gap.
- **For all data it is false, and stays false after any number of breaks.** Three repeating patterns are written
  again as they were read, while `v - p` falls by 1 each time, for the right states of A and B: `(011)^2`, `0011011` and `00011011`
  (passes 2, visits needed 1). So "the data has been through n breaks" excludes them for no n.
  In the 457 gaps they occur only in stretches of at most 10 bits.
- **Close breaks do halt.** One gap of the tape at record 2,002 was filled with random bits, 100 times each, and run for 10^8 steps on
  the plain table: 19 halts for the gap of 5 bits, 16 for 12 bits, none for each of the six other gaps (1, 39, 44, 92, 194, 359 bits).

**Where the proof stops.** It needs a rule for the data that a break keeps, that bounds the stretches of these three patterns,
and that holds for the data written near the left end, where breaks are born a few bits apart. The words that occur do not
give one directly: in a larger sample the number of different words of 32 bits was still growing when the search stopped (37,988).

```sh
python3 py/gaps.py patterns      # 1 s
python3 py/gaps.py real          # 1 min
python3 py/gaps.py random 100    # 2 min on 4 cores
```

## The left end evolves on its own (27 December 2026)

Observed with `c/breaks.cpp`, reproduced by `py/left_end.py` (45 s); nothing in this section is proved.

- **It forgets the data on its right.** On a tape kept short by cutting it at the right and writing random words of
  `10`, `110` and `1110` there, three different choices of random data gave the same first 762 letters beside the
  left-end counter at every one of 1,923 births. The real run (25 births in 30,000,000 round trips) has the same births as
  the shortened one, on at least the first 900 letters printed. So the shortened tape shows what the left end of the
  real machine will do later: **15,806 births without a halt**, where the real run has had 30.
- **It repeats, for as far as could be tested.** Bits and breaks beside the counter, by distance:

| first letters | repeat every | from birth |
|---:|---:|---:|
| 20 | 2 births | 3 |
| 40 | 4 | 14 |
| 54 | 8 | 20 |
| 60 | 16 | 53 |
| 80 | 32 | 259 |
| 130 | 32 | 354 |
| 200 | 64 | 636 |
| 270 | 64 | 920 |
| 300 | 1,088 = 64 × 17 | 986 |
| 500 | 1,088 | 1,786 |
| 600 | none seen up to 1,800 | |

So close to the counter two breaks never meet, as far as this periodicity goes on. Further out, a break could only
catch up with the next one by the jump over a stretch `(10)^n`. Such stretches become about half as frequent with every
further `10` (longest seen within 800 letters: 13), while the gaps there are more than 160 bits.

**Two routes to a proof that are closed.**

- *Induction over the distance with doubling periods.* The periods 2, 4, ..., 64 double only up to 270 letters; the next
  one is 1,088 = 64 × 17. There is no regular step from one distance to the next to prove.
- *"At a safe distance a break never catches the next one, whatever the data."* False at every distance. `lean/Breaks.lean`,
  `any_distance_halts` (kernel only): for every `k` and every tape `L`, the tape `L 0 11 (1101)^k 11011 0101111111 01`, with the
  head on the blank to its right in state `E`, halts after `162 + 20k` steps. It has two breaks with the free bits `(10)^k` between
  them; the left one crosses the whole stretch in one visit. These tapes are not known to occur in the run from blank tape.

A proof therefore has to use which data the run writes between its breaks, in particular that a stretch `(10)^n` as long as
a gap never appears there. The number of different words of 48 bits keeps growing with the distance, so a finite set of words
is not enough for that.

*Correction:* an earlier version of this section said that the periods double without an end. Its table stopped at 250 letters.

*Correction:* an earlier version counted 52,054 births on shortened tapes of four lengths. They are the same births,
seen up to four times; the longest of these runs has 15,806.

## The wedge at the right end triples each cycle (23 December 2026)

Observed, not proved (found through the grammar read-out, `../F11_GRAMMAR.md`; exact numbers from `c/wrun.cpp`, see
the next section). The *wedge* is the stretch `(1110)^n` at the right end of the tape. Counting time in *records*
(the tape grows by one cell at the right per record), the wedge goes through cycles of two phases:

- **Refill.** Every record lengthens the wedge by one cell (four records per word).
- **Drain.** The wedge loses one word every 16 records and the domain left of it gains two words every 16 records,
  until the wedge is gone.

| cycle | wedge empty at record T | peak at record M | step of the peak | peak P (words) | P − 3·(previous P) |
|---|---|---|---|---|---|
| 1 | 3,811 | 5,354 | 7,044,316 | 375 |  |
| 2 | 11,296 | 15,855 | 62,393,355 | 1,129 | +4 |
| 3 | 33,869 | 47,448 | 559,950,530 | 3,386 | −1 |
| 4 | 101,566 | 142,181 | 5,031,957,501 | 10,143 | −15 |
| 5 | 304,411 | 426,230 | 45,257,857,204 | 30,444 | +15 |
| 6 | 913,276 | 1,278,635 | 407,321,926,691 | 91,329 | −3 |
| 7 | 2,739,841 | 3,835,828 | 3,665,810,015,098 | 273,986 | −1 |
| 8 | 8,219,546 | 11,507,389 | 32,991,944,051,713 | 821,950 | −8 |
| 9 | 24,658,531 | 34,521,946 | 296,925,707,195,608 | 2,465,843 | −7 |
| 10 | 73,975,376 | 103,565,503 | 2,672,324,840,500,211 | 7,397,521 | −8 |

So for nine cycles, to step 2.67·10^15, the peak is three times the previous peak with a correction between −15 and
+15 words. Two relations are exact in nine of the ten cycles: M = T + 4P + 43 (the refill adds one
word every four records) and next T = M + 16P − 58 (the drain removes one word every 16 records), so next
T = T + 20P − 15. The one exception is the wedge-empty moment T = 33,869, which comes 8 records late in both. What
is not fixed is the length of the refill, that is P given the tape at T: P ≈ 3T/20, and this is where the
irregular correction enters.

At the moment the wedge is empty the tape ends in one large domain of the background, `(1111101110)^N`. The runs of
20 or more copies in the right part of the tape at those moments (`wrun --tape`; rightmost last, all of them the
background in one of its rotations):

| record T | … large runs, right end last |
|---|---|
| 3,811 | 40, 31, 61, **183** |
| 11,296 | 27, 56, 134, 99, 179, **560** |
| 33,869 | … 78, 169, 37, 426, 275, 559, **1689** |
| 101,566 | … 150, 65, 245, 493, 141, 1268, 844, 1697, **5067** |
| 304,411 | … 103, 136, 91, 467, 172, 774, 1482, 414, 3803, 2546, 5060, **15217** |
| 913,276 | … 325, 410, 305, 1424, 522, 2321, 4443, 1258, 11411, 7609, 15220, **45660** |

N is three times the last N with corrections +11, +9, 0, +16, +9. The three runs before it are close to N/4, N/6
and N/3 (from the third cycle on), and further left the list is roughly three times the list of the cycle before
(4443 ≈ 3·1482, 2321 ≈ 3·774, 1424 ≈ 3·467) with a few runs inserted or merged. The tape is roughly, not exactly,
self-similar from cycle to cycle.

**This is not an exact counter map.** The factor 3 comes from the fixed speeds of the two walls nearest the right
end. The correction comes from what the returning wall meets further left: a list of domains of the background in
different phases, separated by walls of several shapes, which the head reaches on the binary ruler schedule
described above. An exact cycle map would be a map on that whole list. The crossing rules below are its "speeds";
the table of wall kinds and their collisions is not done.

## An exact simulator on runs of words (23 December 2026)

`c/wrun.cpp` keeps the tape as two stacks of runs `(word, count)`, the words being whatever repeats (the background
`1111101110` in its rotations and sweep phases, the wedge `1110`, pairs such as `10`). When the head faces a run it
tries to cross it at once: it simulates one copy alone, and failing that one, two, … copies together with as many
cells behind the head, and uses the rule if the head leaves on the far side in the state it came in with and the
cells behind are restored. Each rule is a finite check and the result is exact; otherwise the head takes one cell.
Cells left behind are folded back into runs. `c/check_wrun.sh` compares it with direct simulation (step count at
every 1000th record up to 2.9·10^9 steps, 15 s); it also reproduces the six wedge cycles measured directly up to
4.5·10^10 steps (`c/wedge.c`, `c/wedge_6e10.txt`).

It reaches 130,000,000 records, past step 2.67·10^15, in 12 minutes with no halt (`c/wrun_extrema_1.3e8.txt`); the
earlier accelerator stopped at 3.42·10^10. In a run of 3,000,000 records (2·10^12 steps) it uses 47 crossing rules,
and these carry almost all copies crossed:

| head | word | cells behind | becomes | steps per copy |
|---|---|---|---|---|
| E, leftward | `1111101110` | | `1110101110` | 22 |
| B, rightward | `1110101110` | `1111011111` | `1111101110` | 18 |
| E, leftward | `1110` | | `1110` | 8 |
| B, rightward | `1110` | `1111` | `1110` | 8 |
| C, leftward | `1111011101` | | `1101011101` | 22 |
| A, rightward | `1101011101` | `1111101111` | `1111011101` | 18 |
| A, rightward | `0101110111` | | `1101110111` | 18 |
| C, leftward | `1101110111` | `1101110111` | `0101110111` | 22 |

("Cells behind" are read from the head outwards.) `./wrun MACHINE RECORDS --rules` lists all of them with their use
counts. These are shift rules of the same kind as those in `lean/Rules.lean` and could be proved the same way.

```sh
holdouts/1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD/c/check_wrun.sh
g++ -O2 -o /tmp/wrun holdouts/1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD/c/wrun.cpp
/tmp/wrun 1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD 3000000 --extrema     # 10 s: cycles 1 to 6
/tmp/wrun 1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD 304411 --every 1000000000 --tape   # the tape when the wedge is empty
```

## Every domain triples from one cycle to the next (24 December 2026)

Observed, not proved; from `wrun --tape` at the moments T when the wedge is empty (see above). Listing the domains
of 100 or more copies of the background, right end last:

| record T | domains |
|---|---|
| 913,276 | 325, 410, 305, 1424, 522, 2321, 4443, 1258, 11411, 7609, 15220, 45660 |
| 2,739,841 | 147, 535, 1015, 1239, 893, 4284, 1583, 6971, 13305, 3810, 34242, 22828, 45662, 136989 |
| 8,219,546 | … 1600, 168, 3037, 3724, 2689, 12840, 4747, 20939, 39940, 11425, 102737, 68488, 136994, 410971 |

The last twelve domains at T = 8,219,546 are three times the last twelve at T = 2,739,841, one by one, with
corrections −8, +7, +10, −12, −2, +26, +25, −5, +11, +4, +8, +4. The last nine at 2,739,841 are likewise three
times those at 913,276 (corrections +12, +17, +8, −24, +36, +9, +1, +2, +9), and the same holds at the earlier
moments with corrections up to 40. New, shorter domains enter the list on the left. So one cycle acts on the right
part of the tape as "multiply every domain by three", not only on the wedge. This is why the wedge peak triples:
the peak is twice the last domain plus 8, 9 or 10 words in every cycle seen (P = 2N + 9 ± 1).

The walls between the domains are short: among the last four domains they are `11`, `1111`, `1111111`, eighteen
`1`s, `1111100111`, `11111010111`, `1111100111111` and `11111110011`; the wall between the third and second
domain from the right is `1111111` in every cycle from the second on. The correction of a domain is not a function
of its two walls alone: the last domain has the wall `1111100111` on its left at T = 33,869 and at T = 913,276 and
gets the corrections 0 and +9. An exact cycle map therefore still needs the rule for the corrections; what this
section adds is that the unknown is a bounded correction per domain on top of an exact-looking factor three.

## Further work

Prove that the run never writes a stretch `(10)^n` as long as the gap between two breaks (see "The left end evolves on its own").

## First look

Growth class **exp/sqrt** (left: exp, exponent 0.049; right: sqrt,
exponent 0.495). After 1,000,000,000 steps: 64,251 cells visited (24 left of the
start, 46,513 right), 50,921 ones.

- left, step 980,924,105: `C>0 1^4 0 1 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1 0 1 0^2 1 0 1 0^2 1^3 0 1 0 1^3 0 1 0 1^3 0 1^3 0 1 0 1 0 1 0^2 1^3 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1^3 0 1^3 0 1^3 0 1 0 1 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 `
- right, step 970,522,828: `0 1^5 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0^2 1^3 0^2 1^3 0 1^3 0 1^5 0 1^5 0 1^3 0^2 1 0 1^3 0 1^3 0 1^3 0 1^5 0 1^5 0 1^3 0 1^3 0 1^3 0 1^7 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^5 0 1^3 0 1^5 0^2 1 0 1^3 0 1^5 0 `
- right, step 986,319,424: `0 1^5 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0^2 1^4 0 1^3 0^2 1^5 0 1^5 0 1^3 0 1^3 0^2 1^9 0 1^5 0 1^5 0 1^3 0 1^3 0 1^3 0 1^7 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^5 0 1^3 0 1^5 0 1^10 0 1 0 1^3 0 1^7 0 1^3 0`

## Files

- `lean/Rules.lean`: the shift rules, generated by `py/rules.py` with `bbtools.symtm.prove` (shared helper: `holdouts/1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB/py/sweeps.py`).
- `py/analyse.py image`: the defect picture `pages/holdouts/1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD/defects.png`; `py/analyse.py records`: the bursts of growth at the slow end (up to 3·10^9 steps, several minutes).

## Files

- `lean/Rules.lean`: the shift rules, generated by `py/rules.py` with `bbtools.symtm.prove` (shared helper: `holdouts/1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB/py/sweeps.py`).
- `py/analyse.py image`: the defect picture `pages/holdouts/1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD/defects.png`; `py/analyse.py records`: the bursts of growth at the slow end (up to 3·10^9 steps, several minutes).

## Deciders tried (F11, 13 November 2026)

None closes. Each reaches a halting configuration in its abstraction, which says nothing about halting.

- n-gram CPS (`tools/c/ngramcps.c`), equal widths on both sides: a halting local configuration is reached with plain up to width 24, history 1 up to width 24, history 2 up to width 22, history 3 up to width 24, LRU history up to width 7 (larger widths ran out of the 150 s or 60 million configuration budget).
- n-gram CPS with every cell tagged by its position mod p: fails for p = 2 up to width 20, p = 3 up to width 16, p = 4 up to width 20, p = 6 up to width 16.
- n-gram CPS where each side also carries the state of a small automaton that has read that side from the far end (every automaton with up to 3 states on both sides, or 4 states on one side), with position mod 1..4 and widths 4, 6, 8: no closed set without a halt in all 120 parameter sets.
- Run-length windows (the K nearest runs of equal macro cells on each side, run lengths kept exactly below T and mod M above): fails for all 72 parameter sets (cells of 1 to 4 bits, K = 2, 4, 6, T = 2, 4, M = 1, 2, 4).
- Two-automaton closed tape language by SAT (a deterministic automaton reading each side inward, n states each, CaDiCaL): no solution for n = 2..9; n = 10 not finished in 150 s.

## Where a halt can come from

`lean/Route.lean` (kernel, written by `py/route.py`): `halt_route`, two steps before any halt the machine is in one
of: C with 0 under the head, 1 right, 0 two right; F with 1 under the head, 1 right, 0 two right.

## Pages

- [`pages/holdouts/1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD/explainer.html`](../../pages/holdouts/1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD/explainer.html)
- [`pages/holdouts/1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD/proof-status.html`](../../pages/holdouts/1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD/lean/check.sh
python3 holdouts/1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD/py/rules.py && git diff --exit-code holdouts/1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD/lean/Rules.lean
```
