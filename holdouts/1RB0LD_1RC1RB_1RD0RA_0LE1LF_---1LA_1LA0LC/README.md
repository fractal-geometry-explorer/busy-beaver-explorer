# 1RB0LD_1RC1RB_1RD0RA_0LE1LF_---1LA_1LA0LC

bbchallenge id 21414, group G08. Whether it halts from blank tape is **open**.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LD |
| B | 1RC | 1RB |
| C | 1RD | 0RA |
| D | 0LE | 1LF |
| E | --- | 1LA |
| F | 1LA | 0LC |

## What it does

A two-sided bouncer. At the left end the tape reads `(01)^k₁ 1 (01)^k₂ 1 (01)^k₃ …`: a list of numbers k, most
of them odd (3 is the most common), with rare defects such as `10100`. Going right, B turns each `1010` into `1101`,
so at the right end the list is written in the words `1110`, `1101`, `1011`, `0111`; going left, D turns `1101`
back into `0101`. The far part of the list is carried along almost unchanged, but near the left end the stretches
merge and split irregularly from trip to trip.

The machine halts only when E reads a 0; E is entered from D reading a 0, so `0 D> 0` halts, and `0 0 A> 1`,
`0 C> 1 1` lead there.


## Decode (14 December 2026)

See [decode/NOTES.md](decode/NOTES.md) (observed, not proved).

## The round rule (25 December 2026)

Measured by direct simulation, not proved. When A reaches a fresh cell at the left end the tape is a row of
alternating stretches `1 0 1 0 ... 1`, and two neighbouring stretches meet in a double 1. Apart from rare defects the
first stretch has 4j+1 cells and every other one 4u-1, so the tape is a list of whole numbers: x = 4j+1, then the u's.
Every visit takes 4 cells off the first stretch. When x reaches 1 a new **round** starts; it lasts about a+2 visits
for the list (1; a, b, c, d, ...).

If d is at least 4, a round is

    (1; a, b, c, d, e, ...)  ->  (1; b+1, c+6, d-2, e, ...)

and the rest of the list near the left end stays as it was. If d is small the change goes on to the right. "Arrive at c, d, e, ..." means:

| state | next entries | result |
|---|---|---|
| arrive | c, d with d at least 4 | c+6, d-2, stop |
| arrive | c, 3, e | arrive again, with the one entry c+e+7 in place of the three |
| arrive | c, 2 | c+5, 2, then "past a 2" on what follows |
| past a 2 | e, f with f at least 4 | e, f-2, then arrive at what follows |
| past a 2 | e, 3, g (g at least 3) | e+5, 2, then "past a 2" with g-1 in place of g |
| past a 2 | e, 2, g (g at least 3) | arrive with the one entry e+g+1 in place of the three |

- **Random lists**: 2,500 lists with entries of 2 and more in front of a long tail, one round each. The rule covers
  2,467 and agrees with the simulation on all of them. The other 33 have g = 2 behind a 2, which the table leaves out.
- **The run from blank tape** (3·10^9 steps, 901 round starts): the rule applies to 395 rounds and agrees in 376 (compared over at most 40
  entries). In 17 of the other 19 an entry 1 is among those compared; in 2 the first entry is only 10 or 8, and the
  round looks to have ended before the change had finished. In 432 rounds there is a defect among the first 12
  entries or the list is short; the remaining 73 are cases the table leaves out.
- **Not worked out**: entries equal to 1 (they go on changing by themselves), defects, and the right end of the list,
  where new entries appear.

**No list was found that halts.** 2,275 lists (all with 2 to 4 small entries from 1 to 5, and 1,500 random ones with
many 1s and 2s, each in front of a long tail) were followed for one round. None halts. After the round 2,270 are lists
without a defect again; the other 5 have defects near the right end. So lists without defects are not a closed set, and
"no list ever halts" is a guess that a proof would have to replace by a larger set.

An n-gram closure started from all lists at once (`c/ngram_lists.cpp`) does not prove it: 13 window sizes, up to 14 cells a side, give false
halts, all at the blank left end, and 20 cells a side ran past 8 million configurations.

A search for two finite automata (one reads the tape left of the head, one the tape right of it; each false halt adds a
test that splits states) did not close either in about 45 minutes. After 1,126 tests the pair had 1,127 and 11,875 states, after
1,691 tests (another setting) 1,267 and 14,326, with 4 to 6 million configurations, and every pass still found new false
halts. In one-minute tries a start from blank tape alone, instead of from all lists, gave automata of a similar size. The
state is kept in the project's long-run jobs `...-automata-A` and `-B`.

## What is proved, and where

- `lean/Blank.lean` (generated): the halting configurations; no halt in 10⁴ steps (kernel) and 10⁷ (`native_decide`).
- `lean/Rules.lean` (kernel, written by `py/rules.py`): the two sweeps (`right_B`, `left_D`) and the halting
  situations (`halt_D`, `halt_A`, `halt_C`).
- `c/visits.c` (trusted, our code): in the first 2·10⁸ steps the machine is in state E 17,398,306 times, always on a 1.

## What is open, next steps

The question itself. The round rule above describes how the list changes near its left end. Missing are the entries equal
to 1, the defects and the right end. A proof needs a set of tapes that contains the lists and the defects and has no halt in it.

**Later**: set aside after the first pass.

## Family screen (F09, 13 November 2026)

The 22 machines of family F09 were screened in one way, to decide which family each belongs to. `holdouts/1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---/screen/screen.py`
runs the machine from blank tape for 2·10^10 steps and, at the first new leftmost and rightmost cell after each
threshold 10^6·4^k, compresses the tape twice: repeats of a word of at most 40 cells (level 1), then repeats of
groups of such tokens (level 2). A bounded description keeps the number of level-2 tokens bounded while the tape
grows. The long runs use the macro simulator `holdouts/1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA/c/msim.c`, sampled at one record per leading digit of the step count.
Everything in this section is observed in one run; none of it is proved.

| record | step | visited cells | cells in no repeat | repeats | level-2 tokens | largest repeat / tape |
|---|---|---|---|---|---|---|
| left | 256,013,964 | 25,212 | 98 | 363 | 389 | 0.04 |
| right | 256,092,768 | 25,214 | 126 | 350 | 408 | 0.04 |
| left | 1,024,070,510 | 50,578 | 205 | 704 | 787 | 0.03 |
| right | 1,024,417,160 | 50,580 | 254 | 671 | 801 | 0.03 |
| right | 4,096,225,724 | 100,220 | 371 | 1,277 | 1,539 | 0.03 |
| left | 4,096,366,028 | 100,222 | 364 | 1,359 | 1,572 | 0.03 |
| right | 16,384,148,932 | 201,719 | 800 | 2,605 | 3,171 | 0.02 |
| left | 16,384,432,541 | 201,727 | 729 | 2,769 | 3,217 | 0.02 |

**Proposed family: F11, defect gases and irregular zones** (two periodic backgrounds, (10) and (1101010), with a number of domains proportional to the tape).

The number of pieces is proportional to the length of the tape at every scale: 389, 787, 1,572 and 3,217 level-2 tokens at the left-end records at 2.6·10^8, 10^9, 4.1·10^9 and 1.6·10^10 steps, for 25,212, 50,578, 100,222 and 201,727 cells (one token per 63 or 64 cells each time). No block holds more than 4% of the tape.

Seen from the left end the tape is stretches `(10)^k` separated by single 1s, and stretches of a second word `(1101010)^k` between them: two periodic backgrounds with domain walls and point defects, in number proportional to the tape. That is a defect sea (F11), not a list of counters (the stretches have no bounded number and no visible order) and not a bounded description.

Next step: A particle table: the kinds of walls between the two backgrounds, how a sweep moves each and what happens when two meet.

## The middle of the tape is a queue (27 December 2026)

Proved in Lean (`lean/Crossings.lean`, `lean/Middle.lean`). Far from both ends the tape is a row of pieces `0101101 (01010101)^u`, that is, stretches of
8u+7 cells cut four cells before their end.

- Going right in state B the head crosses the pieces two at a time and leaves `0111 (01110111)^u 011` for each. Two pieces u, v take 68u + 8v + 74 steps.
- Going left in state A it crosses one piece at a time, in 12u + 9 steps, and discharges it.
- After both crossings the row is the same list of numbers, six cells further left.

So the row is a queue: the right end gains six cells on every trip and forms new pieces, the left end loses six and uses pieces up.
`lean/QueueRun.lean` is a program that keeps the two ends as cells and the middle as a list of numbers with their sum. `lean/QueueProof.lean` proves that it
follows the machine. `lean/LongBound.lean` runs it: **no halt in the first 10^15 steps** (`lean/check_long.sh`, compiled code). The steps at the two ends
are not counted, so the true number is larger.

## Looking for a closed set (27 December 2026)

None found; the machine stays open. Computed, not proved:

- `c/random_lists.cpp`: 110,000 random lists of the form (4j+1; 4u-1, ...) run for up to 2*10^6 steps, none halts. With any odd lengths 47 of 3,000 halt,
  with any lengths 32 of 3,000.
- At the visits of the left end the lists seem to form a simple set: allowed pairs of neighbouring stretches (exact up to 8 cells, then mod 4) close at 230
  pairs in 80,000 samples, and nothing halts. This is a sample.
- A set that holds at every single step needs more. Each side of the head was described by its nearest stretches. With 15 stretches on the left a false halt
  comes after 3.2*10^7 tapes, with 17 after 7.5*10^7, with 21 none up to 9*10^7, but the set was still growing.
- With one side kept exactly and the other described by up to 4 stretches (right) or 13 (left), all of about 16 descriptions contain a false halt.
- The false halts have one cause: D runs left to the end of the tape after the head has already turned there, and reads a blank. In the real run a `1111`
  stops it before. The description has to remember what the current trip has done, so a proof should go from one visit of the left end to the next.

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LD_1RC1RB_1RD0RA_0LE1LF_---1LA_1LA0LC/lean/check.sh
python3 holdouts/1RB0LD_1RC1RB_1RD0RA_0LE1LF_---1LA_1LA0LC/py/rules.py     # rewrites lean/Rules.lean
python3 holdouts/1RB0LD_1RC1RB_1RD0RA_0LE1LF_---1LA_1LA0LC/py/crossings.py     # rewrites lean/Crossings.lean
LEAN=/opt/lean-4.34.0/bin/lean holdouts/1RB0LD_1RC1RB_1RD0RA_0LE1LF_---1LA_1LA0LC/lean/check_long.sh   # no halt in 10^15 steps, compiled code
python3 holdouts/1RB0LD_1RC1RB_1RD0RA_0LE1LF_---1LA_1LA0LC/py/turns.py 3e6 50   # the list at the left end
(cd holdouts/1RB0LD_1RC1RB_1RD0RA_0LE1LF_---1LA_1LA0LC/decode && g++ -O2 -o rounds rounds.cpp && python3 rounds.py rule 1 && python3 rounds.py real 3e9 && python3 rounds.py halt)   # the round rule, seeds 1 to 5 in the table; under a minute
```
