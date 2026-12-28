# One accelerated model for three machines with one table

`1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE`, `1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD` and
`1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC` have the same transition table up to the names of the states. They differ
only in the state they start in. `trio.cpp` is one simulator for all three; a machine is one line in it (start state,
where to cut the tape, when to read the tape in).

It is an exact simulator, not a reduced game: it keeps the whole tape and the exact number of steps. The leaps are
checked by comparison with the machine and argued below. Proved in Lean: the counter left of the seam for every width
(`lean/Clock.lean`), the rule for a full block of any length (`lean/FullBlock.lean`), and for the third machine the first
twelve cells right of the seam and the four words after them and the next four words (`lean/Prefix3.lean`, `lean/Digits3.lean`, `lean/Block3.lean`, `lean/ZCount.lean`, `lean/Long4.lean`, `lean/Layers.lean`, below; and for the first two machines `lean/Uni.lean`), and that none of the three halts before its long block fills
(`lean/Bound.lean`), and that the third one, once it has a tape of the form that comes after that filling, runs until its second long block fills (`lean/Behind.lean`), and that it comes to such a tape from blank tape, given 14 numbers that only a computation on all digits can tell (`lean/Passage.lean`).

## Result (25 December 2026)

No halt.

| machine | run to width | steps | earlier here | DeepMind states |
|---|---|---|---|---|
| `1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE` | 3,962 (25 minutes) | 10^2,383 | round 8,899 of `c/game.cpp`: width 8,906, about 10^5,360 | 10^980 |
| `1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD` | 6,000 | 10^3,612 | width 1,688, about 10^1,016 | 10^872 |
| `1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC` | 6,000 | 10^3,611 | width 2,359, about 10^1,420 | 10^533 |

Some lines of the logs are in `runs.txt`. The table in `holdouts/OUTSIDE_USAGE.md` gave 10^12.7, 10^13.7 and 10^17 as our
depths; it does not see the runs of the reduced models. So the first machine had already been played further than here; what
is new for it is a run of the whole tape with exact steps, which confirms the reduced game up to width 3,962. (Its page
says "more than 10^2,680"; the exact step counts here grow by a factor 4 per width, which makes round 8,899 about
10^5,360.)

A deeper run of the same kind should bring nothing new for a long time: the form of the tape changes when the base-3
digits fill the long block, near width 2·10^15, 2.4·10^74 and 6.45·10^10.

## The model

Cut the tape at the seam (cell 1, 4 or 6 right of the start cell).

- **Left of the seam: a binary counter**, the same one for all three machines. The head always enters it in B or D (names
  of the third machine) and comes back in A for 3·2^w visits, then in E for 3·2^w visits, then the width w grows by one. Its
  steps have a closed form, so it is never simulated. **Proved in Lean for every w**
  ([`lean/Clock.lean`](lean/Clock.lean), `round`), whatever stands right of the seam, as long as every visit there comes back
  in B or D: the left side takes `120 * 2^w - 56` steps in width w. The three machines are at the start of width 1 after 289, 92 and 40
  steps, and each halts exactly if it halts from there (`machine1`, `machine2`, `machine3`). So a machine never halts if
  its right side answers every visit of this schedule (`never_halts`), and that is what stays open.
- **Right of the seam**: cells, runs of a 4-cell word, and base-3 numbers in two alphabets (`1001 1000 1011` and
  `0110 0010 1110`, lowest digit first). Entering a number in E (first alphabet) or A (second) adds 1. The program checks
  the finitely many cases of this rule in the table when it starts.
- **Leaps.** When the same written form comes back three times and only run lengths and numbers have changed, by the
  same amounts, the stretch is applied n times at once. This is allowed only if every number that changed was used by
  nothing but "add 1", and every run that changed is longer than what the stretch takes from it. A second level compares
  only moments at which a full number was just read, which leaps over whole fillings of a block. Samples of the second level are
  kept when a shorter leap succeeds, so that a full block can go on filling again and again.

The steps of a leap are summed exactly: a run costs linearly in its length, a number by the count of its carries.

## What the three tapes look like

First width at which each form is seen, at the end of an E stretch (R: a long run; numbers: cells between runs):

| machine | forms |
|---|---|
| `1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE` | one block of 32 words; from width 54 a second block of 1,334,399,889,591,204 words; the small counter behind it loses a digit at 116 and 247 |
| `1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD` | one block of 150 words, small counter shorter at 14 and 41; from 246 a second block of about 1.5·10^74 words, its counter shorter at 325 and 756 |
| `1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC` | one block that grows until width 36, then stays at 40,722,649,898 words; the counter at the far end shorter at 74 and 317 |

These agree with what the three separate models had found (`c/game.cpp` of the first machine counts rounds, round j is
width j + 7; `py/counter/hybrid3.py` of the second; `py/rlmodel.py` of the third).

## When the long block fills up

**A filling can halt these machines. No filling with nearly the real leading digits was seen to halt, but those digits alone do not
decide it** (see [the filling again](#the-filling-again-with-a-model-of-the-joints-27-december-2026) below). (Corrected on 25 December 2026: the
first version of this section left out a halt that a side test had found.) On short blocks with nearly the leading digits of the
real block no case halts. The filling then leaves the full block where it is and
starts a new, far longer one behind it, with a new small counter at the end. That is the same form as before, one level
up. This is a computation on shortened tapes, resting on one proved rule. It is not a proof for the real tapes.

**The rule** ([`lean/FullBlock.lean`](lean/FullBlock.lean), checked by `lean/check.sh`). A block of `m` base-3 digits that
shows `v` shows `(v + K) mod 3^m` after `K` visits, and the tape behind it has then had exactly `floor((v + K) / 3^m)` visits
of the same kind (`nblock`, `pblock`, for any `m`, `v`, `K`, and any tape behind it whose own visits come back). So a long and
a short block do the same to the tape behind them when these quotients agree (`nblock_scale`, `pblock_scale`). The table
of the first two machines is the same up to the names of the states, which is proved too (`renames1`, `renames2`).

For the first alphabet the tape behind the block has to start with a digit, so the top digit is looked at by itself. When it is 2, the
head first looks further right. If the answer is B, the digit stays 2 and only the lower digits are cleared, so the next look
comes after `3^(m-1)` visits instead of `3^m` (`top_look`, `top_zero`, `top_one`). That is what happens at the fillings below.

**The computation** (`fill.py`). Near the filling the quotients are small numbers, and they depend only on how a power
of 2 compares with a power of 3. So we replace the real block by a short one for which this ratio is nearly the same, scale the
width and the run at the end with it, and start 10 widths before the filling. The state of the small counters at the real
filling is not known, so every one is tried.

| machine | real block, filled near width | short block, error in the exponent of 2 | cases | halts | after the filling |
|---|---|---|---|---|---|
| `1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE` | 1,334,399,889,591,204 words, 2.11·10^15 | 93, 0.0028 | all 729 | 0 | a new block of about 2^208 words (648 cases) or 2^194 words (81 cases) |
| `1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD` | about 1.5·10^74 words, 2.4·10^74 | 84, 0.0007 | all 81 | 0 | a new block of about 2^379 words (all cases) |
| `1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC` | 40,722,649,898 words, 6.45·10^10 | 99, 0.0001 | all 162 | 0 | a new block of about 2^158 words (all cases) |

The short blocks fill near widths 198, 371 and 157, so the new block has a few powers of 2 more words than 2 to the width of the
filling. The outcome also depends on the length of the last run, so there is a second test with random choices: 7 lengths
between 84 and 405 for each machine (error below 0.01), random counters, and 0 to 728 more words in the last run. None of the 184 cases (66, 88
and 30) halts, nor do 18 cases with blocks of 705 and 749 words.

Between the old and the new block there is a joint that does not change any more in these runs. The most common one is `11011011011011`, and the old
block is then one word shorter; there are ten others, such as `11` and `1100110001`. In 2 of the 1,174 cases a short block of 50
words came first and the long one behind it. Counts of every form: `fills.txt`.

Runs stopped 25 to 45 widths behind the filling. The two cases with the block of 50 words were run on until that block had
filled too and a new long block stood behind it: no halt up to width 931.

**A filling that halts.** With other leading digits it can happen. On a made-up tape of
`1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD` (blocks of 150 and 47 words, last run about 0.97 times 2 to the width) a short
block of 14 words forms behind the full one, with the joint `0111` behind it. When the short block fills, 11 widths after the
first filling, the machine halts (`fill_halt.txt`). The leading digits matter more than the rest: of 129 tapes with the same
block lengths, other counters and up to 128 more words in the last run, 10 halt at the same width. The mechanism was checked on
the machine itself, step by step: small tapes with a short block and the joint `0111` behind it can halt, for all three
machines (for example after 43,010, 12,908 and 249,857 steps).

How often: fillings with arbitrary leading digits, followed for at least 14 widths (`fill.py MACHINE survey`, and earlier runs
of the same kind).

| machine | finished | halts |
|---|---|---|
| `1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE` | 201 | 0 |
| `1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD` | 657 | 1 |
| `1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC` | 150 | 0 |

About 55 more runs hit a time limit, and at least 22 of the finished ones end with a further short block that is not full yet,
so a later halt would not be seen. The counts are rough lower bounds.

**What this means.** The new block fills up too, near width 2^(2·10^15) on the first machine, and so on. Each level is a new
filling with other leading digits. If those digits behave like random ones, every level has a small chance to halt, and there
are infinitely many levels. Then a proof that the machine never halts would have to know how 2^w compares with 3^B at every level;
the form of the tape alone is not enough. This is a guess from about a thousand runs, not a result about the real tapes.

An older experiment (`cut`, table in `cuts.txt`) cut the long block at an early width and ran on: 98 lengths, no halt. Most of
those runs stopped at a time limit before anything could be said about the new block, and on the first machine
the small counter still had its old, longer form.

## The first layer of the third machine, in Lean (27 December 2026)

`lean/Prefix3.lean` (kernel only) peels the first twelve cells off the right half of `1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC`, for every width
and whatever stands behind them. From width 2 on they read `P0 = 0110 1100 1101`, and they divide the clock's visits by three:

| phase | the twelve cells | visits into the tape `X` behind |
|---|---|---|
| `A` | `0110`, `0010`, `1110` in the first word (`a0`, `a1`, `a2`), then `P0` again | every third visit: two in `E` |
| `E` | `P0`, `0110 1101 1101`, `0110 1100 0101` (`e0`, `e1`, `e2`), then `P0` again | the second and third of each three: one in `F` |

Every visit into `X` has to come back in `C`. So (`never_halts3`, `machine3_of_answers`) the machine never halts if `X`
answers, for every width `k ≥ 2`, `2 * 2^k` visits in `E` and then `2 * 2^k` visits in `F`, each back in `C`. From blank tape
the machine reaches width 2 after 508 steps with `X0 = 1001 1001 1001 1` behind `P0` (`start3'`, `machine3'`), and halts
exactly if it halts from there. `X0` is a block of `nd` digits of `FullBlock.lean` (`0, 0, 0`, then a top digit `1000`),
which counts the `E` visits (`nblock`). What the `F` visits do to it is the second layer, below.

The other two machines do not have this layer: the first has a counter word and two cells that turn each `E` visit into
two `F` visits, the second a block of three `pd` digits. The table was read off their runs to width 11 and is not in Lean.

## The second layer of the third machine, in Lean (27 December 2026)

`lean/Digits3.lean` (kernel only) peels off the next four words, for every width and whatever tape `Z` stands behind
them. From width 3 on they are a block `blk v`: three `nd` digits showing `v < 27`, lowest first, and a top digit `1011`.

* An `E` visit adds 1 to `v`; at the overflow from 26 the top digit sends one look in `C` into `Z` (`incE`, `incE26`).
* `F` visits wipe the block: from `blk u` it is `blk 0` after `f u` visits (at most 6), and on the way it sends the looks
  `W u` into `Z` (at most five, all in `C`; none for 13 of the 26 values). From `blk 0` every `F` visit goes on into `Z` as
  two visits in `E` (`passF`, `wipe`).

Each visit into `Z` has to come back in `B`. Every width starts with `blk 0`, so in width `k`, with `N = 2^k`, `Z` sees
the word `sched N`: `2N / 27` looks in `C`, then `W (2N % 27)`, then `2 (2N - f (2N % 27))` visits in `E` (`width`). From
blank tape the machine reaches width 3 after 1,998 steps with `Z = 0011 0001 0001` (`start3''`), and
`machine3_of_sched` says it never halts if that tape answers `sched (2^k)` for every `k ≥ 3`. The 54 visit lemmas and
the tables `W` and `f` are written by `digits3.py` (a symbolic run of each case with `Z` left open, checked by `rfl`).
What the tape `Z` behind the block does is the third layer, below.

## The third layer of the third machine, in Lean (27 December 2026)

`lean/Block3.lean` (kernel only) peels off four more words, for every width and whatever tape `R` stands behind them.
From width 7 on they are a block `zb v` of four base-3 digits `0011 0001 0111` showing `v < 81`. It is asked with looks in
`C` and visits in `E` and answers in the same kind, each back in `B`, so the tape behind gets a task of the same form:

* An `E` visit adds 1 to `v`; at the overflow from 80 one `E` goes on into `R` (`zinc`, `zinc80`).
* Looks wipe the block: from `zb u` it is `zb 0` after `f3 u` looks (at most 8), sending the visits `W3 u` (all in `E`, at most
  five) into `R`; from `zb 0` every look goes on into `R` unchanged (`zpassC`, `zwipe`).

In width `k` (`N = 2^k`, at least 7 so that the looks of the width are enough for any wipe) the block starts at
`vst N = bE (N/2) % 81`, what the last width counted, and `R` sees `sched3 N`: `W3 (vst N)`, the remaining looks, and
`bE N / 81` visits in `E` (`width3`). From blank tape the machine reaches width 7 after 48,182 steps with
`R = 0110 0110 0000 0110 1100 0100 1100 01` behind the block (`start7`), and `machine3_of_sched3` says it never halts if
that tape answers `sched3 (2^k)` for every `k ≥ 7`. The 81 + 1 + 120 visit lemmas and the tables `W3` and `f3` are written by
`block3.py`. `R` is where the long block of this machine grows; that layer is not proved.

## Blocks of any length and the doubling word, in Lean (27 December 2026)

`lean/ZCount.lean` (kernel only) proves for any length what the third layer did for four digits, and what comes after it:

* `zcount_all`: a block `zblk m v` of `0011 0001 0111` digits counts visits in `E`; `K` of them leave `(v + K) % 3^m`
  and send `(v + K) / 3^m` visits in `E` on to the tape behind. `zpass_all`: a block of zeros lets every look in `C`
  through unchanged. Every visit comes back in `B`.
* `grow`: at the end of the tape such a look adds one digit 0, so a block of zeros there grows by one digit per look.
* `us_word`: one word `011` turns a look into two visits in `E` and a visit in `E` into one look, and is unchanged; so
  `n` copies pass on the word `dbls n` of visits, and `(011)^6` multiplies every visit by 8.

Read off the run (not yet in Lean): from width 13 on, the tape behind the third block is `(011)^6`, then one long
block of these digits running to the end of the tape (2,675 digits at width 12, 17,182 at width 14). So the fourth layer
is these two pieces. The long block is decoded below.

## The fourth layer: the machine is a map on lists of digits, in Lean (27 December 2026)

`lean/Long4.lean` finishes the reduction of `1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC`. From width 13 on, the tape behind
the third block is `(011)^6` and then a long block of digits `0011 0001 0111` (and `0000`, a half-cleared digit, `hole`)
running to the end of the tape. For every list of digits:

* a visit in `E` adds 1, lowest digit first (`incD`); it breaks off at a hole or past the last digit;
* a look passes the zeros and acts on the first other digit (`lookD`): 1 becomes a hole, a hole becomes 0, 2 becomes 0
  and adds 4 to the digits above it. A look that passes every digit adds a digit 0 at the end of the tape, which is how the
  block grows.

`runD_ok` proves that these are runs of the machine, and `machine3_of_model` puts the four layers together: **the machine
never halts if the digit map `runD (dbls 6 (sched3 (2^k)))`, started at width 13 from `2 1 2 2 1 0 2 0^2668`, never breaks
off.** So the halting question of this machine is now a question about this explicit map on lists of digits. The start
at width 13 (31,860,224 steps) is evaluated by compiled code (`native_decide`); everything else is checked by the kernel.

The map agrees with the machine at widths 13 and 14 (whole long block, digit for digit). `model4.py` runs it forward:
no break through width 29, where the block has 636,288,725 digits and only its lowest 18 are not 0. A pair `2 1` at the
bottom moves up one digit per look, so a break would come from such a pair, or a carry, reaching the top or meeting a hole.

## Past width 36: layers of blocks, in Lean (27 December 2026)

The digit map of `Long4.lean` breaks off at width 36. In each width the looks first wipe the low digits of the long
block. Write the value they leave as v = 3^i·u; each wipe sends u to (u−1)/3 when u ≡ 1 mod 3 and to (u+10)/3 when
u ≡ 2 mod 3, after taking out the factors of 3. Every orbit of this map ends at 0 or at its fixed point 5, which is a pair
`2 1` that moves up one digit per look. Up to width 35 every orbit ends at 0; at width 36 it ends at 5, the pair walks
the whole block of 40,722,649,898 digits and the carries run past the end of the tape. That is the change of regime at
width 36 in the table above.

Past the end the machine goes on in the same words: an `E` on blank tape writes `011` (5 steps) and later visits build
digits behind it. So from then on the tape right of the third block is a list of **layers**, each k copies of `011` and then
a block of these digits. `lean/Layers.lean` proves the block rules with what they pass on to the next layer (a look that
passes the whole block, a carry out of its top, the 4 visits a cleared 2 adds above it) and puts them together for any list
of layers: **the machine never halts if the layered map `runL` answers `sched3 (2^k)` in every width from 13 on**
(`machine3_of_layers`). Only the start at width 13 is evaluated by compiled code, as in `Long4.lean`.

`layers.py` runs the layered map with the long runs of visits counted in one go (a few seconds for 2,000 widths). It
agrees with `model4.py` digit for digit through width 22. From width 36 on there are three layers: the long block, which
no longer grows; a small block of 4 digits, the counter at the far end; and a third block that doubles in every width and
is never more than its low digits. At width 74 a carry meets the half-cleared top digit `0000` of the small block. The
machine writes `0110` there (`hole_E`), which with the next `011` reads `011 0011` (`w6_U`): the small block loses its top
digit and the third block gains a digit 0 at its bottom. `Layers.lean` covers this step too (the marker `A` in what a block
passes on, `ZT`), so the only way the layered map can fail is a visit in `E` meeting a half-cleared digit below the top of
its block. The run goes on with no break through width 14,286, the small block shortening only at widths 74 and 317, the
same two widths at which `trio.cpp` sees the counter at the far end get shorter.

## Why the layered map goes on (27 December 2026; on paper, checked by `layers.py --invariant`)

From width 37 on, each width does the same three things, so the layered map cannot break off until the long block
overflows.

1. **The long block is wiped clean in every width.** Its visits arrive through `(011)^6`, which multiplies each by 8 and keeps
   its letter. Before the looks it holds v' = 8·(⌊bE(N/2)/81⌋ + |W3(vst N)|), with no half-cleared digit. Each look acts on the
   lowest nonzero digit, and in terms of u = v/3^p this is the map u → (u−1)/3 or (u+10)/3. Every orbit ends at 0, or at 5
   (`2 1`), which then walks up one digit per look and leaves the top with 5 visits in `E`. That takes fewer than 2k + 4.1·10^10
   looks, and the width brings about 2^(k−1) of them, so the block ends at 0. The rest of the looks go on to the small block.
   After that the long block holds 8·⌊bE(N)/81⌋ and no hole. So the small block gets either `C^c` or `E^5 C^c` with c about
   2^(k−1): `E^5` exactly when the orbit of v' ends at 5 (widths 38, 41, 44, 46, 57, 71, 74, ...).
2. **The small block can only get shorter.** Through its one `011` it sees 5 looks in those widths, and then 2c visits in `E`.
   These carry through every digit, so a hole the looks leave is always met. On a block of at most 3 digits, 5 looks leave a
   hole only at the top digit (all 39 cases), and a hole at the top shortens the block. The small block had 3 digits from
   width 74 (2 from 317), so it never breaks. Between 36 and 74 it had 4 digits, which is a finite run.
3. **The third block is wiped in every width.** It sees a few visits from the small block, then about 2^(k−7) looks, which
   clear it. The leftover looks pass to the blank tape and add digits 0.

So the layered map, and with `machine3_of_layers` the machine, runs without halting until the long block overflows. That is
the first width where 8·⌊bE(2^k)/81⌋ ≥ 3^40,722,649,898, about k = 6.45·10^10, the width at which the table above sees a new
block. Past that point, carries from the long block reach the small block in every width, and a new argument is needed.
This bound is on paper: the pieces are proved in Lean (`runL_ok`, `zcount_all`, the block rules), but the wipe of v' and the
three facts are not yet stated there. (Now they are: next sections.)

## The first two machines are the same layered map, in Lean (27 December 2026)

All three right halves start with the word `011`. A visit in `A` counts in it modulo 3 and every third one sends a visit in
`E` on (`ia0`, `ia1`, `ia2`); a visit in `E` sends a look on (`u_E`). So in width k the tape behind that word is asked
`E^(2^k) C^(3·2^k)` (`sched1`, `never_halts_sched`). For `1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE` and `1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD` that tape is already a list of layers at
width 1: `(011)^2 (0011)^5` and `0011 0011`. `lean/Uni.lean` proves, by the kernel alone: **each of the two never halts if the
layered map of `Layers.lean`, started there, answers `sched1 (2^k)` in every width** (`machine1_of_layers`,
`machine2_of_layers`). (For the third machine the same map from width 1 breaks off at width 7, which is why its first
layers were peeled off one by one above.)

`layers.py --machine 1` and `--machine 2` run it. They give the forms of the table above exactly: for the first machine a
block of 31 digits and a counter of 4, then from width 54 a long block of 1,334,399,889,591,203 digits and a small counter
that shortens at 116 and 247; for the second a block of 149 digits, small counters shortening at 14 and 41, then from width
246 a long block of about 1.508·10^74 digits and a small counter shortening at 325 and 756. Both run without a break
through width 1,500.

**The general form of the argument** (`layers.py --invariant`, all three machines). Look at every run of looks a block
gets. In each of the three runs, from the width after the last shortening of a 4-digit counter (117, 326 and 75), every
such run either meets a block of zeros (and passes on), or wipes its block clean, or is exactly 5 looks (the glider leaving
the long block) on a counter of at most 3 digits with no half-cleared digit. Five looks on such a counter leave a
half-cleared digit only at its top (checked for all 39 counters), and the visits in `E` that follow carry through it, so
the counter shortens. Visits in `E` can then never meet a hole below the top of a block, the only way the map can fail. This
form lasts while the long block does not fill: until then the blocks in front of it are wiped or overflow in every width,
it is wiped in every width, and only the glider leaves it. So on paper none of the three machines halts before its long
block fills, near width 6.45·10^10, 2.11·10^15 and 2.4·10^74. What the filling does is the open question of the section on
fillings above.

## None of the three halts before its long block fills, in Lean (27 December 2026)

The argument above is now a proof (`lean/Bound.lean`; compiled in about 20 seconds with its four new files):

| machine | reaches width | long block | so no halt in the first |
|---|---|---|---|
| `1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE` (`machine1_runs`) | 2,114,973,785,529,663 | 1,334,399,889,591,203 digits | 2^2,114,973,785,529,663 steps |
| `1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD` (`machine2_runs`) | about 2.39·10^74 | about 1.508·10^74 digits | 2^(2.38·10^74) steps |
| `1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC` (`machine3_runs`) | 64,543,872,998 | 40,722,649,898 digits | 2^64,543,872,998 steps |

The bound of the third machine is not new: `no_halt_filling` in its own folder reaches width 64,543,873,000 by another route.
The first two are checked by the kernel alone; the third starts from `start13` of `Long4.lean`, evaluated by compiled code.

- `Wipe.lean`: looks wipe a block of any length. A block showing at most 3^j + 5 with j + 4 digits or more is clean after
  few looks, and sends on either nothing or five visits in `E` (the glider `2 1`).
- `Compact.lean`, `Runs.lean`: the layered map on numbers instead of lists of digits, proved to agree with the map of
  `Layers.lean`, and run by the kernel from the start to widths 117, 326 and 75, where the counter at the far end has at most
  three digits.
- `Width.lean`: one whole width for any numbers. Five looks on a counter of at most three digits leave a half-cleared digit only
  at its top, and the visits that follow take that digit off (40 cases). So the tape keeps its form.
- `Bound.lean`: the induction over the widths, and the comparison of 2^k with 3^M by 2^50508 < 3^31867, so no number of that
  size is ever written out.

## The filling again, with a model of the joints (27 December 2026)

Everything in this section is computed on shortened tapes, not proved. `joints.py` is the layered map with any short words of
cells between the blocks, so it goes on where `layers.py` stops. It keeps the whole tape; words are run cell by cell. On 1,500
random small tapes it agrees with the machine itself wherever it gives an answer (1,308 tapes and one halt; 185 it does not model).

**With nearly the real leading digits** (error below 0.01 in the exponent, 200 cases per machine, 700 widths behind the filling)
nothing halts. In 126, 131 and 119 cases a new, far longer block stands behind the old one with a counter of at most two digits,
the form of `Width.lean` one level up; 74, 67 and 81 had not come to that form yet, and 2 runs of the second machine were given up.

**With any length** (`survey`: 60 to 399 digits, 4 starts for each, 12 widths behind the filling) some fillings halt, on each of the
three machines: at length 230 on the first, 207 on the second, 217 and 248 on the third. `trio.cpp`, run from the same tapes, halts in
the same widths (411, 566, 346 and 395).

**The dangerous form is a short block** behind the full one, with the word `0110` behind it. It appears in 4 to 5% of these cases, at 18 to 20 of
the 340 lengths on each machine. `joints.py` gives all of them up, so they need `trio.cpp`. Of 12 such tapes given to it (28 seconds
each), one halts (third machine, length 83, width 160), 6 go on for 40 widths without a halt, and 5 hit the time limit.

**The leading digits do not decide.** The short block also forms at some lengths whose leading digits are very near the real ones. Lengths
up to 3,000, 30 widths behind the filling:

| machine | error below 0.002, 3 starts each: short block | error below 0.01, 1 start each: short block | halts |
|---|---|---|---|
| `1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE` | 0 of 36 | 2 of 57 (lengths 1210, 2140) | 0 |
| `1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD` | 0 of 27 | 2 of 61 (lengths 695, 1666) | 0 |
| `1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC` | 7 of 39 (lengths 1428, 1787, 2399) | 6 of 57 (also 816, 2040, 2146) | 0 |

Of the six lengths of the third machine, `trio.cpp` follows four (1428, 1787, 2040, 2146) for 31 widths behind the filling and one (2399) for about 20
without a halt; the others, and the four of the first two machines, were not followed. So no halt was seen with nearly the real leading digits,
but whether the real filling is of the harmless kind also depends on low digits of 2^k near k = 6.45·10^10, 2.11·10^15 and 2.4·10^74,
which nobody had computed. For the third machine this agrees with the halting branch found earlier (`collision/README.md` in its folder,
"The filling"). Its digits are computed in the next section.

## The real tape of the third machine passes its filling (27 December 2026)

**`1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC` does not halt when its long block fills.** This is a computation on the real tape with all digits, not a
proof in Lean and not a shortened tape.

**What decides the filling.** In every width the long block is wiped, and the counter behind it is told only how many looks are left. So the
filling depends on the number of looks each wipe takes, which needs every base-3 digit of a number near 2^k. For this machine that is 4·10^10
digits, 8 GB. (The other two would need 1.3·10^15 and 1.5·10^74 digits, so this does not work for them.)

- `pow3.cpp` computes 2^K in base 3 by repeated squaring (two 61-bit primes, the last square through files): 2^64,543,872,940 in 10 minutes on
  4 cores with 15 GB of memory. Every power is checked against 2^K modulo three other 61-bit numbers. It then counts the looks for any
  (a·2^K + b)/c in about 10 seconds.
- `symjoints.py` is `joints.py` with every long number kept as (a·2^K + b)/c. It asks `pow3` for the two things that need digits.

**The run.** The start is the form that `Bound.lean` proves for every width before the filling, with a counter of 2 digits
(its length since width 317). The state of the counter and the length of the last block are not known, so all 9 states and three lengths were
started. After a few widths they are the same tape up to the length of the last block. Then:

| width | right of `(011)^6` |
|---|---|
| to 64,543,873,015 | long block of 40,722,649,898 digits, `011`, counter of 2 digits, `011`, last block |
| 64,543,873,016 to 024 | the counter is gone; the long block, a joint of 14 cells such as `01101100011011`, last block |
| 64,543,873,025 to 027 | long block of 40,722,649,897 digits, `(011)^6`, a new block that grows |
| from 64,543,873,028 | the same, the new block now fixed at about 2^64,543,873,029 digits, then `011`, a counter of 4 digits, `011`, last block |

So this is the harmless kind of filling. The branch in 27 that halts at width 64,543,873,020 is not the one the machine takes. A second run
from other digits (K = 64,543,872,960) and other lengths of the last block gives the same tapes.

**Behind the filling.** The state of the new 4-digit counter depends on the exact length of the last block modulo 81, that is on the wipes of all
earlier widths, which cannot be computed this way. So all 81 cases were run on, and none was seen to halt. In 57 of them, by width 64,543,873,302, the counter comes to at most 3 digits: the form of `Width.lean` one level up, where the same argument would keep the machine
running until the new block fills, near width 2^(6.45·10^10). (`Behind.lean`, below, now proves this step.)
In the other 24 the 4-digit counter breaks at a half-cleared digit and the tape takes other forms; these runs were given up between widths
64,543,873,072 and 64,543,873,310, where the last block holds a number that mixes many widths and is too long for `pow3`. The next section
covers them.

**Checks.** `symjoints.py test` compares it with `joints.py` on shortened tapes, digit for digit over 52 widths, on random lengths and on five tapes
that halt: no disagreement (it leaves out about 1 in 50). `symjoints.py server` compares the answers of `pow3` with Python integers on
more than 1,000 random questions. The counter is first hit at width
64,543,873,016, as `collision/filling/leading.txt` predicts from the leading digits alone.

The commands (needs 35 GB of free disk and 15 GB of memory):

```sh
g++ -O3 -march=native -fopenmp -o pow3 pow3.cpp
python3 symjoints.py test 30 1                                          # half a minute
./pow3 build DIR 100003 && python3 symjoints.py server DIR 100003 100   # pow3 against Python
python3 symjoints.py real DIR 64543872960 40722649898 360 split 64543873020     # makes the digits first; hours
```

## The state of the new counter does not matter (27 December 2026)

**Which of the 81 states is the real one** is out of reach. It depends on the length of the last block modulo 81, which is a sum over all 6.45·10^10
earlier widths, and each term needs all base-3 digits of its own power of 2: about 10^21 digits in total. No linear count that
is kept by both visits and looks gives a short cut: such a count modulo m would have to weigh all digits alike, and then it is 0.

**But all states behave.** A long block that is wiped sends on either nothing or 5 visits in `E`, and then a very large number n of looks. `tailsys.py`
puts this in front of every state of the counter and tries every remainder of n modulo 1458, with many lengths of the blocks, then does the same with
every form that comes out. **The list closes after 5 steps with 411 forms, and nothing halts:**

| forms | behind the new long block (`[4]`: a block of 4 digits, `[L]`: a long block) |
|---|---|
| 81 | `011 [4] 011 [L]`, the start |
| 27, 9 | `011 [3] 011 [L]`, `011 [2] 011 [L]`: the counter has become shorter |
| 45 | `011 [2]`, one of five words such as `01100111011`, `[L]`: the counter has broken; a passing form |
| 6 | `011 [1] (011)^5 [L]` |
| 243 | `011 [1] (011)^5 [L] 011 [4] 011 [L]` |

So the tape ends in the old form with a shorter counter, in `011 [1] (011)^5 [L]`, or in the last form, whose 4-digit counter is never looked at again.
It leaves none of these before a long block fills. Together with the run through the filling this says: **the machine does not halt
before its new block fills**, near width 2^64,543,873,030, that is not in its first 2^(2^64,543,873,000) steps.

This is a computation, not a proof (the next section proves the closed list). It takes for granted that n matters only through its remainders and its size against the block lengths, and tries
these by sampling: other seeds and all remainders modulo 4374 and 5040 give the same 411 forms. All 63 tapes in the logs of the two real
runs that show the digits of the counter are in the list, and the 24 cases that were given up had only the shapes in it. On 10,423 random runs of up to 4,000 widths with
random n nothing halts either. The halts of made-up fillings come from a short block that fills again soon; the real new block is not short.

```sh
python3 tailsys.py                     # half a minute; other remainders: tailsys.py 4374 11
```

## The closed list, in Lean (27 December 2026)

`lean/Behind.lean` proves that the list of the last section is closed, for every number of looks and every length of the blocks, and draws the
conclusion. All of it is checked by the kernel, in about half a minute; nothing is compiled.

The tape is `(011)^6 [M digits] (011)^6 [D digits]` and then one of the forms (`Form4`): the first block may show any number, the second one (the new
long block) a number z with z·3^M ≤ 4·2^k, and the last block has at least B digits while it can come to show a long number, at most 2·2^k.

**`second_block_reaches`, `second_block_runs`: from such a tape at width k the machine reaches every width W with 2^(W+3) ≤ 3^M · 3^(D-4) and
2^(W+2) ≤ 3^(B-4), with the tape still of this form, and does not halt on the way** (at least 2^W - 2^k steps). It asks for 5 ≤ M, 8 ≤ B and
100 M + 10 D + 10000 ≤ 2^k. The first condition on W is, up to a few widths, that the new block has not filled.

- `Words.lean`: `vis` runs the machine on a finite word with nothing known about the tape behind it, and notes each time the head
  leaves at the right end. `vis_ok` and `wrun_ok` say that this is right for every tape behind that answers those visits.
- `Behind.lean`: the forms with a broken or 4-digit counter are 129 words of 22 cells in front of one block. In place of the remainders of n, the
  proof uses that sets of these words are closed under single looks. The first visits of a width (nothing or `E^5`, then 18 looks) are computed for each
  word and for the lowest 8 digits of the last block. After them the word stays in one set, and there all looks send on only looks, or
  only visits in `E`, at a rate that is computed from 54 looks at a time. That makes the last block grow, count, or be wiped.
- `behind_step` is the closed list, `step4` one width with two long blocks, `climb4` the induction.

That the machine started on blank tape comes to such a tape is the passage through the filling, the subject of the next section. The computed tape does meet the conditions
at the start of width 64,543,873,034, whichever of the 81 states its counter had at first: M = 40,722,649,897 and the new block has D digits with
2^64,543,873,029 ≤ D < 2^64,543,873,030. In all 81 runs the last block shows 0 until then and has at least 1.2·2^64,543,873,030 digits, more than M + D, or the counter has at
most 3 digits, a form that asks nothing of the last block. (The length is estimated from the last two widths, in which n looks on a counter of 4 digits
add 2n/81 digits, and a broken counter adds more.) So with that computation the machine reaches every width up to about 1.58·D, and does not halt in its first
2^(2^64,543,873,029) steps.

## From blank tape to the closed list, in Lean (27 December 2026)

`lean/Passage.lean` joins the parts: **`blank_reaches_list`: the third machine, started on blank tape, comes at one of the widths 64,543,873,027 to 029 to
a tape of the closed list, and `blank_runs`: it does not halt in its first 2^(2^64,543,873,018) steps.** Both have one hypothesis, `Counts`.

**The hypothesis.** 14 statements about how many looks clear the long block, one for each of the widths 64,543,873,012 to 025. In 13 of them only the remainder
modulo 54 is stated; for width 024 it is the whole count. The number in the block is (32·2^k + B)/81 cut to M digits (`shown_eq`; B for each k in `wipe_offsets`), and
the count depends on all of its 4·10^10 digits. Lean cannot work it out here, because one such number takes 8 GB, and no formula for the count is known. `pow3` has worked it out, and
`wipes.py run` repeats it. So this is a proof with 14 computed numbers put in, not a complete one. They are written as a hypothesis, not as an axiom. Everything else is
checked by the kernel, but for the 31,860,224 steps up to width 13, which are compiled code (`start13`).

**What is no longer assumed** (at first there were 15 statements, each with the whole count and the number of visits sent on). How many visits a wipe sends on is decided by the
leading digits: the lower digits reach the top ones as a carry of at most 5, and all six carries lead to the same end (`carry_top`, `glider_of` in `Lead.lean`). The kernel
checks this from bounds for 2^k / 3^M. With that, width 028 needs no number.

**No state of the counter is assumed.** The tape in front of the filling has a 2-digit counter in one of nine states. All nine lead to the same word when the counter
breaks (`words_data`), and later states are covered by the closed list, which holds all of them.

| widths | what is proved | where |
| --- | --- | --- |
| 13 to 320 | the tape, on numbers | `run3`, `run320` |
| 320 to 64,543,873,011 | the counter keeps two digits, the long block has room | `Pass.lean`, `pre_climb` |
| 012 to 023 | the full block breaks the counter; one word at the end for all nine states (12 numbers) | `pass_step`, `words_data` |
| 024, 025 | the last block counts and becomes a second long block; the old one loses a digit (2 numbers) | `NewBlock.lean`, `pass24` |
| 026, 027 | either the new block grows, or the glider writes the last pieces; no number needed | `open_step` |
| 028 | the new block shows 8·484 = 3872 exactly, so the glider comes for certain; no number needed | `OpenRun.lean`, `sure_step` |
| to 2^64,543,873,018 | the closed list | `climb4'` |

`Digits.lean` has the count of looks as a function (`wc`), powers modulo a number by squaring, and bounds for 3^M / 2^s, all small enough for the kernel.

```sh
python3 tools/trio/wipes.py lean                                    # the remainders in Passage.lean against the whole counts
python3 tools/trio/wipes.py small ./pow3                            # pow3 against the definition wc, 552 short numbers, 3 s
./pow3 build DIR 64543872940 && python3 tools/trio/wipes.py run ./pow3 DIR/digits.64543872940 64543872940    # the 14 numbers
```

## Which numbers would make a filling halt (27 December 2026)

Can the 14 numbers be dropped, because every value they could take ends well? **No: with some values the third machine halts.** `values.py` takes the leading digits from the
real lengths and leaves the count of looks open: in every width it tries each remainder modulo 54 on every form of the tape, with random counts of that remainder, on the model of
`symjoints.py`. It keeps a few tapes of each form, so it is a search and not a proof.

| machine | counts used | tapes tried | halts | a short block forms |
| --- | --- | --- | --- | --- |
| `1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC` | none | 75,060, widths 64,543,873,012 to 027 | 864, all in width 020 | 1,242 |
| the same | the real ones of 018 and 019 | 53,548 | 0 | 1,404, from width 022 |
| the same | the real ones of 018 to 024 | 9,715 | 0 | 0 |
| `1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE` | none | 67,716, from 6 widths before the filling to 7 after | 0 | 810 |
| `1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD` | none | 38,124, the same widths | 0 | 864 |

So for the third machine 7 of the 14 numbers seem to be enough, but a proof from those 7 would need more forms of the tape, and it is not written. For the other two no
number was found that halts them at the filling, and none of the numbers is known: they depend on all of 1.3·10^15 and 1.5·10^74 digits. The open case is a short block of 5 to
5,000 digits behind the full one, 1 to 3% of the tapes. That is the form that can halt later. `values.py` follows some of them, but the model or the time runs out, so
what becomes of them is not known. A Lean proof for these two would have to settle the short blocks first.

**The remainders cannot be had more cheaply.** A count of looks is not arithmetic on the block's number: it counts digits, and carries run through the
block. On random blocks of 200 digits, changing one digit anywhere changes the count modulo 54 in 89% of cases, and its parity in 44%. So no
computation modulo 54, or any other small number, gives the 13 remainders without all digits.

**The short blocks, run exactly** (`fill.py MACHINE shorts`). The model gives up on a short block, because the word `0110` behind it eats into the blocks
around it. `trio.cpp` follows them on shortened tapes whose leading digits are within 0.01 of the real ones (lengths 60 to 419, any counters, 0 to 2999 more
words in the last run), from 6 widths before the filling to 40 after:

| machine | fillings | a short block forms | of those: filled again, back to the usual form | time limit (60 s) | halts |
| --- | --- | --- | --- | --- | --- |
| `1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE` | 63 | 6 (14 to 47 words) | 5 | 14, 1 of them with a short block | 0 |
| `1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD` | 210 | 1 (9 words) | 1 | 10 | 0 |

So on these tapes a short block fills again within 40 widths and the tape goes on as usual. That is a sample of shortened tapes, not the real ones: with other
leading digits a short block can halt (third machine, length 83, above).

The leading digits put the fillings at width floor((M + 31)·log2 3) for the first machine and floor((M + 149)·log2 3) for the second (M digits in the long block). `Bound.lean` stops
438,893 widths and about 5·10^64 widths before that, because it uses a simple fraction for log2 3.

```sh
python3 tools/trio/values.py 1                 # the first machine; 2 for the second; a second argument is the seed; about 1 min
python3 tools/trio/values.py 3 1 16            # the third machine with every count open: halts in width 020
python3 tools/trio/values.py 3 1 16 18,19,20,21,22,23,24     # with the 7 real counts: no halt, no short block
python3 tools/trio/fill.py 2 shorts 210 11 2                  # the short blocks, exactly (needs ./trio); 63 1 11 for the first machine; 10 to 60 min
```

## Checks

- **Against the machine, on the real tapes**: whole tape and step count equal at all 35 flips of the counter up to width 17
  (`trio MACHINE 17 check`, to 2.3·10^10 steps on the third machine).
- **Against the older exact run of the third machine** (`c/odo.c`): the 16 flip steps in its table, up to
  101,213,336,369,863,186, are the same numbers.
- **Against the machine, on random tapes** (`trio test`): 6,200 small tapes, 45,191 flips with the whole tape and
  the step count equal, and 2,485 halts at the same step. No disagreement.
- **After the change for repeated fillings**: 750 more random tapes, 8,159 flips and 295 halts agree; the real runs to width 350
  are the same line by line; `trio nested` agrees at 92 more flips, with 12 such leaps.
- **The second kind of leap** needs longer runs than the machine can make. `trio nested` runs tapes with and without it:
  steps and tapes agree at 245 flips, with 41 such leaps.

## Use

```sh
g++ -O2 -o trio trio.cpp -lgmpxx -lgmp            # needs GMP (libgmp-dev)
./trio 1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD 500    # 1 to 2 minutes; or 1, 2, 3 for the machine
./trio 3 16 check                                 # with the machine beside it
./trio 1 160 cut 57 60                            # second block cut to 60 words at width 57
./trio test 400 1 5000000                         # random tapes: number, seed, steps
./trio nested 4 1 24                              # number, seed, width
./trio from 146E 40 'TAPE'                        # go on from a tape as printed at the end of a stretch
python3 fill.py 3                                 # short blocks that behave like the real one
python3 fill.py 2 survey 100 1                    # fillings with arbitrary leading digits
python3 fill.py 3 99 10 25 8                      # 8 of the 162 fillings, about a minute
python3 layers.py 400 --invariant                 # the layered digit map of the third machine, from width 13
python3 layers.py 1500 --machine 1 --invariant    # the first machine, from width 1 (--machine 2: the second)
python3 joints.py selftest 1500                   # the model with joints against the machine
python3 joints.py 1 200 1 700                     # 200 fillings with nearly the real leading digits (needs mpmath)
python3 joints.py 2 survey 60 400 4 12            # every length: short blocks and halts
python3 joints.py 3 survey 60 3000 3 30 0.002     # only lengths with nearly the real leading digits
```

The cost per width is a few hundred to a few thousand simulated visits, up to 50,000 on the first machine, where the small
counters have a long common period.
