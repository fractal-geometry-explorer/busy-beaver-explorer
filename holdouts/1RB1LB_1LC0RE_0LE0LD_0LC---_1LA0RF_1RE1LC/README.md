# 1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC

bbchallenge id 149506. One of the six-state holdouts. Analyzed by hand (group G02), partly: shift rules proved, cascade only observed.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LB |
| B | 1LC | 0RE |
| C | 0LE | 0LD |
| D | 0LC | --- |
| E | 1LA | 0RF |
| F | 1RE | 1LC |

## What it does (observed)

With x = `1110`, at step 2,048,043,645 the tape is

    A>0 1 0 x^5326 1 0 11 0 x^579 00 x^3766 1 0 11 0 x^1939 1 0 11 0 x^78 00 x^5 111   (+ ~60 cells right of start)

At each later visit of the left end the segment before the `00` marker loses ~26 words and the one after gains as
many (579 -> 9 and 3766 -> 4336 by step 2,075,216,540); the first segment gains ~3.5. Then the marker restarts
(`x^5405 00 x^5 1 0 11 0 x^4345 ...`) and the marker of the last segment moves by 8 (`x^78 00 x^5` ->
`x^70 00 x^13`). The right side gains one cell per record, records about 1.5 times apart (3.0e8, 4.9e8, 7.6e8,
1.11e9, 1.61e9, 2.41e9).

## Decode (14 December 2026)

See [decode/NOTES.md](decode/NOTES.md): a list of frozen segments x^S separated by `10110`, with S about 70, 1,939, 4,345 and 25,426. New segments are born at the left, and a `00` marker travels through the list without changing the segments' sizes (observed to 3·10^10 steps).

## Lean

`lean/Rules.lean` (from `py/rules.py`): twelve shift rules over 2- and 4-cell words, found by a symbolic search,
each for every n and every tape around.

**Three more rules and the mirror (23 December 2026).** Counting the steps of the run that are copies of a rule
(`python3 ../1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---/py/coverage.py 3e7 D`, which runs this machine's table in
the mirror) showed that, of the two long sweeps of a round trip, the twelve rules cover only the leftward one. Three rules were added, and now 99.64% of
the first 3·10⁷ steps are rule copies:

    L E> 1 (0111)^n R   ->   L (0001)^n E> 1 R      74.64% of the steps   (shift_E_0111_r, 12 steps a word)
    L (0010)^n C> 0 R   ->   L C> 0 (1110)^n R      24.85% of the steps   (shift_C_0010_l)

with `shift_E_011_r` (the same over `(011)^n`) and `shift_B_0_r` (B, on a 1, goes right over `0^n` and leaves `1^n`).
The turns between the sweeps are not proved.

`lean/Mirror.lean` (from `py/mirror.py` in the partner's folder): this machine's table is the table of
1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB--- read in a mirror with its states A, B, C, D, E, F renamed to B, C, E, A, F,
D (`is_mirror`), and this machine halts from blank tape if and only if that table halts from blank tape when started
in its state D (`halts_iff`). The two runs are different; nothing says they halt together.

**The turns (24 December 2026).** Cut where a rule copy starts, this machine's run has 26 kinds of stretches in
between, and no new kind after step 112,146 (observed to 2·10¹⁰ steps, on the mirrored table: `c/turns.c` in the
partner's folder, start state D). 21 of the 26 also occur in the partner's run. All are proved as rules for every tape
around, in the mirrored table: `lean/Turns.lean` in the partner's folder, whose README has the list. So on that stretch
this run is 15 sweep rules and 26 turns, none of which contains the halting transition.

## No halt in 10^7237 steps, in Lean (28 December 2026)

The run is the partner's table started in state D, read in a mirror. In that table the tape has a clear shape. From step
233,971 on, the run comes back again and again to the form

    0^inf (1110)^k 1101 B> 001110 W          k = 72, 74, 76, ...

where W is a nest of gates with a counter at its end, the same objects as in the partner's run (its README, "The frontier"
and "Gate by gate"). **One round leads from k to k + 2**, for every even k from 8 on and every W whose visits go through
(`round`). In a round W gets three visits, three markers and about 3k/2 more visits. In this run each round
costs the first gate about one word: it has 1,941 words when it is born (k = 80).

**When the first gate is used up, the front takes the next gate in.** This happens after round 1,944 (k = 3,960). For
a few turns the front is irregular. Then the form is back with k = 10,250: the front has grown by the 6,284 words of the next
gate and 6 more. Behind it stands the gate after that, with about 23,500 words, and the same rounds go on.

**Every such change is proved** (`change_lead`, `lean/FrontChange.lean`, kernel only, 14 seconds). Let k be even and at least 40,
the first gate have one word left (flag 0), and the second gate m words, m at least 10. Then the run always comes back to
the start form, with a front of k + m + s words. The number s is between 3 and 9. It depends only on k mod 8, m mod 2 and the flag of the
second gate, so there are 16 cases:

| k mod 8 | m even, flag 0 | m even, flag 1 | m odd, flag 0 | m odd, flag 1 |
|---|---|---|---|---|
| 0 | 7 | 6 | 5 | 7 |
| 2 | 4 | 6 | 4 | 5 |
| 4 | 4 | 5 | 9 | 7 |
| 6 | 8 | 4 | 3 | 4 |

The same theorem gives the list of all visits to the gates behind. There are so few cases because a marker walks
through the old front in steps of 8 words and through the new part in steps of 2. The path of each case was read off from four
small runs (`py/front_change.py`): 32 rules on blocks and 5 loops cover all 16. Lean checks each rule for all lengths at once and
then puts the paths together (`lean/FrontPath.lean`).

**Result.** The partner's program (`nestRun`) works out all visits to the gates in one pass over the tape. 1,944
rounds, the change, and 12,000 more rounds go through and take more than 10^7237 steps, so this machine does not halt before
(`H149506.no_halt_far`, `native_decide` with compiled code, about 9 minutes). `farRun` takes a list of numbers of rounds, with a change after
each number but the last. The proved bound was 10^44 at first, and the longest computed run stood at 10^1228 (the partner's README,
"The frontier").

The Lean files are in the partner's folder, because they use its rules: `lean/FrontD.lean` (the front), `lean/RoundD.lean`
(the round), `lean/FrontLead.lean`, `lean/FrontPath.lean`, `lean/ChangeData.lean` and `lean/FrontChange.lean` (the change of the
front), `lean/FarD.lean` (all together), `lean/NestFarD.lean` (the start and the result).

```sh
holdouts/1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---/lean/check_far_d.sh
python3 holdouts/1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---/py/gatewise.py --check 60 D    # against nestsim.py: the same tapes
```

## Fronts of odd length, used-up gates, and the first gates for 100 million rounds (28 December 2026)

**An odd front stays as it is.** `round_odd` (`lean/RoundD.lean`, kernel only): for every odd k from 9 on, one round leads from the
start form with k words back to the start form with k words. The gates behind get one visit, the marker, one word off and (k - 3)/2 visits.
In 4 of the 16 kinds of front change (table above, k even and m + s odd) the new front is odd. From then on the front does not change
until a gate behind it is used up. This is the regime of the partner's run: its cycle has a front of 189 words (`startOf_eq`). So for odd
fronts the two machines are one problem.

**The first gates alone** (`c/fronts.cpp` in the partner's folder, computed, 28 seconds). What a visit does to the first gates does not
depend on what stands behind them, as long as the run goes on. So they can be followed much further than the whole tape. The program uses
the rules proved in Lean, and after 2,000 rounds it has the same gates as the Lean program. Rounds are counted from the first change on:

| round | front before | second gate | front after | first gate after |
|---|---|---|---|---|
| 0 | 3,960 | 6,284 | 10,250 | 23,489 |
| 23,487 | 57,224 | 116,176 | 173,406 | 4,121,447 |
| 4,144,932 | 8,416,296 | 2,026,467 | 10,442,768 | 4,949,267 |
| 9,094,198 | 20,341,300 | 9,400,718 | 29,742,022 | 11,307,732 |

All these fronts are even. The last first gate has an even number of words, so it keeps its length, and the second gate shrinks. In round
29,832,998 the second gate is used up. It vanishes, and the gates in front of it and behind it become one gate of 16,745,130,743 words.
Then the rounds go on. The program was stopped after 100,000,000 rounds, with a front of 211,553,626 words.

**Gates that are used up.** When the marker comes in, a gate asks the next gate for one word or for two: let the gate have n words and the flag f; it is
one word if n + f is even, and two if n + f is odd.

- *A gate that has just as many words as it is asked for stays* (`last_one` and `last_two`, `lean/UsedUp.lean`, kernel only, for all
  lengths). No frontier may wait at it. It is left as two cells, `0 flag`. 3 or 6 visits later the marker comes to it, and it has words again. All of this is as the
  rules say for longer gates. This is also what `py/short_gate.py` finds in small cases, cell by cell.
- *A gate of one word that is asked for two vanishes* (`vanish_sound`, `lean/Vanish.lean`, kernel only). Let the gate in front have n words, n
  at least 8, and the gate behind m words, m at least about 10, with no frontier waiting at any of the three. After 4 or 8 visits the two long gates are one, with 2 to 4 words more than both together, and the marker
  stands or waits behind it, as after every crossing. The function `vanish` gives the length and all visits to the gates behind. They depend only on
  n mod 4, m mod 2 and the three flags. No case halts.

The first visit is the crossing of the gate in front, the last one the joining of the two gates. `py/vanish.py` reads the path of each kind of visit off from
four small runs, and Lean checks it for all lengths at once (`lean/Walk.lean`, `lean/VanishData.lean`), as for the
changes of the front. The program for the first gates uses only rules proved in Lean. In 120 random small nests in which a gate vanishes it agrees with runs cell by
cell (`py/check_fronts.py`).

**What comes next.** A Lean run through the next change of the front needs 23,487 rounds. The time of the program for the whole tape grows with the square of
the number of rounds, so this takes more than an hour, or a faster way through the deep gates, where the numbers have thousands of digits
and differ only in the last ones.

The rounds, the changes of an even front and the vanishing of a gate between two long ones are now proved for all lengths. For a proof for all time
three things are missing: a used-up gate at which the frontier waits, the case of an odd front whose first gate is used up, and above all a reason why two neighbouring
gates are never short at the same time. That is a statement about the lengths that the counter leaves behind, and it looks like chance (the partner's
notes, "Gates run out").

```sh
cd holdouts/1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB--- && g++ -O2 -o /tmp/fronts c/fronts.cpp
/tmp/fronts 100000000 $(python3 py/gatewise.py --front 1944 12)
python3 py/check_fronts.py 40      # against runs cell by cell, 10 seconds
```

## Halting

Only D1 halts. Open. n-gram CPS (widths 3..7) fails; no halt in 10^9 steps (C).

## Notes for later

* Take the visit of the left end as the sample, prove the per-visit rule (b - 26, c + 26, a + 3.5 on average: the
  exact rule depends on parities) with `bbtools.symtm`, then the rule for the marker's rebirth; this gives a
  multi-digit counter whose overflow should decide D1.

## Family screen (F09, 13 November 2026)

The 22 machines of family F09 were screened in one way, to decide which family each belongs to. `holdouts/1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---/screen/screen.py`
runs the machine from blank tape for 2·10^10 steps and, at the first new leftmost and rightmost cell after each
threshold 10^6·4^k, compresses the tape twice: repeats of a word of at most 40 cells (level 1), then repeats of
groups of such tokens (level 2). A bounded description keeps the number of level-2 tokens bounded while the tape
grows. The long runs use the macro simulator `holdouts/1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA/c/msim.c`, sampled at one record per leading digit of the step count.
Everything in this section is observed in one run; none of it is proved.

| record | step | visited cells | cells in no repeat | repeats | level-2 tokens | largest repeat / tape |
|---|---|---|---|---|---|---|
| left | 256,060,160 | 16,252 | 7 | 9 | 16 | 0.48 |
| right | 300,981,518 | 19,408 | 4 | 4 | 8 | 0.58 |
| left | 1,024,035,610 | 31,804 | 11 | 10 | 18 | 0.33 |
| right | 1,112,489,184 | 35,733 | 4 | 5 | 9 | 0.49 |
| left | 4,096,189,910 | 73,208 | 11 | 10 | 18 | 0.65 |
| right | 6,272,872,020 | 95,117 | 9 | 4 | 13 | 0.73 |
| left | 16,384,326,928 | 136,162 | 9 | 11 | 20 | 0.38 |
| right | 18,119,743,260 | 149,702 | 8 | 6 | 14 | 0.68 |

**Proposed family: F01, periodic blocks driven by a bounded engine** (the table of 1RB0LC_0RC0RF… mirrored, from another start: a few long blocks and a short rest).

8 to 20 level-2 tokens at every record from 2.6·10^8 to 1.8·10^10 steps. In the macro simulator (blocks of 4 cells) the tape has 6 to 26 runs at the sampled right-end records up to 1.5·10^19 steps. For example at step 18,119,743,260 the tape is `1 (1000)^5621 101 (0010)^25428 1 (0010)^4347 (0001)^1938 0^6 (1000)^88 100`: four long blocks, one of 88 copies and five short pieces.

The table is that of 1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB--- read in a mirror with the states renamed (`related.json`), started in another state. The two runs are different (the block lengths have nothing in common on this screen), so nothing is claimed about one from the other; what carries over is the table, and with it any sweep rule proved for all lengths.

A few periodic blocks trading copies, with a bounded rest: the F01 shape.

Next step: Sample at the right-end records (state F), where the tape has 4 to 6 tokens, and find the map between consecutive ones; then the F01 closure test.

## Pages

- [`pages/holdouts/1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC/explainer.html`](../../pages/holdouts/1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC/explainer.html)
- [`pages/holdouts/1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC/proof-status.html`](../../pages/holdouts/1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC/lean/check.sh
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---`](../1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---/README.md): rename A→D, B→A, C→B, D→F, E→C, F→E and exchange left and right; it is this table started in state B, in a mirror

<!-- end of related machines -->
