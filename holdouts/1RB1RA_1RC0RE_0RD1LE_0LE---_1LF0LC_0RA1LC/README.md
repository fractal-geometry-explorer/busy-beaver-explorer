# 1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC

bbchallenge id 23160. The left side is the six-cell word 010111 repeated, cut into runs whose lengths are almost always 2^k − 1 and that merge in pairs (127 + 1 + 127 = 255), a binary-carry-like structure, swept by a bouncer.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RA |
| B | 1RC | 0RE |
| C | 0RD | 1LE |
| D | 0LE | --- |
| E | 1LF | 0LC |
| F | 0RA | 1LC |

## What it does

The tape is built from the six-cell word `010111` in its rotations (`p = 010111, q = 101011, r = 110101,
s = 111010`). Moving right, A crosses runs of any length and B crosses `101110` (`lean/Rules.lean`, kernel):
`A> (010111)^n -> (101111)^n A>` and three more rotations, `B> (101110)^n -> (011111)^n B>`.

At the left end the tape is a far-left reservoir `q^n r^m`, then runs `s^n` separated by single 1s and grouped by
`1^3 0`, e.g. (step 37,591,608)

    F>0 q^462 1 0 s^13 1 s^126 1 s^127 1 s^127 1 s^127 1 s^127 1 s^95 1 s^17 1^3 0 s^6 1 s^15 1 s^15 ...

Interior run lengths are 2^k - 1 in 259,121 of 260,035 samples (heuristic). Equal runs merge like binary carries
(127 + 1 + 127 = 255). The left side grows like sqrt(steps), the right side like a smaller power (fitted exponent 0.31).

## Status

Open, parked as Collatz-like (25 December 2026). Lean, kernel: halting configurations, the crossing rules, 25 trips over run lists of any length (`lean/Trips.lean`), the re-cut lemma, and that a halt needs `2 2` in the word of run lengths at some earlier time (`lean/HaltNeeds22.lean`). Lean, compiled evaluation: **no halt in the first 10^100 steps** (`lean/LongFronts.lean`, see *Exponentially many trips*). DeepMind's kernel-checked stack reduction gives that the machine halts iff B meets `0 0 1` (see *Stack model*). Measured: no `2 2` in 300 million trips. Words of the shape the run uses can halt when the distances between fronts are tuned (a train of six fronts halts after 18,315,244,834 steps), so a proof needs a law for those distances in the run from blank tape.

## Decode (14 December 2026)

See [decode/NOTES.md](decode/NOTES.md): the runs are doubled by fronts (m to 2m+1), one front per level, slower fronts on longer runs (observed, not proved).

## Proved trips over run lists (14 December 2026)

`lean/Trips.lean` (kernel): 25 consecutive trips of the head over a tape of run lists of ANY length around one front, including the front taking copies and a full trip to the right end. `lean/Recut.lean` (kernel): the list re-cut lemma. See [decode/NOTES.md](decode/NOTES.md): the left part and the front repeat every 10 trips, but the right end carries a second front, so a proof has to be built region by region.

## Stack model: one trip is one map (15 December 2026)

See [decode/STACK.md](decode/STACK.md). DeepMind's kernel-checked stack reduction for this machine (cryptids,
`StackReduction/M_1RB1RA_1RC0RE_0RD1LE_0LEHHH_1LF0LC_0RA1LC.lean`) reads the tape as two stacks of run lengths with
eleven rules. Two facts follow at once: every left sweep runs to the left end, and F can never meet the halting
pattern, so **the machine halts if and only if B meets `0 0 1`** (two adjacent zeros then a 1). One whole trip is a
left-to-right finite-state map on the word right of the head (`py/stack.py`, `pass_map`, checked against the rules on
200,000 random words and against the raw machine cell for cell). In sampled real trips every 0 inside the word sits in `3 0 1` (rarely `1 0 1`).
Window languages (4 to 8 entries) are not closed under the map; fronts placed at random never halt unless a `0` front
touches another front. **Words of the right form can halt (25 December).** For a while it seemed that every word made of
1, 3, 4, each 4 directly after a 1, is safe, which would have decided the machine. It is false: six fronts at distances 3938, 984, 245, 61, 15 and 6 before two touching walls halt,
after 18,315,244,834 steps of the machine itself (`decode/oneway/halting_tape.c`). The distances are in ratio 4, so all fronts arrive at once, and changing one of them by a single copy removes the halt.
The run from blank tape has never been near such a train. See "A train of fronts that halts" in [decode/STACK.md](decode/STACK.md).
The rule about the 4s is needed: without it some words halt (`5 4134314434444414` in trip 295; 25 December). A halt needs `2 2` in the word at some
earlier time (proved in `lean/HaltNeeds22.lean`), which the run from blank tape has not shown in 300 million trips (`decode/oneway/jump.cpp`).
Words made only of the pairs `1 3` and `1 4`, where the run starts, avoid it up to 16 pairs, but some with 25 pairs or more reach it. See "What a halt needs", "From birth to birth", "A second front", "Even pairs", "Separated walls", "At one fixed place" and "The claim about separated walls is false" in [decode/STACK.md](decode/STACK.md).

## Exponentially many trips (28 December 2026)

Read the tape between the fronts as a word over `X = 101110` and `W = 1011110`. A trip enters a cut of the tape in state B and
comes back over it in state F, leaving `10` (it *hands back* X) or `110` (it hands back W).

- **A word is shifted by every trip** (`trips_word` in `lean/Words.lean`, kernel): it hands back its first symbol and takes over, at its far end,
  the symbol that the rest hands back. The blank end `X 0 0 0 ...` hands back W for ever.
- **A front is a finite machine.** For example `X 1110 -> X 10 -> X 111010 -> X 1010 -> X 1110` in 4 trips: it uses up 2 X, puts 4 on its left and
  lets 1 trip go on. `Loc` states such a fact for any tape behind it; facts can be joined, repeated, and put in front of a tape of which the same kind of thing is known.
- **Piles.** Runs of equal length, `(X^a W)^n`, are crossed all at once for any n.

`lean/Fronts.lean` is a program made of these facts, with exponents of any size, and the proof that it is right (`longRun_ok`). It joins the steps of one front
as long as the word right of it lasts; without that the work doubles with every further front. `lean/LongFronts.lean` (`lean/check_long.sh`) runs it for 10^100 steps from
blank tape. Whenever the left end stops for a moment (about 500,000 times on the way), the tape has at most 17 fronts (counted by the program, not proved). The program finds its facts itself, so it runs from any tape of this form.

**Will it halt? (measured, not proved)** `lean/check_long.sh meetings 340` follows the run to 2^340 trips and notes every meeting of two fronts. The third front is then always about as many symbols
away as there were trips. The tapes that halt need several fronts arriving together, exact to a copy, so a halt is very unlikely (a rough estimate gives less than 10^-80). See "How far the third front is when two meet" in [decode/STACK.md](decode/STACK.md).

## For later

**Parked on 25 December 2026** as Collatz-like (a judgement, not a theorem). What to know before picking it up again:

- A proof must control the order in which trips reach a wall. Words in general can send any order, and the right one pushes separated walls together, so no argument that looks only at the gaps between walls can work.
- Test any new claim about words with chosen orders of trips, not with random words. Random tests missed the 103-entry counterexample (`decode/oneway/even_pair_word.py`).
- Words of the right form do halt when the distances between fronts are tuned (see above). Pick it up again only with a law for the distances in the blank-tape run itself. See "Next steps" in [decode/STACK.md](decode/STACK.md).

Older ideas:

1. Prove the turn-around moves at run boundaries (`1`, `1^3 0`, the reservoir) as symtm rules.
2. Derive the map on run lists per sweep and check it against `tokrun`.
3. Look for an invariant (run lengths 2^k - 1 except near the reservoir) that excludes the halting boundary.
More than a day.

## Reproduce

```sh
./tokrun 1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC 2000000000 p=010111,q=101011,r=110101,s=111010 L 100000 | tail
. /etc/profile.d/lean.sh && holdouts/1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC/lean/check.sh
holdouts/1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC/lean/check_long.sh   # the 10^100 steps
```

## Family screen (F09, 13 November 2026)

The 22 machines of family F09 were screened in one way, to decide which family each belongs to. `holdouts/1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---/screen/screen.py`
runs the machine from blank tape for 2·10^10 steps and, at the first new leftmost and rightmost cell after each
threshold 10^6·4^k, compresses the tape twice: repeats of a word of at most 40 cells (level 1), then repeats of
groups of such tokens (level 2). A bounded description keeps the number of level-2 tokens bounded while the tape
grows. The long runs use the macro simulator `holdouts/1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA/c/msim.c`, sampled at one record per leading digit of the step count.
Everything in this section is observed in one run; none of it is proved.

| record | step | visited cells | cells in no repeat | repeats | level-2 tokens | largest repeat / tape |
|---|---|---|---|---|---|---|
| left | 256,008,103 | 20,924 | 19 | 50 | 43 | 0.48 |
| right | 263,749,973 | 21,408 | 9 | 42 | 38 | 0.40 |
| left | 1,024,028,861 | 46,040 | 5 | 185 | 42 | 0.25 |
| right | 1,025,527,289 | 46,077 | 3 | 167 | 32 | 0.25 |
| left | 4,096,021,986 | 88,682 | 11 | 181 | 46 | 0.15 |
| right | 4,098,030,776 | 88,717 | 5 | 164 | 38 | 0.15 |
| left | 16,384,228,978 | 177,835 | 4 | 175 | 48 | 0.14 |
| right | 16,385,178,127 | 177,839 | 6 | 161 | 52 | 0.14 |

**Proposed family: F06, block-list counters** (blocks of 2^k − 1 copies of period-6 words: a binary counter structure).

At the records the tape is blocks of the rotations of one six-cell word (`110101`, `111010`, `010111`, `101011`), and many of the numbers of copies are one less than a power of two (7, 15, 31, 127, 1,023, 2,047), the same count repeated for the rotations of the word. With groups counted once the description is 32 to 52 level-2 tokens at the records from 2.6·10^8 to 1.6·10^10 steps; counted singly the blocks number 161 to 185 from 10^9 steps on, and the macro simulator (blocks of 6 cells) has up to 19,127 runs by 2·10^17 steps.

Blocks with 2^k − 1 copies in a list that grows slowly are the levels of a binary counter: F06.

Next step: The carry rule that merges two blocks of 2^k − 1 into one of 2^(k+1) − 1, as an exact map on the list of block lengths.

## Pages

- [`pages/holdouts/1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC/explainer.html`](../../pages/holdouts/1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC/explainer.html)
- [`pages/holdouts/1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC/proof-status.html`](../../pages/holdouts/1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC/proof-status.html)
