# 1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF

bbchallenge id 13552.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LB |
| B | 1RC | 1LC |
| C | 1LD | 1RE |
| D | --- | 0LA |
| E | 1RE | 0RF |
| F | 1RA | 0LF |

## Status

**Open.** The macro structure below is read off long runs (heuristic: not yet stated as rules or proved); no
decision. Lean (`lean/Blank.lean`): no halt in 10^7 steps; C (`tools/c/triage.c`): none in 10^9.

## What it does

The two machines `1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF` and `1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF` differ only
in E0 (1LE or 1RE) and look alike. Next to the left end the tape is `(01)^4 (10101001)^n` followed by a long stretch
built from the words `10`, `01`, `0110`, `1001` (e.g. `(10)^10 010110100101 (10)^3 01100101100110 (1001)^3 ...`). The
block count n grows by one every few visits to the left end. It does not drop: from time to time a new block starts at the
left end in front of the old one (see [What a halt needs](#what-a-halt-needs-25-december-2026)). The stretch behind it changes only near its left end. The
halt is D0, reached only if the head reads a 0 in state D, which has not happened in 10^9 steps.

## Decode (14 December 2026)

See [the decode notes](../1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF/decode/NOTES.md): the block next to the left end is not reset. From time to time a new block starts at the left with n = 3, and the old one stays in the list behind it (observed).

## For later

Show that the head never runs to the blank right end while the block 1, 2, 1, 2 at the left end is missing; see
[A halt needs two bad arrivals at the right end](#a-halt-needs-two-bad-arrivals-at-the-right-end-27-december-2026). Or run on until a trip reaches the right end in state E, which would prove that the machine never halts.

## First look

Growth class **fixed/sqrt** (left: sqrt, exponent 0.525; right: fixed,
exponent 0.049). After 1,000,000,000 steps: 23,775 cells visited (18,423 left of the
start, 531 right), 12,567 ones.

- left, step 971,416,712: `B>0 0^2 1 0 1 0 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 `
- left, step 987,198,650: `B>0 0^2 1 0 1 0 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 `

## Family screen (F09, 13 November 2026)

The 22 machines of family F09 were screened in one way, to decide which family each belongs to. `holdouts/1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---/screen/screen.py`
runs the machine from blank tape for 2·10^10 steps and, at the first new leftmost and rightmost cell after each
threshold 10^6·4^k, compresses the tape twice: repeats of a word of at most 40 cells (level 1), then repeats of
groups of such tokens (level 2). A bounded description keeps the number of level-2 tokens bounded while the tape
grows. The long runs use the macro simulator `holdouts/1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA/c/msim.c`, sampled at one record per leading digit of the step count.
Everything in this section is observed in one run; none of it is proved.

| record | step | visited cells | cells in no repeat | repeats | level-2 tokens | largest repeat / tape |
|---|---|---|---|---|---|---|
| left | 256,132,772 | 10,390 | 177 | 24 | 98 | 0.95 |
| right | 288,785,204 | 10,846 | 95 | 27 | 90 | 0.97 |
| left | 1,024,087,802 | 23,968 | 3,025 | 382 | 139 | 0.74 |
| right | 2,797,177,046 | 33,802 | 72 | 24 | 72 | 0.99 |
| left | 4,096,047,796 | 49,202 | 12,699 | 1,581 | 90 | 0.48 |
| left | 16,384,178,554 | 83,440 | 2,441 | 298 | 118 | 0.94 |

**Proposed family: F11, defect gases and irregular zones** (a growing block (01101010)^n and behind it a zone written in the pairs 01 and 10; borderline F01).

At the left-end records the tape is `0^3 101 (01101010)^n` followed by a zone written in the pairs `01` and `10`. The block grows (n = 1,230 at 2.6·10^8 steps, 9,822 at 1.6·10^10). The zone has 98, 139, 90 and 118 level-2 tokens at the left-end records at 2.6·10^8, 10^9, 4.1·10^9 and 1.6·10^10 steps, so it did not grow on this screen. It does contain long waves: at 4.1·10^9 steps one 64-cell word is repeated 390 times inside it, at 1.6·10^10 steps 69 times, which is why the count of cells outside short repeats swings between 177 and 12,699.

On these numbers alone the machine fits F01 (two periodic blocks and about a hundred irregular tokens). It is put in F11 with its sister 1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF, whose zone of the same kind grows, because the zone is the engine and it is a word over two letters with no bound known. The two machines differ in one transition (E on 0) and their runs are different: nothing is claimed about one from the other. If a closed-set test is wanted, this is the one of the two to try.

Next step: The same reading of the zone as a binary word; in this machine also the life of one wave (the 64-cell word), from its birth to its end.

## Pages

- [`pages/holdouts/1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF/explainer.html`](../../pages/holdouts/1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF/explainer.html)
- [`pages/holdouts/1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF/proof-status.html`](../../pages/holdouts/1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF/lean/check.sh
```

## Counters-a pass (4 December 2026)

DeepMind's `HasStackReduction` file for this machine (cryptids PR 58, `StackReduction/M_1RB0LB_1RC1LC_1LD1RE_HHH0LA_1RE0RF_1RA0LF.lean`) proves that the run stays in a family of configurations written as two stacks of block lengths, with the same modes and `MItem` DFA as its twin; it proves closure only (each configuration of the family reaches another one or the halt), and its rules move one block at a time, so as a simulator it is the machine itself at block level. The exact run below uses the block macro simulator `c/msim_ca.c` of `holdouts/1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF` (a copy of `holdouts/1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA/c/msim.c` with a settable run capacity and a quiet output), validated against `tools/c/tmrun.c` by `py/check_msim_ca.py check 1e10` (same state, head and tape after about 10^10 steps).

- **No halt in 1,038,592,697,103,377,208 steps** (1.04·10^18; trusted): `python3 holdouts/1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF/py/check_msim_ca.py deep 1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF 1e22 33554432` stops there because one sweep produced more than
  2^25 runs (a sweep whose blocks alternate is not compressed by this simulator).
- **Zone collapses (heuristic, new).** As for the twin: the zone collapses at left widths of about 4,000, 10,000, 30,000,
  82,000, 218,000, 586,000, 1,568,000, 4,188,000, 11,188,000, 29,886,000 and 79,828,000 blocks (steps 2.5·10^9 … 1.0·10^18),
  ratios settling at **2.671** (the twin: 2.400).

## Where it can halt (24 December 2026)

`lean/Untouched.lean` (kernel, written by `tools/haltside/lean_cert.py`): `halt_untouched`, if the run from blank tape halts, the
head is then on a cell it has never visited, with untouched tape all the way to the left. How often the head reaches that end is in
[HALT_SIDE.md](../HALT_SIDE.md).

## What a halt needs (25 December 2026)

The machine and its sister `1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF` were decoded together. Both stay open.

**One trip of the head (`../1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF/py/trips.py`; computed, not in Lean).** Call a trip the way of the head from a turning place near one end of
the tape to the next turning place, with steps back of at most 9 cells. What a trip writes is an exact finite transducer. It is closed under
both values of every next cell, so it holds on every tape the run can meet and is not read off a sample: 45 fronts for trips right
(15 states when minimal) and 24 for trips left (20 when minimal). The head halts only if it reads `00` on a trip left. Trips right
never leave `00` behind. So a halt is possible only at the blank left end, when the head arrives there in the wrong state. This agrees with
`halt_untouched` above.

**The block is a shield (observed).** A regular block `(10110101)^n` lies at the left end. A trip left either turns within a few cells of
the right edge of the block, or runs through the block and arrives in the good state. A trip of one kind leaves the block as it is. A trip of
the other kind turns the whole block into `(11111110)^n`, and a new block of `10110101` starts in front of it. This happened at steps
161,923; 1,265,582; 6,915,565; 35,892,502; 288,805,273; 318,444,192; 2,835,048,461; 2,846,731,162; 20,942,781,163 and 21,006,026,468 within the first 3·10^10 steps (`../1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF/c/births.c`), with
195, 469, 1,093, 3,309, 903, 10,579, 100, 28,401 and 409 visits to the left end between them. From the first of these steps on, the first 40 cells of the tape take only
seven values, and all 10 replacements go through them in the same order:

  1. `1011111110110111111101111111011111110111`
  2. `1011010110110101101111011011111111011111`
  3. `1011010110110101101011011111111111101101`
  4. `1011010110110101101111101011011111110111`
  5. `1011010110110101101101011011010110101101`
  6. `1011010110110101101101011011010110111110`
  7. `1011010110110101101101011011010110110101`

While the new block is short, there are entries from the right that would halt on it, but the old block keeps them out.

**Lean (`lean/Shield.lean`, `lean/ShieldProof.lean`; `native_decide`).** `halts_needs_short_end`: if the machine halts from blank tape, then at
some step from 300,000 on the shield has run out. That means:

- the head is at most 84 cells from the blank tape on the left;
- none of the listed regular stretches of 24 cells (period 8) lies between;
- the situation is none of 5,105 listed turns. In each of these, 24 cells of period 8 lie close behind on the right
  (`turns_shielded`).

The proof is a closed set of 142,035 situations given by two automata (2,788 and 866 states), with exits. It is written by

    python3 tools/py/shield_exit.py 1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF L 8 8 5 24 16 140 3e5 1.35e6 holdouts/1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF/lean

**Independent count.** `../1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF/c/shield_count.cpp` runs the machine directly and looks up every situation near the left end without a block. In the
first 2.2·10^10 steps there are 17,692,233 of them from step 3·10^5 on, and all are listed turns. So the run has never come to
an exit. With only the first 200 turns listed the count reports unlisted ones, as it should.

**What is missing.** A proof that a new block never starts while the last ones are still short. The shortest gap so far is 100 visits. The
visits between two replacements are set by the irregular stretch on the right, for which no rule is known. If the gaps keep
growing on the whole, as they do so far, the machine never halts. That is an expectation, not a result.

## The left end, proved for every block length (27 December 2026)

**The tape as runs and letters (`lean/LeftEnd.lean`, kernel).** Left of the head the tape is made of runs of 1s between single 0s, right of
it of the letters `a = 01` and `b = 10`. On such a tape a trip of the head is a small automaton:

- a trip to the right has seven states and reads one letter at a time (`right_letter`, `right_word` for any word of letters). It turns at an `a` in
  state F4 or F6 (`turn_F4`, `turn_F6`);
- a trip to the left has four states, A, B, D and D3, and reads one run at a time; only the length of the run counts (`left_*`). After an odd run A stays
  A, after an even one it becomes D; B becomes D or A; from D the runs 1, 2, 3 lead to B, A, D3 and a run of 4 or more turns the trip; from
  D3 the runs 2 and 3 lead to A and D3, all others turn it. `00` halts the machine in D and D3.

**What an arrival at the left end does.** The block is `(10110101)^n 101101` with blank tape on its left. For **every n** and every tape on the right:

| arrival in | the block afterwards | steps | theorem |
|---|---|---|---|
| D | the same | 112n + 136 | `visit_D` |
| B (n + 1 words) | the same with n words | 112n + 172 | `visit_B`, `visit_B_succ` |
| D3 | turned at its last word, the others untouched | 28 | `visit_D3` |
| A (n + 1 words) | replaced: every `10110101` becomes a rotation of `11111110` | 34n + 113 | `visit_A` |

None of them halts (`left_end_safe`), not even at n = 0. So the block is not worn down by arrivals in D, and a replacement is exactly one arrival in A.
In the run (`../1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF/c/arrivals.c`, 3·10^9 steps, blocks of 2 words or more) 19,374 arrivals are in D, 9 in A and none in B or D3. The blocks replaced had
7, 26, 83, 192, 441, 1,322, 365, 4,227 and 45 words.

**After a replacement (`../1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF/c/after_replacement.cpp`; experiments, not proved).** The machine was started right after a replacement of 14 to 21
words with a random field of letters behind the old block. In 4,000,000 fields without a period, a new block of 6 words
stood at the left end after 9 visits in all but 16 cases; 12 of those took 18, and in 4 the head ran off the end of the field. None halted.
The old block seems to hide nearly everything about the field from the new one.

**But there is no safety for every field.** This tape halts after 13,574 steps, started in state A on the last 0 before the bracket: `1011111110 0 (01100101)^13 01101001011001101001 (10)^39`.
It is the form that a replacement leaves, with a periodic field of a special kind behind the old block. Such fields are rare: with a share of a quarter of periodic
fields and 12 to 19 old words, 1 of 300,000 halted. About 2 fields in a hundred take 18 to 35 visits; about 1 in a hundred lets the head run off its end.
So a proof that the machine never halts has to say something about the field too: that it is never of this kind when a block is replaced.
If replacements go on for ever and the field behaves like a random one, each of them is another small chance to halt.

## The whole machine on two lists (27 December 2026)

**`lean/ListMachine.lean` (kernel).** The rules of the trips and of both ends of the tape, put together into one map `next` on two lists: on the left the
lengths of the runs of 1s, on the right the letters `a = 01` and `b = 10`, both with the nearest first and blank tape behind.

- `next_steps`: every rule of the map is a run of the machine, for all lists.
- `halts_iff`: **the machine halts from blank tape if and only if the map comes to a trip to the left that has used up the whole left list and is in
  state D or D3.** The block at the left end needs no rule of its own; it is a part of the list.
- `threes`: in the whole run a run of three 1s is always followed by a run of 2, 5, 8, ... ones, so two runs of three are never neighbours.

`../1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF/c/two_lists.cpp` runs the map from blank tape: 1.29·10^10 rules, 2.07·10^11 steps, no halt. Arrivals at the left end: 171,477 in A, 13 in B,
none in D or D3. After more than 300 million steps its step count and tape were the same as in a direct run.

**A way never to halt.** In this machine a trip to the right that reaches the blank right end in state E never comes back: it writes 1s for ever (`next`, state E on the
empty list). That would settle the machine. It has not happened: the 114 arrivals at the right end in this run were in A, B, F5 and F6.

**Do the repeats of `1001` stay short?** The known halting field above has a different repeat, `(10)^39`; the field of the sister machine has 26 copies of `1001`. A repeat of `1001` is a stretch of alternating letters.

- One trip cannot write a long one: a trip to the left writes alternating letters only while it reads runs of three, and by `threes` these are never neighbours.
- Several trips can. `repeats_grow` (kernel): there are two lists that obey the law of `threes` and have no two different letters side by side, and from them the
  map makes 14 alternating letters in 199 rules. So the rules and this law alone do not keep the repeats short. Whether the run from blank tape can meet such lists is not known.
- In the run the longest stretch grows slowly. In 2.07·10^11 steps it reached 14 letters (first at step 2.2·10^10). Stretches were written up to 4, 6, 8, 10 and 12 letters 903,898, 46,634, 2,176, 129 and
  10 times: each further letter makes them several times rarer, with no cut-off in sight. That is what a random field would do, and then the longest one grows like the logarithm of the
  time (an expectation, not a result).

So "the repeats stay below a fixed length" is probably false, and a proof that the machine never halts needs something else about the moment of a replacement.

## A halt needs the right end (27 December 2026)

**`lean/Safe.lean` (kernel).** In the map on two lists there is a set of *safe* situations that no rule leaves, **whatever the letters on the right are**, as long as the
head does not stand at the blank right end (`next_safe`). None of them is a halt. Whether a situation is safe depends only on the state, the parity of the ones behind the head and
a class of the left list.

- **The class `z`** is settled at the far left end of the list: an odd number of runs of a single 1, then a run of two or more. Nothing put on top changes it (`cls_append`), and
  with it every situation is safe, also at the right end (`right_end_z`).
- `halts_needs`: **if the machine halts from blank tape, then at some moment the head stands at the blank right end and the left list is not of class `z`.**

So from a safe situation a field of letters alone never halts the machine, however special it is. The halting tapes found after a replacement (above) halt only because the head runs past the end of their
field to the blank right end while the block at the left end is being rebuilt.

**In the run (`../1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF/c/two_lists.cpp`; computed).** In 1.44·10^10 rules (2.30·10^11 steps) the head came to the right end 114 times, each time with a list of class `z`.

**What is missing.** The class is lost for a short time while the left end is being rebuilt. A halt would need the head to run from there through the whole field to the right end before the
class is back. That has not happened since the first steps. A proof would have to show that a trip turns
before the end of a long field, and that again depends on the letters of the field.

**A way never to halt (`lean/RightEnd.lean`, kernel).** A trip to the right that reaches the blank right end in state E goes on to the right for ever (`never_back`). One such
arrival in the run from blank tape would prove that this machine never halts (`not_halts_of_E`). `E_happens`: it does happen after a turn at the right end if the next runs of 1s are
2, 6, 6, 2, 7, 2, 7, with anything behind them. In 114 arrivals of the real run the state was never E. In random fields it was about 1 arrival in 25,000
(an experiment), so it may take very long to come. The other machine has no such way out.

## A halt needs two bad arrivals at the right end (27 December 2026)

**`lean/Block.lean` (kernel).** The **block** is there if the tape begins at the far left end with the runs of 1s 1, 2, 1, 2. Take any configuration with the block, with anything between it and
the head, any state and any letters on the right. The head then runs on until it comes to the blank right end, and at that moment the left list is of class `z`, so nothing bad has
happened (`ok_of_block`, `next_ok`, `z_of_ok`). This is true for **every** field on the right, although the block may be used up, replaced and built again on the way. If the block is there at the
right end, the argument starts afresh. So:

`halts_needs_two`: **if the machine halts from blank tape, then after every moment with the block there is an arrival at the right end without the block, and later another one
on a list not of class `z`.** An arrival with the block there does no harm.

The proof is a closed set of configurations that looks at a class of the left list, the state, the number of 1s behind the head (up to 5, then its parity) and the next four letters. With three
letters no such set was found.

**In the run (`../1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF/c/two_lists.cpp`; computed).** In 1.51·10^10 rules (2.41·10^11 steps) there were 114 arrivals at the right end. Only 1 arrival came without the block, the last at step 135.
After a replacement the block was back after at most two more arrivals at the left end; the block was missing in 0.023 percent of the rules, never for more than 125,000 in a row.

**What is missing.** A proof that the head does not come to the right end, twice, during these short times. The known halting tapes do exactly that: their field is so regular that the head runs through
it while the block is missing. How likely that is, see the next section.

## What breaks the block (27 December 2026)

**`block_keeps` (`lean/Block.lean`, kernel).** A trip to the left that comes to the block 1, 2, 1, (2, 2, 1)^n in state B, D or D3 cannot break it, for every n of at least 1 and every field on the right: until the head has been at the right end,
the runs 1, 2, 1, 2 are there whenever the list has four runs or more. So the block breaks only if a trip comes to it in state A.

**In the run (`../1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF/c/two_lists.cpp`; computed).** The block does break again and again. It broke only on the first visit to the left end after an arrival at the right end. After such a visit the
right side begins with the image of the old block, a pattern of period 4, and only what lies behind it is irregular. After a long block that is short: 121, 121, 220, 332, 140, 114, 143 and 92 (breaks at steps 1.6·10^5 to 1.5·10^11).
Between these there are breaks soon after another one; then the letters behind the image are many, with long regular stretches.
While the block is missing the head crosses the image and usually goes only a few letters further. So it is this short stretch that keeps it from the right end, not the length of the tape.
An earlier version of this page expected bad arrivals to become less and less likely because the tape grows. That was wrong.

**What to expect if these letters behave like random ones (an estimate, not a result).** `after_break.cpp` starts at a break with random letters behind the image of the old block:

| random letters | head at the right end while the block is missing | halts | runs to the right for ever | block back |
|---|---|---|---|---|
| 70 | 6.2 in 100 | 3 in 100,000 | 1 in 100 | nearly all others |
| 100 | 1.9 in 100 | 3 in a million | 3 in 1,000 | nearly all others |
| 120 | 0.9 in 100 | 0 of a million | 1.5 in 1,000 | nearly all others |
| 200 | 0.04 in 100 | 0 of a million | 8 in 100,000 | nearly all others |

So the block will probably be missing again at the right end one day. But the head is then about 1,000 times more likely to run to the right for ever (`lean/RightEnd.lean`) than to halt. If the number of
letters does not grow, this machine should at some time run away for ever, and the chance that it ever halts is about 1 in 1,000.

## The irregular zone is a front of fixed size (28 December 2026)

Measured on runs, not proved. Read the letters `a = 01`, `b = 10` at each visit to the left end (`c/zones.cpp` in the folder of the other machine). The tape is then

`a (abbb)^N · zone · (word of 32 letters)^M · old irregular piece`,

- The first part has period 4 and is the block at the left end.
- **The zone** has irregular letters. It stays short while the tape grows:

| steps | visits | letters on the tape | mean length of the zone | longest |
|---|---|---|---|---|
| 8·10^8 | 10,915 | 11,183 | 132 | 174 |
| 2·10^9 | 15,540 | 15,808 | 122 | 177 |
| 6·10^9 | 29,230 | 29,551 | 144 | 203 |
| 2·10^10 | 57,609 | 57,964 | 135 | 276 |
| 7·10^10 | 90,687 | 91,042 | 150 | 212 |

- It moves to the right at a fixed speed, 96 letters in 160 visits. In front of it is a regular pattern, the image of an old block, and behind it the zone leaves the block of period 4. When the regular pattern is used up, the zone
  meets the old irregular piece, a trip comes to the right end, and the block breaks. This is the "collapse" of the zone seen above, and it explains the fixed ratio.
- A greedy copy count (LZ77) of the whole tape stays near 40 phrases from 10^6 to 6·10^10 steps. So the tape carries only about as much information as the zone and the old piece.

**What this gives.** `c/zones.cpp` keeps the regular parts as powers and crosses each in one move. Its cost per visit does not grow, so 10^13 steps take a few seconds. It gives the same tapes and step counts as `c/two_lists.cpp` at
visits 777, 5,000, 20,000 and 40,000. In 5.6·10^13 steps no trip came to the right end in state E, and none came there while the block was missing.

**What it does not give.** The zone itself does not repeat. In 28,000 visits no window of 80 letters behind the block came back, except right after a break, when the run repeats an earlier start for 100 to 1,700 visits. Remembering what a
window of the zone does saves only a constant factor: with 48 letters, 84 of 100 entries from below were new. So the run cannot be jumped over from break to break.

**What to expect (an estimate).** The size of the zone does not grow, so the letters that keep the head from the right end after a break stay few. At a chance of about 3 in 1,000 per break (100 random letters) the
machine should run away for ever after some hundred breaks. The tape grows about 2.7 times from one collapse to the next, so that would be far beyond 10^100 steps.

## No halt in the first 10^18 steps, proved in Lean (27 December 2026)

`far_no_halt` (`lean/FarLong.lean`, `native_decide`; `lean/check_far.sh`, about half an hour, not part of `check.sh`). The run reads blocks of 8 cells, takes the block
behind the head along, and crosses a whole run of equal blocks in one move (`tools/lean/TM/CarryRun.lean`, for any machine). Taking a block along is what makes it fast here:
the head steps back up to 9 cells on its way, and without that block it would turn at every edge. All moves come from one table of about 50 situations with
256 blocks each, and Lean checks every entry. It does not go through the two lists of `lean/ListMachine.lean`, which take one rule for every run or letter.
The exact C run above goes about as far (1.04·10^18 steps) but is not proved.
