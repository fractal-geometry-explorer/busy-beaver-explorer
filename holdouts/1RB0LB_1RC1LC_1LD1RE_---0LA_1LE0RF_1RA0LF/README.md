# 1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF

bbchallenge id 111009.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LB |
| B | 1RC | 1LC |
| C | 1LD | 1RE |
| D | --- | 0LA |
| E | 1LE | 0RF |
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
[A halt needs two bad arrivals at the right end](#a-halt-needs-two-bad-arrivals-at-the-right-end-27-december-2026).

## First look

Growth class **fixed/sqrt** (left: sqrt, exponent 0.519; right: fixed,
exponent 0.037). After 1,000,000,000 steps: 19,947 cells visited (14,708 left of the
start, 1,070 right), 10,929 ones.

- left, step 972,080,027: `B>0 0^2 1 0 1 0 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 `
- left, step 987,886,051: `B>0 0^2 1 0 1 0 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1^2 0 1 0 1 `

## Family screen (F09, 13 November 2026)

The 22 machines of family F09 were screened in one way, to decide which family each belongs to. `holdouts/1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---/screen/screen.py`
runs the machine from blank tape for 2·10^10 steps and, at the first new leftmost and rightmost cell after each
threshold 10^6·4^k, compresses the tape twice: repeats of a word of at most 40 cells (level 1), then repeats of
groups of such tokens (level 2). A bounded description keeps the number of level-2 tokens bounded while the tape
grows. The long runs use the macro simulator `holdouts/1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA/c/msim.c`, sampled at one record per leading digit of the step count.
Everything in this section is observed in one run; none of it is proved.

| record | step | visited cells | cells in no repeat | repeats | level-2 tokens | largest repeat / tape |
|---|---|---|---|---|---|---|
| left | 256,392,705 | 11,364 | 955 | 133 | 466 | 0.40 |
| right | 1,002,910,013 | 19,970 | 229 | 58 | 210 | 0.96 |
| left | 1,024,171,037 | 20,208 | 283 | 35 | 138 | 0.96 |
| right | 1,033,700,217 | 20,278 | 221 | 52 | 223 | 0.97 |
| left | 4,096,535,933 | 41,868 | 2,417 | 302 | 1,119 | 0.86 |
| right | 6,122,920,685 | 48,724 | 290 | 75 | 294 | 0.98 |
| left | 16,384,435,612 | 85,732 | 7,101 | 918 | 3,202 | 0.74 |

**Proposed family: F11, defect gases and irregular zones** (a growing block (01101010)^n and behind it a zone without period, written in the pairs 01 and 10, that grows).

At the left-end records the tape is `0^3 101 (01101010)^n` followed by a zone that is a sequence of the pairs `01` and `10` without a period. The block grows (n = 2,438 at 10^9 steps, 7,909 at 1.6·10^10), and so does the zone: 466, 138, 1,119 and 3,202 level-2 tokens at the left-end records at 2.6·10^8, 10^9, 4.1·10^9 and 1.6·10^10 steps (955, 283, 2,417 and 7,101 cells outside every repeat). In the macro simulator (blocks of 8 cells) the tape has up to 25,746 runs by 10^13 steps.

The zone is not bounded and has no block structure of its own, so this is not a bounded engine (F01) and not a list of counters (F06). It belongs with the irregular zones of F11. The sister machine 1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF differs in one transition (E on 0) and its zone stayed small on the same screen; the two runs are different and nothing is claimed about one from the other.

Next step: Read the zone as a binary word (`01` and `10` as two letters) and look for the rule that rewrites it once per round; a cellular-automaton rule is the first thing to test.

## Pages

- [`pages/holdouts/1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF/explainer.html`](../../pages/holdouts/1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF/explainer.html)
- [`pages/holdouts/1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF/proof-status.html`](../../pages/holdouts/1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF/lean/check.sh
```

## Counters-a pass (4 December 2026)

DeepMind's `HasStackReduction` file for this machine (cryptids PR 58, `StackReduction/M_1RB0LB_1RC1LC_1LD1RE_HHH0LA_1LE0RF_1RA0LF.lean`) proves that the run stays in a family of configurations written as two stacks of block lengths, with modes AB, AR, BB, BR, CB, ER (single-0 separators) and an inner `MItem` list (runs of 1s and lone 0s) read by a 2-state DFA; the halt is the D-left mode reaching an empty left stack; it proves closure only (each configuration of the family reaches another one or the halt), and its rules move one block at a time, so as a simulator it is the machine itself at block level. The exact run below uses the block macro simulator `c/msim_ca.c` of `holdouts/1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF` (a copy of `holdouts/1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA/c/msim.c` with a settable run capacity and a quiet output), validated against `tools/c/tmrun.c` by `py/check_msim_ca.py check 1e10` (same state, head and tape after about 10^10 steps).

- **No halt in 3,434,445,568,348,294,412 steps** (3.43·10^18; trusted): `python3 py/check_msim_ca.py deep 1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF 1e22 33554432`
  stopped by a 24-minute limit; the tape then holds 24.5 million runs of 8-cell blocks.
- **Zone collapses (heuristic, new).** The irregular zone behind `(10101001)^n` grows with the tape and then collapses to
  a few hundred blocks. Collapses come at left widths of about 14,000, 34,000, 82,000, 200,000, 484,000, 1,162,000,
  2,788,000, 6,696,000, 16,070,000, 38,570,000 and 92,572,000 blocks (steps 3.3·10^10 … 1.5·10^18); the ratios settle at
  **2.400**. At the collapses n = 484,283, 1,162,624, 2,790,170, 6,696,526; the zones after collapses k and k+2 share
  their first 10-12 blocks and then differ, so this is not a translated cycle of the whole tape. Next step: the rule for
  one collapse-to-collapse round (H1 if it can feed D a 0; N1 if the round is affine in n).

## Where it can halt (24 December 2026)

`lean/Untouched.lean` (kernel, written by `tools/haltside/lean_cert.py`): `halt_untouched`, if the run from blank tape halts, the
head is then on a cell it has never visited, with untouched tape all the way to the left. How often the head reaches that end is in
[HALT_SIDE.md](../HALT_SIDE.md).

## What a halt needs (25 December 2026)

The machine and its sister `1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF` were decoded together. Both stay open.

**One trip of the head (`py/trips.py`; computed, not in Lean).** Call a trip the way of the head from a turning place near one end of
the tape to the next turning place, with steps back of at most 9 cells. What a trip writes is an exact finite transducer. It is closed under
both values of every next cell, so it holds on every tape the run can meet and is not read off a sample: 49 fronts for trips right
(20 states when minimal) and 24 for trips left (20 when minimal). The head halts only if it reads `00` on a trip left. Trips right
never leave `00` behind. So a halt is possible only at the blank left end, when the head arrives there in the wrong state. This agrees with
`halt_untouched` above.

**The block is a shield (observed).** A regular block `(10110101)^n` lies at the left end. A trip left either turns within a few cells of
the right edge of the block, or runs through the block and arrives in the good state. A trip of one kind leaves the block as it is. A trip of
the other kind turns the whole block into `(11111110)^n`, and a new block of `10110101` starts in front of it. This happened at steps
626,709; 2,083,976; 6,979,601; 27,379,324; 172,182,467; 1,052,044,836; 1,073,590,933 and 6,123,066,282 within the first 3·10^10 steps (`c/births.c`), with
171, 346, 815, 2,320, 5,778, 78 and 13,952 visits to the left end between them. From the first of these steps on, the first 40 cells of the tape take only
seven values, and all 8 replacements go through them in the same order:

  1. `1011111110110111111101111111011111110111`
  2. `1011010110110101101111011010110111111011`
  3. `1011010110110101101111111110110111111011`
  4. `1011010110110101101101011011010110101101`
  5. `1011010110110101101101011011010110110111`
  6. `1011010110110101101101011011010110111111`
  7. `1011010110110101101101011011010110110101`

While the new block is short, there are entries from the right that would halt on it, but the old block keeps them out.

**Lean (`lean/Shield.lean`, `lean/ShieldProof.lean`; `native_decide`).** `halts_needs_short_end`: if the machine halts from blank tape, then at
some step from 1,300,000 on the shield has run out. That means:

- the head is at most 88 cells from the blank tape on the left;
- none of the listed regular stretches of 24 cells (period 8) lies between;
- the situation is none of 4,635 listed turns. In each of these, 24 cells of period 8 lie close behind on the right
  (`turns_shielded`).

The proof is a closed set of 105,218 situations given by two automata (2,513 and 848 states), with exits. It is written by

    python3 tools/py/shield_exit.py 1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF L 8 8 4 24 16 100 1.3e6 2.6e6 holdouts/1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF/lean

**Independent count.** `c/shield_count.cpp` runs the machine directly and looks up every situation near the left end without a block. In the
first 2.2·10^10 steps there are 16,346,742 of them from step 1.3·10^6 on, and all are listed turns. So the run has never come to
an exit. With only the first 200 turns listed the count reports unlisted ones, as it should.

**What is missing.** A proof that a new block never starts while the last ones are still short. The shortest gap so far is 78 visits. The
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
| D | the same | 112n + 142 | `visit_D` |
| B (n + 1 words) | the same with n words | 112n + 178 | `visit_B`, `visit_B_succ` |
| D3 | turned at its last word, the others untouched | 28 | `visit_D3` |
| A (n + 1 words) | replaced: every `10110101` becomes a rotation of `11111110` | 40n + 131 | `visit_A` |

None of them halts (`left_end_safe`), not even at n = 0. So the block is not worn down by arrivals in D, and a replacement is exactly one arrival in A.
In the run (`c/arrivals.c`, 3·10^9 steps, blocks of 2 words or more) 17,764 arrivals are in D, 12 in A and none in B or D3. The blocks replaced had
2, 4, 2, 2, 3, 50, 77, 152, 353, 998, 2,480 and 38 words.

**After a replacement (`c/after_replacement.cpp`; experiments, not proved).** The machine was started right after a replacement of 14 to 21
words with a random field of letters behind the old block. In 8,000,000 fields without a period, a new block of 6 words
stood at the left end after 7 visits in all but 25 cases; those took 18 or 20. None halted.
The old block seems to hide nearly everything about the field from the new one.

**But there is no safety for every field.** This tape halts after 53,171 steps, started in state A on the last 0 before the bracket: `1011111110 0 (01100101)^12 (1001)^26 10`.
It is the form that a replacement leaves, with a periodic field of a special kind behind the old block. Such fields are rare: with a share of a quarter of periodic
fields and 12 to 19 old words, none of 750,000 halted (one of 8,000 in an earlier run did). About 2 of these fields in a hundred take 9 to 38 visits, and about 1 in 200 is not decided within 600,000 steps.
So a proof that the machine never halts has to say something about the field too: that it is never of this kind when a block is replaced.
If replacements go on for ever and the field behaves like a random one, each of them is another small chance to halt.

## The whole machine on two lists (27 December 2026)

**`lean/ListMachine.lean` (kernel).** The rules of the trips and of both ends of the tape, put together into one map `next` on two lists: on the left the
lengths of the runs of 1s, on the right the letters `a = 01` and `b = 10`, both with the nearest first and blank tape behind.

- `next_steps`: every rule of the map is a run of the machine, for all lists.
- `halts_iff`: **the machine halts from blank tape if and only if the map comes to a trip to the left that has used up the whole left list and is in
  state D or D3.** The block at the left end needs no rule of its own; it is a part of the list.
- `threes`: in the whole run a run of three 1s is always followed by a run of 2, 5, 8, ... ones, so two runs of three are never neighbours.

`c/two_lists.cpp` runs the map from blank tape: 1.30·10^10 rules, 2.08·10^11 steps, no halt. Arrivals at the left end: 139,120 in A, 16 in B,
none in D or D3. After more than 300 million steps its step count and tape were the same as in a direct run.

**Do the repeats of `1001` stay short?** The known halting field above has 26 copies of `1001`, which is 52 alternating letters. A repeat of `1001` is a stretch of alternating letters.

- One trip cannot write a long one: a trip to the left writes alternating letters only while it reads runs of three, and by `threes` these are never neighbours.
- Several trips can. `repeats_grow` (kernel): there are two lists that obey the law of `threes` and have no two different letters side by side, and from them the
  map makes 12 alternating letters in 351 rules. So the rules and this law alone do not keep the repeats short. Whether the run from blank tape can meet such lists is not known.
- In the run the longest stretch grows slowly. In 2.08·10^11 steps it reached 13 letters (first at step 6.2·10^7). Stretches were written up to 4, 6, 8, 10 and 12 letters 1,325,080, 89,294, 586, 53 and
  6 times: each further letter makes them several times rarer, with no cut-off in sight. That is what a random field would do, and then the longest one grows like the logarithm of the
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

**In the run (`c/two_lists.cpp`; computed).** In 1.41·10^10 rules (2.25·10^11 steps) the head came to the right end 343 times, each time with a list of class `z`.

**What is missing.** The class is lost for a short time while the left end is being rebuilt. A halt would need the head to run from there through the whole field to the right end before the
class is back. That has not happened since the first steps. A proof would have to show that a trip turns
before the end of a long field, and that again depends on the letters of the field.

## A halt needs two bad arrivals at the right end (27 December 2026)

**`lean/Block.lean` (kernel).** The **block** is there if the tape begins at the far left end with the runs of 1s 1, 2, 1, 2. Take any configuration with the block, with anything between it and
the head, any state and any letters on the right. The head then runs on until it comes to the blank right end, and at that moment the left list is of class `z`, so nothing bad has
happened (`ok_of_block`, `next_ok`, `z_of_ok`). This is true for **every** field on the right, although the block may be used up, replaced and built again on the way. If the block is there at the
right end, the argument starts afresh. So:

`halts_needs_two`: **if the machine halts from blank tape, then after every moment with the block there is an arrival at the right end without the block, and later another one
on a list not of class `z`.** An arrival with the block there does no harm.

The proof is a closed set of configurations that looks at a class of the left list, the state, the number of 1s behind the head (up to 5, then its parity) and the next four letters. With three
letters no such set was found.

**In the run (`c/two_lists.cpp`; computed).** In 1.47·10^10 rules (2.33·10^11 steps) there were 343 arrivals at the right end. Only 13 arrivals came without the block, the last at step 14,912.
After a replacement the block was back after at most two more arrivals at the left end; the block was missing in 0.024 percent of the rules, never for more than 160,000 in a row.

**What is missing.** A proof that the head does not come to the right end, twice, during these short times. The known halting tapes do exactly that: their field is so regular that the head runs through
it while the block is missing. How likely that is, see the next section.

## What breaks the block (27 December 2026)

**`block_keeps` (`lean/Block.lean`, kernel).** A trip to the left that comes to the block 1, 2, 1, (2, 2, 1)^n in state B, D or D3 cannot break it, for every n of at least 1 and every field on the right: until the head has been at the right end,
the runs 1, 2, 1, 2 are there whenever the list has four runs or more. So the block breaks only if a trip comes to it in state A.

**In the run (`c/two_lists.cpp`; computed).** The block does break again and again. It broke only on the first visit to the left end after an arrival at the right end. After such a visit the
right side begins with the image of the old block, a pattern of period 4, and only what lies behind it is irregular. After a long block that is short: 298, 550, 575, 359, 354, 473 and 415 (breaks at steps 2.1·10^6 to 3.6·10^10).
Between these there are breaks soon after another one; then the letters behind the image are many, with long regular stretches.
While the block is missing the head crosses the image and usually goes only a few letters further. So it is this short stretch that keeps it from the right end, not the length of the tape.
An earlier version of this page expected bad arrivals to become less and less likely because the tape grows. That was wrong.

**What to expect if these letters behave like random ones (an estimate, not a result).** `after_break.cpp` starts at a break with random letters behind the image of the old block:

| random letters | head at the right end while the block is missing | halts | block back |
|---|---|---|---|
| 70 | 6.1 in 100 | 5 in 100,000 | nearly all others |
| 100 | 2.1 in 100 | 1 in 100,000 | nearly all others |
| 120 | 1.1 in 100 | about 1 in a million | nearly all others |
| 200 | 0.09 in 100 | 0 of a million | all |

At the 300 to 600 letters of the real run a halt has, by extrapolation, a chance of about one in a billion or less at each break. But the number of letters does not clearly grow, and breaks go on, one or two for every tenfold
number of steps. If it stays so for ever, the chances do not add up to a small number, and a halt would come some time, after a number of steps that itself has hundreds of millions of digits or more. A proof that
the machine never halts would have to show that the letters behind the image never fit.

## The irregular zone is a front of fixed size (28 December 2026)

Measured on runs, not proved. At each visit to the left end the tape in letters `a = 01`, `b = 10` begins with the block of period 4. Behind it stands a zone of irregular letters that stays short while the tape grows: its mean length is
221 letters at 4·10^8 steps and 185 at 6.6·10^10, when the tape has 87,767 letters. The zone moves to the right and eats the pattern that an older time left there. The other machine does the same, and its page has the
[table](../1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF/README.md#the-irregular-zone-is-a-front-of-fixed-size-28-december-2026).

The difference is what the zone leaves in front of later ones. Here it is not one repeated word: the greedy copy count (LZ77) of the tape swings between 43 and 607 phrases, and is small after each collapse. (In the other machine it stays near 40.)

`c/zones.cpp` keeps repeated words as powers and crosses each in one move. It gives the same tapes and step counts as `c/two_lists.cpp` at visits 777, 5,000, 20,000 and 40,000. In 4.7·10^13 steps there was no halt, and no trip came to the
right end while the block was missing. The zone does not repeat, so the run cannot be jumped over from break to break.

## No halt in the first 10^18 steps, proved in Lean (27 December 2026)

`far_no_halt` (`lean/FarLong.lean`, `native_decide`; `lean/check_far.sh`, about half an hour, not part of `check.sh`). The run reads blocks of 8 cells, takes the block
behind the head along, and crosses a whole run of equal blocks in one move (`tools/lean/TM/CarryRun.lean`, for any machine). Taking a block along is what makes it fast here:
the head steps back up to 9 cells on its way, and without that block it would turn at every edge. All moves come from one table of about 50 situations with
256 blocks each, and Lean checks every entry. It does not go through the two lists of `lean/ListMachine.lean`, which take one rule for every run or letter.
The exact C run above goes a little further (3.43·10^18 steps) but is not proved.
