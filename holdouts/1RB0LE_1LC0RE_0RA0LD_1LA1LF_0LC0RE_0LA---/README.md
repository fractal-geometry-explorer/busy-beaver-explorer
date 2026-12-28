# 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LA---

bbchallenge id 2327. One of the six-state holdouts whose halting from blank tape is open. Its run looks chaotic on a tape that grows roughly logarithmically.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LE |
| B | 1LC | 0RE |
| C | 0RA | 0LD |
| D | 1LA | 1LF |
| E | 0LC | 0RE |
| F | 0LA | --- |

## The stage law and the one-lemma reduction (9 December 2026)

**Lean (kernel).** `lean/StageReduction.lean`, `not_halts_of_stage_changes`: if the run from blank tape reaches an
*event* of the stage layout (`Ev`: state A on the event cell, a 0 and base-3 left words `us` on its left,
`0 [Z] (11 [Q] 01 [P] 10)* 11 [Q] 01 [R]` on its right, any tapes beyond), and from every event of the run at which
the stage law is undefined (a *change of stage*: a carry leaves R or reaches the end of the left words) the run reaches
another event (`StageChanges`), then this machine never halts from blank tape. At every other event the law
`chain_event` gives the next event. The law: its existing `lean/Stage.lean` (a copy of the sibling's). The stage law of 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE--- holds for this table word for word: the transitions where they differ (F0) are not used inside an event.
The reduction is the one of the mirror relative 1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB--- (`lean/StageReduction.lean` there), without the mirror.

What `StageChanges` asks is that the run keeps coming back to events. Evidence: 458 stages, about 10^322 events, followed by the stage law with no halt (`py/stagerun.py` of the 0LB folder, see above).

## Status

Open. Proved in Lean (kernel): the halting configurations and the first 10,000 steps (`lean/Blank.lean`, 10^7 with
`native_decide`), the laws of the outer parts of the tape for every size (`lean/Counter.lean`, `lean/Stream.lean`),
and (December 2026) the stage law of the whole tape, which is what the "middle" is (`lean/Stage.lean`,
`chain_event`, ported from 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---, below). Trusted: with that law the run was followed through 458 stages,
about 10^322 events (so at least that many steps), with no halt (before: 10^11 steps of C).
- Lean (kernel): `StageReduction.lean`, `not_halts_of_stage_changes`: never halts if every change of stage returns to the stage layout (`StageChanges`); the stage law `chain_event` in `Stage.lean`.

## What it does

The same cascade of counters as its close relative 1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE--- (they differ in D1, E1
and F0). The crossing profile, the number of times the head moves from each cell to the next one (`c/cross.c`, 10^9
steps), splits the tape (cells -154 to 37) into three parts:

| cells at 10^9 steps | crossings | part |
|---|---|---|
| -154 to about -110 | ×3 every 3 cells (1, 12, 119, 1,068, 9,617, 86,553, 778,985, 7,010,861, …) | **N**, a base-3 counter, about 14 digits |
| -110 to -60 | up to 28 million, no simple pattern | the **middle**, not decoded |
| -60 to -26 | ×1/2 every 4 cells (495,734 at -58, 262,373 at -54 … 2,774 at -26) | binary counters with 4-cell digits |
| -26 to 37 | a few hundred, falling to 1 | runs of `10` growing at rare right-end events |

**The left counter N (proved).** Read the cells left of N's low end three at a time, from the head outward:
`010` = 0, `110` = 1, `100` = 2; blank beyond. A visit of the head in state A adds one: trailing 2s become 0s, the
first other digit goes up by one, and the head comes back out in state B (no carry) or E (carry); a carry through
every digit turns blank cells into a new digit 2. `lean/Counter.lean` proves it for every number of digits
(`n_inc0`, `n_inc1`, `n_inc0_carry`, `n_inc1_carry`, `n_overflow`) from five token rows (`lean/VisitL.lean`).
In the run, the cells left of -100 are entered only in state A, and all 898,777 of those visits are these rows, from
step 533,028 until step 62,483,156 (`c/vislaws.c`); after that the middle reaches -100 and N's low end moves outward
while digits are added at the top. The wall of `101`s at the left end is made of N's top digits.

**The binary streams (proved).** `lean/Stream.lean` proves for this machine the stream laws of the F02 sibling
1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---: in tokens `z = 00`, `a = 10`, `c = 01`, a visit in state B to an a/z
stream is a binary increment (`vb_odd`, `vb_even`, `ve_odd`), a visit in state A to the counter M (digits `z c` = 0,
`c c` = 1) adds one and wraps (`m_inc`, `m_wrap`). From 26 token rows mined at cell -30 (`lean/VisitR.lean`).
This table differs from the F02 sibling 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LC--- only in F0; the 54 F02 event rules
hold for it too (`events.py` of the F02 folder proves them; not added here), but the F02 event shape never occurs in
this run (none in 10^8 steps): N and M are kept apart by the middle.

**The rare events.** F (whose 1 halts) is entered only from D reading 1 (`1LF`): 15 times in the first 10^8 steps,
22 by 10^11, always with a 0 to the left of D, so F reads 0 and goes on with `0LA`.

## The middle is the stage layout (December 2026)

The "undecoded middle" is the *stage* layout found for the sibling 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE--- after 10^128 events (see its README,
"The stage after 10^128 events" and "Why the gifts take these forms"): the event cell has moved into the chain, Z is
empty, on its left lie base-3 words (digits `100`/`110`/`010`, lowest next to the event cell) parted by `1010` (each
wrap sends 2 to the next word), and on its right the chain of binary words of the chain law (each wrap sends 3). This
machine differs from that sibling only in F0 (0LA here, 1LE there) and is in the stage layout early (by step 10^8, where the run below hands over to the law), which is why the
plain event shape never occurs here.

- **Lean (kernel).** `lean/Visit.lean`, `lean/Layers.lean`, `lean/Stage.lean`, `lean/Junction.lean` are that sibling's
  files with this machine's table: the chain law `layer_event`, the stage law `chain_event` (one event: the left words
  get one increment, the right side moves by `evNext`, for every Z, every list of left words and any tape beyond
  either chain), `chain_event_open` and the half-digit item `chain_event_junction`. Three rows of the sibling's
  `Visit.lean` pass through F reading 0 (`v_A_01_EcAfEaBa`, `v_B_11_EcAf`, `v_B_10_Bd`) and do not hold here; none of
  them is used by the other files, and everything else checks unchanged (`lean/check.sh`).
- **Trusted run.** `python3 holdouts/1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---/py/stagerun.py 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LA--- 100000000 1000`
  runs 10^8 steps cell by cell and then follows the stages with `stage_law.py` (the Lean functions ported to
  Python): every event run cell by cell is checked against the law, jumps use the law iterated, each jump is
  spot-checked by rebuilding random points and running 3 events cell by cell, and every change of stage is run cell
  by cell. Stopped by a 25-minute limit at stage 458: about 10^322 events (so at least that many steps), no halt;
  5,572 consecutive pairs of events run cell by cell follow the law and none fail it; 22,318 spot-check events, 0
  mismatches; 1,580 times a carry left a chain and the run came back to the same event cell.

What is trusted: that each tape read off the run is in the layout, the port of the Lean functions and the jump
arithmetic, and the changes of stage (run cell by cell; their law is only partly decoded, for the sibling, in its
`StageChange.lean`). A halt can only come at a change of stage.

## How far it was run

- Direct C simulation (`c/longrun.c`): 10^11 steps, no halt; at the end cells -202 to 47 (250 cells), 106 ones; F entered 22 times in all.
- Stage law (December 2026, see above): 458 stages, about 10^322 events, no halt.

## Open questions

- (Done: the middle is the stage layout.) The changes of stage in closed form, and whether a carry can reach the halting 1 at one.
- Write the rare D1 events as rules on the counters; can D ever read 1 with a 1 to its left?

## One round is one map on a word (25 December 2026)

`lean/Push.lean` proves a short form of the whole run (an instance of `tools/lean/TM/Push.lean`, which covers the 13 open
machines with the same six table entries up to names and mirror; kernel only). Between rounds the tape is a word y on
the left of the head, then the cells 0, 0, 1 going away from y with the head on the second in state A, and blank beyond. One round is

    y  ->  V(10 y)

where y is read away from the head and V is one visit: the head starts in state D on the 0 next to the word and comes
back out over that 0 in state E. The run gets there at step 8 with y = `1`. **The machine never halts if every
round's visit ends (`not_halts_of_rounds`), and halts if one of them halts (`halts_of_round`).** This replaces no open
question: whether the visits always end depends on what comes up from deep in the word.

`tools/py/bbtools/push.py` follows the rounds with many visits at once: 8,000 rounds, more than 10^4798 steps, no halt
(trusted; `python3 -m bbtools.push check` compares it with the plain machine).

## A halt needs a word that is not whole digits and separators (25 December 2026)

Call the word y of a round *clean* if it is made of the digits `010`, `110`, `100` (0, 1, 2) and the separator `1010`,
with blank tape behind. `lean/Front.lean` proves (kernel only; written by `tools/py/bbtools/front.py`, general part in
`tools/lean/TM/Front.lean`):

- **A round that starts from a clean word always ends** (`round_ends`).
- **If every round leaves a clean word, the machine never halts** (`not_halts_of_clean_rounds`).

A visit adds 1 to a digit, passes one visit on when 2 becomes 0, and two through a separator. The new `10` in front moves
through 0s and separators unchanged and is used up at the first other digit; that can leave a single cell out of step, and a
few more visits put it right again. So a halt needs two rare things: a round that ends before that is put right, and a later
front that runs into the place.

In 8,000 rounds from the start every word was clean (trusted, `bbtools.push run`). From round 7 on, up to round
1,500, more than nine visits still reach the place where the front stops (in round 1,500 more than 2^750), and cells stay out
of step only when few are left. What is open is
whether that holds for ever. It can fail only if the visits run out on the way in, so it depends on long runs of equal digits,
as in the change-of-era rules of this family; no proof of that is known.

### The rounds as arithmetic

`tools/lean/TM/FrontRun.lean` says what a round leaves, as a program on lists of digits and separators. It carries one
number, the visits still to be made to the rest of the word: a separator doubles it, a digit divides it by 3. The program
can stop only where the visits have run out: with none left, the front meets a digit 1, or an extra cell `0` a digit 0 or 1,
or an extra cell `1` a digit 1. In `lean/Front.lean`, kernel only:

- **If the program never stops, the machine never halts** (`not_halts_of_program`).
- **The machine is still running after 10^110 steps** (`runs_long`): the kernel runs the first 200 rounds of the program, and
  every visit takes at least one step.
- **The machine is still running after 10^4700 steps** (`runs_far`, `lean/Far.lean`, `native_decide`): 8,000 rounds of the same program in
  compiled code, which `tools/lean/TM/FrontFar.lean` proves equal to the one the kernel runs. `lean/check_big.sh`, about two minutes.

`python3 -m bbtools.tokens check` compares the program with the machine's visits on random words, stops included (trusted).
In rounds 101 to 600 at least 10^29 visits were left where the word was back in step (trusted, `bbtools.tokens run`; this is
the smallest value over the eleven tables). That is evidence, not a proof: nobody knows a bound for all rounds.

### Where the program can stop (26 December 2026)

`tools/lean/TM/FrontStop.lean` proves what a stop needs; `lean/Front.lean` has it for this table (kernel only):

- **If this machine halts, some round of the program stops** (`stop_of_halts`).
- **Only a short list of digit strings can stop it** (`stop_shape`). Take a block of digits, lowest first, with no separator behind
  it. The program stops in it only after some 0s, a middle piece, and then only 2s, at the next digit 0 or 1. The middle piece is
  nothing, or a digit 1, any 0s, and a digit 1. Every other digit puts the word back in step.
- **It also needs few visits** (`stop_few`): a block of d digits whose last digit is 2 stops the program only if fewer than
  3^(d - 2) visits arrive.

In the run the word always ends in 2, and more visits than that arrive. Checked for rounds 51 to 600 (trusted,
`python3 -m bbtools.tokens tail 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LA--- 600`): the front reached the last block in 338 rounds, each time with at least
1.458 times the visits a stop needs, and passed at most 9 of its digits (the block has 726 digits in round 600).

This is because a round almost repeats the count of the round before: the visits that a round adds to the last block are about
the visits that arrive there in the next round. A stop needs that count to fall by about a third from one round to the next. The
count changes only by rounding, by less than one visit at each digit in front of the block, so that needs several places where very
few visits were left. Such a place arises only when the front gets through almost a whole last block at once.

**What is open:** that at least 3^(d - 2) visits arrive at the last block in every round, and that none runs out before it. If that
holds, this machine never halts.

### Hostile digits in the last block do not stop it (27 December 2026)

All of this is trusted computation (`tools/py/bbtools/token_weights.py`), not a proof.

- **Weights.** Give the front of the word weight 1, multiply by 3 behind every digit and halve behind every separator. In rounds 100
  to 600 the weight of the word's end is never above 9.742: the last block stays short compared with the visits that arrive.
- **The last block's digits do not seem to matter.** Starting from words of the run, most rounds were preceded by overwriting the last
  block, all but its last 1 to 5 digits, with random strings of the kind that a stop needs. In 112,590 rounds nothing stopped.
- **The earlier blocks may matter.** With every block overwritten in the same way there was no stop in 53,490 rounds (but
  sibling machines did stop). The
  run never makes such words freely: its earlier blocks were left by the counts of the rounds before.

So the likely route to a proof compares each round with the round before it, place by place, and needs no statement about how the
digits of the last block are spread. A first attempt on `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---` (all pairs and triples of small counts
that consecutive rounds could bring to one place) did not work: the set reaches stops, by combinations not seen in
real runs. A proof has to remember more of the earlier rounds.

Reproduce: `cd tools/py && python3 -m bbtools.token_weights hostile 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LA--- 25` (also `inside`, `weights`).

<!-- sweeper end -->

### A halt needs a front that almost reaches the end of the word (27 December 2026)

**Proved in Lean (kernel only, `lean/End.lean`, from `tools/lean/TM/FrontEnd.lean`).** Call a round's *front* the part of it that
is out of step with the digits. `halt_near_end`: if this machine halts, then in some round `r` from 200 on the front comes to a
place with `g` tokens left, where 3^g < 250 (r + 1)^2. So it must get through the whole last block of digits but about
2 log_3 r + 5 of them.

This removes the first half of the open point above: visits cannot run low at the last block by a slow loss.

- Two estimates of the count of visits at each place, one from below and one from above, depend only on where the separators are.
  When a round is back in step, both have been multiplied by 36 on the rest of the word. So the errors of rounding do not add up.
- If the last block has been visited `A` times and `l` visits arrive there, a round turns `A / l` into about 1 + (A / l) / 36. It
  settles near 36/35. A block of `d` digits ending in 2 has `3^d` below about `6 A`, so `3^d / l` stays near 6 · 36/35 = 6.171 or
  below. A stop needs 9. Measured in rounds 81 to 800: at most 6.1710.
- Only the digits that the front takes from the last block add an error, and it is small while many visits are left there.

**What is open now:** that the front never gets that far. Computed, not proved: in rounds 200 to 1,500 the closest was round 200, with
226 of the 231 digits of the last block left, and a halt needs 14 or fewer. After 1,500 rounds the block has 1,866 digits. The front needs
the right digit at almost every place, so for random digits the chance is far below 10^-300 from there on. The digits come from
adding up the visits of all earlier rounds, and no proof is known that they never line up.

Reproduce: `cd tools/py && python3 -m bbtools.front_end near 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LA--- 1500` (seconds; also `weight`, `write`).

<!-- end sweeper end -->

### The low ends of the word (27 December 2026)

**Computed, not proved** (`tools/tail-check/`, with the method and all 11 machines). A front that gets all the way to the end of the word is not enough for a halt. An exhaustive check of the low ends of the word, with the digits
farther up left free, closes with 145,705 pieces and no stop, as long as the number of visits at every place of weight 39 or more is within
3% + 1 of its weight. In rounds 41 to 300 it was within 0.0001% + 1. So a halt needs rounding errors that add up far beyond that. That they never
do is open: it could happen if many fronts in a row got down to the same low level.

## Scripts

- `c/cross.c`, `c/longrun.c`, `c/d1ev.c`, `c/vislaws.c` (as in 1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---).
- `py/make_lean.py py/lean_config.json lean/` (from this folder) writes `lean/VisitL.lean`, `lean/VisitR.lean`,
  `lean/Counter.lean`, `lean/Stream.lean`; `py/rows.json` holds the rows.

## Earlier notes

- `bbtools.macro` with blocks of 3 / 6 cells needs one macro step per about 3 / 6-7 steps over 10^7 steps;
  `bbtools.cycles` (k = 4) finds no linear cycle in 10^7 steps; CTL windows up to 8 cells do not close (group scan).

## First look

Growth class **fixed/fixed** (left: fixed, exponent 0.057; right: fixed,
exponent 0.049). After 1,000,000,000 steps: 192 cells visited (154 left of the
start, 37 right), 83 ones.

## Pages

- [`pages/holdouts/1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LA---/explainer.html`](../../pages/holdouts/1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LA---/explainer.html)
- [`pages/holdouts/1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LA---/proof-status.html`](../../pages/holdouts/1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LA---/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LA---/lean/check.sh
```
## The return at a change of stage (24 December 2026)

At a change of stage the carry leaves R, the last word, and the head comes back in state C through every item.
`cwave` (`lean/CWaveLaw.lean`, kernel only) proves what this return leaves, for any number of items in the phases 1 and 3
(which increment of Q and of P in the last unit wraps the word) and every width with Q at least 2 and P at least 3 digits:
an item in phases (a, b) comes out with Q = a - 1 and P = b - 1, its `11` and `01` move two cells right in phase 1 and two
left in phase 3, and R gets the top digit 1. This is the law of `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---`.

**A phase 2 ends the return** (`chain_absorbs`, `lean/Absorb.lean`, kernel only). In phase 2 this machine reads a 0 in state
F, where the tables of the family differ. The return then goes no further left than the last item with a 2 among its
phases; that item and every item before it take the carry as in the chain law. So at a change of stage where the first
item has b = 2 (`change_absorbed`), or a later item has a phase 2 (`change_absorbed_event`), the event is an ordinary one: the
left words get one increment and the head is back on the event cell in A. In the second case the result is an event of the
layout again. The item that ended the return keeps a defect. `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---/py/absorb_port.py` writes the file, and its `check` finds no
mismatch in 1,500 random chains. Open: chains that already carry defects.

**Every change of stage on a wide chain reaches another event** (`stage_wide`, `lean/StageWide.lean`, kernel only), for
any number of items, any phases and any left words of digits and separators, with Q of the first item at least 3 digits wide and P at least 3
(Z empty). The one case left out is a first item with b = 2 and no phase 2 after it: there the head is back on the event cell, but the item has a defect. After the return the head works only on the left
words and on cells it wrote itself; `lean/Walk.lean` follows that as an automaton with 104 nodes that reads the left words
one unit at a time. `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---/py/wide_port.py` and `change_walk.py` write the files. `change_walk.py test`
finds no mismatch in 3,000 random left words. Open: narrower first items, Z not empty, left words with a junction cell, chains with
defects, and that the run only meets the covered shapes.

**Short and empty words** (`stage_narrow`, `lean/Narrow.lean`, kernel only). A change of stage with Z empty also reaches
another event when P is a word of ones of any length, or in phase b = 3 with at least 3 digits,
or empty at the end of the chain (an empty R) or before an item with a = 1. Q may have a single digit (two if b is 2 or 3);
Q of the first item leaves at least two zero digits. No item after the first may have a phase 2, and the first not b = 2. The proof only keeps what the rest of the
change needs: the return leaves the chain in A, and the first Q then begins with zero digits. Of the first 100 changes of stage in the real run after step 20,000,000, 38 have a covered shape; the wide theorems alone cover 2 (`stage_count.py`).
`1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---/py/narrow_port.py` writes the file, and its `check` finds an event after all of 1,500 random
covered chains. Open: an empty Q, an empty P before an item with a = 2 or 3, and chains with defects.

**A first word Z** (`stage_z`, `lean/StageZ.lean`, kernel only). The same holds when Z is not empty. At a change of stage Z is all
ones. The return passes each digit `1010`, leaves `1000` and is back on the event cell in A. The tape then begins in one of four
ways (`Fr`), and the automaton of `lean/Walk.lean` leads from each to the next event without a new node. Z may have any length, the
items are as above, and the first item needs no extra width. No item may have a phase 2.
In the changes of stage counted so far that end in a closed R, Z is always empty (`stage_count.py`), so this adds no real change here yet.
`narrow_port.py` writes the file, and its `check` finds an event after all of 1,500 random covered chains with 1 to 5 digits in Z.
Open: an empty Q, an empty P before an item with a = 2 or 3, chains with defects, and left words with a junction cell.

**Words of any width** (`stage_short`, `stage_short0`, `lean/Short.lean`, kernel only; `cF_sound` for the chain after the return).
Words of one or two digits can wrap twice in one unit, which the shapes above do not allow. Here the change of stage is computed with the functions of the chain law: a unit fails at one increment of one item after another, and at that increment Q and P are all ones, whatever their widths. So one rule covers all widths. The return leaves a clean chain that can be computed, also for Z of any length, and from there the walk over the left words ends in another event. With Z empty the first Q of that chain must begin with two zero digits.
Of the first 100 changes of stage in the real run after step 20,000,000, 48 have a covered shape; the theorems before this one cover 38 (`stage_count.py`).
`1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---/py/short_port.py` writes the file. Its `check` compares with direct runs. In 2,000 random covered chains direct runs always reach an event, and in the 1,000 of them with Z not empty the tape after the return is the computed one.
Not covered: an empty Q above a P that fails at its second or third increment, and an empty P before an item that fails in phase a = 2 or 3; also a P that fails at its second increment, and an item in phase a = 2 unless it is the first and Z is empty. Chains with defects and left words with a junction cell are open too.

The files are written by `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---/py/wave_port.py` from those of `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---`. Its
`check` compares the law with direct runs: 1,500 random chains, no mismatch. Narrower
words and the lemma `StageChanges` are still open.

