# 1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---

bbchallenge id 43701. One of the six-state holdouts whose halting from blank tape is open. Its run looks chaotic on a tape that grows roughly logarithmically.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LE |
| B | 1LC | 0RE |
| C | 0RA | 0LD |
| D | 1LA | 0LF |
| E | 0LC | 0RA |
| F | 0RE | --- |

## The stage law and the one-lemma reduction (9 December 2026)

**Lean (kernel).** `lean/StageReduction.lean`, `not_halts_of_stage_changes`: if the run from blank tape reaches an
*event* of the stage layout (`Ev`: state A on the event cell, a 0 and base-3 left words `us` on its left,
`0 [Z] (11 [Q] 01 [P] 10)* 11 [Q] 01 [R]` on its right, any tapes beyond), and from every event of the run at which
the stage law is undefined (a *change of stage*: a carry leaves R or reaches the end of the left words) the run reaches
another event (`StageChanges`), then this machine never halts from blank tape. At every other event the law
`chain_event` gives the next event. The law: `lean/Layers.lean` (the chain law, written for this table by `py/layers_gen.py` of the 0LB folder) and `lean/Stage.lean` (the E1 = 0RA stage law of 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---, unchanged). This table has E1 = 0RA like 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---, and D1 = 0LF is not used inside an event, so the chain law (`Layers.lean`, from the family generator) and the E1 = 0RA stage law hold for it unchanged.
The reduction is the one of the mirror relative 1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB--- (`lean/StageReduction.lean` there), without the mirror.

What `StageChanges` asks is that the run keeps coming back to events. Evidence: 367 stages, about 10^283 events, followed by the stage law with no halt (above).

## Status

Open. Proved in Lean (kernel): the halting configurations and the first 10,000 steps (`lean/Blank.lean`, 10^7 with
`native_decide`), and the laws of the outer parts of the tape for every size (`lean/Counter.lean`,
`lean/Stream.lean`, below). Trusted (December 2026): the middle is the stage layout of the family (below), and with
the stage law the run was followed through 367 stages, about 10^283 events (so at least that many steps), with no
halt (before: 10^11 steps of C). The stage law is proved in Lean for the siblings 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE--- and
1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LA---, and since 9 December 2026 for this table too (`lean/Stage.lean`, below), with
`not_halts_of_stage_changes` (`lean/StageReduction.lean`).
- Lean (kernel): `StageReduction.lean`, `not_halts_of_stage_changes`: never halts if every change of stage returns to the stage layout (`StageChanges`); the stage law `chain_event` in `Stage.lean`.

## What it does

The run is a cascade of counters. At step 10^9 the tape (cells -191 to 47) splits into three parts, which show up
plainly in the *crossing profile*, the number of times the head moves from each cell to the next one
(`c/cross.c`):

| cells at 10^9 steps | crossings | part |
|---|---|---|
| -191 to -143 | ×3 every 3 cells (1, 11, 111, 1,003, 9,023, 81,209, … 19,736,834) | **N**, a base-3 counter, 16 digits |
| -143 to -60 | 0.5 to 33 million, no simple pattern | the **middle**, not decoded |
| -60 to -15 | ×1/2 every 4 cells (791,259 at -55, 396,417 at -51 … 3,617 at -23) | binary counters with 4-cell digits |
| -15 to 47 | a few hundred, falling to 1 | runs of `10` that grow by one word at rare right-end events |

**The left counter N (proved).** Read the cells left of N's low end three at a time, from the head outward:
`010` = 0, `110` = 1, `100` = 2. Everything left of N is blank. A visit of the head in state A adds one: trailing 2s become 0s, the first other digit goes up by one, and the head comes back out in
state B (no carry) or E (carry). A carry through every digit turns blank cells into a new digit 2.
`lean/Counter.lean` proves this for every number of digits (`n_inc0`, `n_inc1`, `n_inc0_carry`, `n_inc1_carry`,
`n_overflow`), from five token rows (`lean/VisitL.lean`, predicate `VisL`). The wall of `101`s at the left end
that the first description saw is made of N's top digits; its length wanders as N counts.

In the run, the cells left of -122 are entered only in state A, and every one of those 426,172 visits is one of
these five rows, from the first at step 588,436 until step 40,769,252 (`c/vislaws.c`). After that the middle reaches -122: N's low end moves outward
while digits are added at the top, so N stays at about 16 digits (cells -191 to -143 at 10^9, -206 to about -158 at
10^10). The visited region grows mostly because the middle grows (about 15 cells per tenfold time), not because N
does.

**The binary streams (proved).** The right part uses the stream laws found for the sibling
1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB--- (family F02, two-word sweeper). In tokens of two cells (`z = 00`,
`a = 10`, `c = 01`): a visit in state B to a stream of a's and z's turns the first z into a and every second a
before it into z (a binary increment, `vb_odd`, `vb_even`, `ve_odd`), and a visit in state A to the counter M with
digits `z c` = 0, `c c` = 1 adds one, with a wrap that sends three visits into the stream after it (`m_inc`,
`m_wrap`). `lean/Stream.lean` proves them for this machine from 29 token rows mined at cell -40
(`lean/VisitR.lean`, proved with this machine's own table; it differs from the sibling's only in D1 and F0).

**The rare events.** The only way into F (whose 1 halts) is D reading 1 (`0LF`). That happened 72 times in the
first 10^8 steps, 74 by 10^9, 81 by 10^10 and 82 by 10^11 (`c/longrun.c`), always with a 0 to the left of D, so F
reads 0. The events come in three kinds (`c/d1ev.c`): at the right end, after `(10)^k` (k grows by one each time),
in a second series a few cells further left, and in cascades in which D appears every 3 cells going left
(`… [1] 0001011 …`), the head walking into N. Whether a cascade can ever put a 1 left of D is the open question.

**Machine family.** Machines 1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---, 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LA---
and 1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB--- (mirrored, states renamed) all contain the engine of the F02 two-word
sweepers (prefix 1RB0LE_1LC0RE_0RA0LD_1LA); all three satisfy the same counter law and the same stream laws. They
differ only in D1, E1 and F0, which are used in the middle and at the rare events. The 54 event rules of the F02
sibling (its `lean/Events.lean`) also hold for this table (`events.py` of that folder proves all 54 for it; not
added here), but the
F02 event shape `0^inf 1 0 [N] A> 0 [M] 1 …` never occurs in this run (none in 10^8 steps): here N and M are kept
apart by the middle.

## The middle is the stage layout (December 2026)

The middle part is the *stage* layout of the two-word sweeper family (see 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---, "Why the gifts take these
forms", and 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LA---): the event cell (state A on a 0) sits inside the tape with Z empty; on its left lie
base-3 words (the digits of N, `100`/`110`/`010` read outward) parted by `1010`, where a wrap sends 2 to the next
word; on its right the chain of binary words, where a wrap sends 3. N's low end "moving outward" is the event cell
moving into the chain and leaving N's low digits behind as left words.

- `python3 holdouts/1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---/py/stagerun.py 1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE--- 100000000 1000`: 10^8 steps cell by cell, then
  the stages followed with the stage law (`stage_law.py`, the Lean functions of the sibling ported to Python), every
  event run cell by cell checked against it, jumps by the law iterated and spot-checked, every change of stage run
  cell by cell. Stopped by a 25-minute limit at stage 367: about 10^283 events (so at least that many steps), no halt;
  5,709 consecutive pairs of events run cell by cell follow the law and none fail it; 24,655 spot-check events, 0
  mismatches.
- Lean (9 December 2026): the chain law of 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB--- (`lean/Layers.lean`, written for this
  table by that folder's `py/layers_gen.py`) and the stage law for E1 = 0RA (`lean/Stage.lean`, `chain_event`) hold
  for this table unchanged; a digit 2 and the top, entered in D, come back out in A, not in E, which the left rows
  in the form `LInc` cover. See the next section.

## How far it was run

- Direct C simulation (`c/longrun.c`): 10^11 steps, no halt; at the end cells -215 to 53 (269 cells), 116 ones.
  Cells visited: 164 (10^6), 175 (10^7), 222 (10^8), 239 (10^9), 258 (10^10), 269 (10^11).
- Stage law (December 2026, see above): 367 stages, about 10^283 events, no halt.

## Open questions

- (Done: the middle is the stage layout; done: the stage law in Lean for this table.) The changes of stage (`StageChanges`).
- Write the rare D1 events (the right-end series and the cascades into N) as rules on the counters.
- Then: can D ever read 1 with a 1 to its left?

## One round is one map on a word (25 December 2026)

`lean/Push.lean` proves a short form of the whole run (an instance of `tools/lean/TM/Push.lean`, which covers the 13 open
machines with the same six table entries up to names and mirror; kernel only). Between rounds the tape is a word y on
the left of the head, then the cells 0, 0, 1 going away from y with the head on the second in state A, and blank beyond. One round is

    y  ->  V(10 y)

where y is read away from the head and V is one visit: the head starts in state D on the 0 next to the word and comes
back out over that 0 in state E. The run gets there at step 8 with y = `1`. **The machine never halts if every
round's visit ends (`not_halts_of_rounds`), and halts if one of them halts (`halts_of_round`).** This replaces no open
question: whether the visits always end depends on what comes up from deep in the word.

`tools/py/bbtools/push.py` follows the rounds with many visits at once: 8,000 rounds, more than 10^4794 steps, no halt
(trusted; `python3 -m bbtools.push check` compares it with the plain machine).  In this table a visit can also end in
another state inside the word; the program keeps track of that.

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

In 8,000 rounds from the start every word was clean (trusted, `bbtools.push run`). What is open is
whether that holds for ever. It can fail only if the visits run out on the way in, so it depends on long runs of equal digits,
as in the change-of-era rules of this family; no proof of that is known.

### The rounds as arithmetic

`tools/lean/TM/FrontRun.lean` says what a round leaves, as a program on lists of digits and separators. It carries one
number, the visits still to be made to the rest of the word: a separator doubles it, a digit divides it by 3. The program
can stop only where the visits have run out: with none left, the front meets a digit 1, or an extra cell `0` a digit 0 or 1,
or an extra cell `1` a digit 1. In `lean/Front.lean`, kernel only:

- **If the program never stops, the machine never halts** (`not_halts_of_program`).
- **The machine is still running after 10^106 steps** (`runs_long`): the kernel runs the first 200 rounds of the program, and
  every visit takes at least one step.
- **The machine is still running after 10^4700 steps** (`runs_far`, `lean/Far.lean`, `native_decide`): 8,000 rounds of the same program in
  compiled code, which `tools/lean/TM/FrontFar.lean` proves equal to the one the kernel runs. `lean/check_big.sh`, about eight minutes.

`python3 -m bbtools.tokens check` compares the program with the machine's visits on random words, stops included (trusted).
In rounds 101 to 600 at least 10^29 visits were left where the word was back in step (trusted, `bbtools.tokens run`; this is
the smallest value over the eleven tables). That is evidence, not a proof: nobody knows a bound for all rounds.

### Where the program can stop (26 December 2026)

`tools/lean/TM/FrontStop.lean` proves what a stop needs; `lean/Front.lean` has it for this table (kernel only):

- **If this machine halts, some round of the program stops** (`stop_of_halts`).
- **Only a short list of digit strings can stop it** (`stop_shape`). Take a block of digits, lowest first, with no separator behind
  it. The program stops in it only after some 0s, a middle piece, and then only 2s, at the next digit 0 or 1. The middle piece is
  nothing, or a digit 1, any 0s and 2s, and a digit 1. Every other digit puts the word back in step.
- **It also needs few visits** (`stop_few`): a block of d digits whose last digit is 2 stops the program only if fewer than
  3^(d - 2) visits arrive.

In the run the word always ends in 2, and more visits than that arrive. Checked for rounds 51 to 600 (trusted,
`python3 -m bbtools.tokens tail 1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE--- 600`): the front reached the last block in 238 rounds, each time with at least
1.424 times the visits a stop needs, and passed at most 23 of its digits (the block has 717 digits in round 600).

This is because a round almost repeats the count of the round before: the visits that a round adds to the last block are about
the visits that arrive there in the next round. A stop needs that count to fall by about a third from one round to the next. The
count changes only by rounding, by less than one visit at each digit in front of the block, so that needs several places where very
few visits were left. Such a place arises only when the front gets through almost a whole last block at once.

**What is open:** that at least 3^(d - 2) visits arrive at the last block in every round, and that none runs out before it. If that
holds, this machine never halts.

### Hostile digits in the last block do not stop it (27 December 2026)

All of this is trusted computation (`tools/py/bbtools/token_weights.py`), not a proof.

- **Weights.** Give the front of the word weight 1, multiply by 3 behind every digit and halve behind every separator. In rounds 100
  to 600 the weight of the word's end is never above 12.001: the last block stays short compared with the visits that arrive.
- **The last block's digits do not seem to matter.** Starting from words of the run, most rounds were preceded by overwriting the last
  block, all but its last 1 to 5 digits, with random strings of the kind that a stop needs. In 111,330 rounds nothing stopped.
- **The earlier blocks may matter.** With every block overwritten in the same way there was no stop in 29,490 rounds (but
  sibling machines did stop). The
  run never makes such words freely: its earlier blocks were left by the counts of the rounds before.

So the likely route to a proof compares each round with the round before it, place by place, and needs no statement about how the
digits of the last block are spread. A first attempt on `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---` (all pairs and triples of small counts
that consecutive rounds could bring to one place) did not work: the set reaches stops, by combinations not seen in
real runs. A proof has to remember more of the earlier rounds.

Reproduce: `cd tools/py && python3 -m bbtools.token_weights hostile 1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE--- 25` (also `inside`, `weights`).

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
  below. A stop needs 9. Measured in rounds 81 to 800: at most 3.1672.
- Only the digits that the front takes from the last block add an error, and it is small while many visits are left there.

**What is open now:** that the front never gets that far. Computed, not proved: in rounds 200 to 1,500 the closest was round 203, with
222 of the 228 digits of the last block left, and a halt needs 14 or fewer. After 1,500 rounds the block has 1,857 digits. The front needs
the right digit at almost every place, so for random digits the chance is far below 10^-300 from there on. The digits come from
adding up the visits of all earlier rounds, and no proof is known that they never line up.

Reproduce: `cd tools/py && python3 -m bbtools.front_end near 1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE--- 1500` (seconds; also `weight`, `write`).

<!-- end sweeper end -->

### The low ends of the word (27 December 2026)

**Computed, not proved** (`tools/tail-check/`, with the method and all 11 machines). An exhaustive check of the low ends of the word, with the digits farther up left free, does find ends that stop the program here, even with the
number of visits within 1% + 1 of its expected size: after 4 rounds in a row whose front gets down to the same low level. The run is not known to do
that. For seven of the 11 related machines the same check finds no stop; for this one a proof has to know more about the digits.

## Scripts

- `c/cross.c` (crossing profile), `c/longrun.c` (long run with the halting-state count), `c/d1ev.c` (the tape at
  each use of a transition), `c/vislaws.c` (token-level visit rows on either side of a cell).
- `py/make_lean.py py/lean_config.json lean/` (from this folder) mines the rows again and writes `lean/VisitL.lean`,
  `lean/VisitR.lean`, `lean/Counter.lean` and `lean/Stream.lean` (with `py/gen_visit2.py` and `py/Stream.lean.tpl`,
  the template of the sibling's `Stream.lean`); `py/rows.json` holds the rows.

## Earlier notes

- `bbtools.macro` with blocks of 3 / 6 cells needs one macro step per about 3 / 6-7 steps over 10^7 steps;
  `bbtools.cycles` (k = 4) finds no linear cycle in 10^7 steps; CTL windows up to 8 cells do not close (group scan).
  These remain true: the counters have no long uniform runs for a block machine to skip.

## First look

Growth class **fixed/fixed** (left: fixed, exponent 0.082; right: fixed,
exponent 0.056). After 1,000,000,000 steps: 239 cells visited (191 left of the
start, 47 right), 101 ones.

## Pages

- [`pages/holdouts/1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---/explainer.html`](../../pages/holdouts/1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---/explainer.html)
- [`pages/holdouts/1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---/proof-status.html`](../../pages/holdouts/1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---/lean/check.sh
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
any number of items, any phases and any left words of digits and separators, with Q of the first item at least 4 digits wide and P at least 3
(Z empty). The one case left out is a first item with b = 2 and no phase 2 after it: there the head is back on the event cell, but the item has a defect. After the return the head works only on the left
words and on cells it wrote itself; `lean/Walk.lean` follows that as an automaton with 82 nodes that reads the left words
one unit at a time. `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---/py/wide_port.py` and `change_walk.py` write the files. `change_walk.py test`
finds no mismatch in 3,000 random left words. Open: narrower first items, Z not empty, left words with a junction cell, chains with
defects, and that the run only meets the covered shapes.

**Short and empty words** (`stage_narrow`, `lean/Narrow.lean`, kernel only). A change of stage with Z empty also reaches
another event when P is a word of ones of any length, or in phase b = 3 with at least 3 digits,
or empty at the end of the chain (an empty R) or before an item with a = 1. Q may have a single digit (two if b is 2 or 3);
Q of the first item leaves at least three zero digits. No item after the first may have a phase 2, and the first not b = 2. The proof only keeps what the rest of the
change needs: the return leaves the chain in A, and the first Q then begins with zero digits. Of the first 200 changes of stage in the real run after step 20,000,000, 16 have a covered shape; the wide theorems alone cover 1 (`stage_count.py`).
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
Words of one or two digits can wrap twice in one unit, which the shapes above do not allow. Here the change of stage is computed with the functions of the chain law: a unit fails at one increment of one item after another, and at that increment Q and P are all ones, whatever their widths. So one rule covers all widths. The return leaves a clean chain that can be computed, also for Z of any length, and from there the walk over the left words ends in another event. With Z empty the first Q of that chain must begin with three zero digits.
Of the first 200 changes of stage in the real run after step 20,000,000, 31 have a covered shape; the theorems before this one cover 16 (`stage_count.py`).
`1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---/py/short_port.py` writes the file. Its `check` compares with direct runs. In 2,000 random covered chains direct runs always reach an event, and in the 1,000 of them with Z not empty the tape after the return is the computed one.
Not covered: an empty Q above a P that fails at its second or third increment, and an empty P before an item that fails in phase a = 2 or 3; also a P that fails at its second increment, and an item in phase a = 2 unless it is the first and Z is empty. Chains with defects and left words with a junction cell are open too.

The files are written by `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---/py/wave_port.py` from those of `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---`. Its
`check` compares the law with direct runs: 1,500 random chains, no mismatch. Narrower
words and the lemma `StageChanges` are still open.

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same tapes at another pace (observed, not proved).** Leave the states aside and compare only the tape and the place of the head. Then a large part of the first 10^7 configurations of this machine are configurations of the machines below, in the same order and up to the end of the run. The steps at which they occur differ, the tables are not renamings of each other, and equal tapes with different states may be continued differently, so this does not tie the halting questions together.

- [`1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---`](../1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---/README.md) (in a mirror): 9,285,736 configurations, the last at step 9,285,895 here and step 10,000,000 there

<!-- end of related machines -->
