# 1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---

bbchallenge id 55410. One of the six-state holdouts whose halting from blank tape is open. Its run looks chaotic on a tape that grows roughly logarithmically.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LD |
| B | 0LC | 0RE |
| C | 1LA | 0RD |
| D | 0RB | 0LF |
| E | 1RC | 1LA |
| F | 0RB | --- |

## Status

Open. Proved in Lean (kernel): the halting configurations and the first 10,000 steps (`lean/Blank.lean`, 10^7 with
`native_decide`), and the laws of two of the three parts of the tape for every size (`lean/Counter.lean`,
`lean/Stream.lean`, below), and (7 December 2026) the stage law of the two-word sweeper family for this table
(`lean/MStage.lean`, `lean/MirrorStage.lean`) with the reduction **this machine never halts if every change of stage
returns to the stage layout** (`not_halts_of_stage_changes`, `lean/StageReduction.lean`; 24 December: only the
events where neither one of seven proved rules applies nor the left tape is free of 14 short words are left; none
occurs in the first 5·10^9 steps, `not_halts_of_open_ends`, `lean/MSweep.lean`; 25 December: one round of the run is one
map `next` of the left side, so **the machine never halts if `next` can be repeated for ever from a word of 14 cells, and
halts if `next` comes to a halt**, `lean/MRound.lean`; followed to round 2,500, which is more than 10^1100 steps, trusted).
Trusted: the middle is the
stage layout of the family, as in its relative 1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---, and the run was followed
through 365 stages, about 10^280 events (so at least that many steps), with no halt; inside a stage every event is
now a case of the proved law, and the changes of stage were run cell by cell (section "The middle is the stage
layout").
Before: 1.23·10^10 steps of the run-length accelerator, 3·10^10 steps of C.

## What it does

Mirror the tape and rename the states (C, A, B, E, D, F as A, B, C, D, E, F): the table becomes
1RB0LE_1LC0RE_0RA0LD_1LA1RB_0LC0RF_0LC---, which shares the prefix 1RB0LE_1LC0RE_0RA0LD_1LA with
1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE--- and the F02 two-word sweepers. So it is the same cascade of counters, seen
in a mirror: the base-3 counter at the right end and the binary streams on the left. The crossing profile
(`c/cross.c`, 10^9 steps, cells -46 to 192):

| cells at 10^9 steps | crossings | part |
|---|---|---|
| about 149 to 191 | ×1/3 every 3 cells going right (6,052,568 at 149, 2,017,523 at 152 … 1 at 191) | **N**, a base-3 counter, 15 digits |
| 62 to 149 | up to 36 million, no simple pattern | the **middle**, not decoded |
| 22 to 62 | ×2 every 4 cells going right (1,883 at 22 … 1,563,086 at 62) | binary counters with 4-cell digits |
| -46 to 22 | a few hundred, falling to 1 at the left end | runs of `01` growing at rare left-end events |

**The right counter N (proved).** Read the cells right of N's low end three at a time from the head outward:
`010` = 0, `110` = 1, `100` = 2; blank beyond. A visit in state C adds one; it comes back out in state A (no carry)
or D (carry); a carry through every digit turns blank cells into a new digit 2. `lean/Counter.lean` proves it for
every number of digits (`n_inc0`, `n_inc1`, `n_inc0_carry`, `n_inc1_carry`, `n_overflow`), from five rows
(`lean/VisitR.lean`, predicate `Vis`). In the run, the cells right of 126 are entered only in state C and all
142,058 of those visits are these rows, from step 689,712 until step 43,905,102 (`c/vislaws.c`); then the middle
reaches 126 and N's low end moves outward. The wall of `110`s at the right end is made of N's top digits.

**The binary streams (proved).** `lean/Stream.lean` proves the stream laws of the F02 sibling
1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB--- for the mirror image of this machine with the states renamed (predicate
`VisL`, streams left of the head, nearest cell first): a visit in state A (the sibling's B) to an a/z stream is a
binary increment (`vb_odd`, `vb_even`, `ve_odd`), a visit in state C (the sibling's A) to the counter M adds one and
wraps (`m_inc`, `m_wrap`). From 29 token rows mined left of cell 30 (`lean/VisitL.lean`).

**Where it could halt.** Only F1 halts, and F is entered only from D reading 1 (`0LF`), which is frequent here: 3,571,420
times in the first 10^8 steps, always with a 0 left of D, so F reads 0 and goes on with `0RB`. In the renamed table
this is the step E1 = `0RF` followed by F0 = `0LC`; the relatives have E1 = `0RA` or `0RE` there. The rare transition
is E1 (`1LA`, the renamed D1 = `1RB`): 66 times in 10^8 steps, the counterpart of the rare D1 events of
1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---. `holdouts/related.json` already notes that most of this machine's
configurations in its first 10^7 steps also occur, mirrored, in the run of that machine.

## The middle is the stage layout (December 2026)

Mirrored and renamed (C, A, B, E, D, F as A, B, C, D, E, F), this machine is
1RB0LE_1LC0RE_0RA0LD_1LA1RB_0LC0RF_0LC---, and the stage follower of the family runs on that table unchanged:

```sh
python3 holdouts/1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---/py/stagerun.py 1RB0LE_1LC0RE_0RA0LD_1LA1RB_0LC0RF_0LC--- 100000000 1000
```

It runs 10^8 steps cell by cell, then finds the event cell (state A on a 0, base-3 words parted by `1010` on one side,
the chain of binary words on the other), runs every event of each stage cell by cell and checks it against the
ported Lean law (`chain_event`), jumps over many events by the law iterated with random spot checks, and runs every
change of stage cell by cell. Stopped by a 25-minute limit at stage 365 (`stagerun/stagerun_365.txt`): about 10^280
events, no halt; 5,639 consecutive pairs of events run cell by cell follow the law and none fail it; 24,310
spot-check events, 0 mismatches. The mirror and the renaming are exact, so these are this machine's steps.

**The stage law in Lean for this table (7 December 2026).** The sibling 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---
proves the law with E1 = `0RE`; here E1 = `0RF` and then F0 = `0LC`, which does on a 0 exactly what the sibling's E0
does after its E1. So every visit that the sibling makes in E right after E1 is here a visit in F, and every such
visit reads a 0 and bounces (D1, the other difference, is never used by the law). The port:

- `lean/MMachine.lean`: the mirrored, renamed table 1RB0LE_1LC0RE_0RA0LD_1LA1RB_0LC0RF_0LC---;
  `lean/MVisit.lean`: the visit relation `Vis`.
- `lean/MLayers.lean`, written by `py/mlayers_gen.py` (the family's `layers_gen.py` with the bounce after E1 made in
  F: 4 rows change, 4 bounce rows in F are added, `q_bounce_F`): the layer law `layer_event` for any number of items.
- `lean/MStage.lean`: `chain_event` and `chain_event_open`, the sibling's `Stage.lean` with the left visits allowed
  to leave in E or F (`EF`; a digit 2 and the top leave in F here) and the two E1 bounces of the right side in F.
- `lean/MirrorStage.lean`: the table is this machine read in a mirror (`is_mirror`, `mirror_steps`); this machine
  starts in A, which is B of the mirrored table, and that run is the run from A one cell over after 6 steps
  (`start_B_A`), so `halts_iff_mirror_A`: this machine halts from blank tape iff the mirrored table does from A.
  `chain_event_here` and `chain_event_open_here` state the law for this machine's own configurations.
- `lean/StageReduction.lean`: `not_halts_of_stage_changes`. An event (`Ev`) is a configuration in the stage layout;
  if the run from blank tape reaches an event and every event of the run at which `linc` or `evNext` is undefined
  (a change of stage) is followed by another event (`StageChanges`), this machine never halts.

All kernel-checked (axioms `propext`, `Classical.choice`, `Quot.sound`). So what remains open is the change of
stage, the part that the sibling's `StageChange.lean` and `StageTrans.lean` cover only in part.

The run was repeated from the right start (`py/mstagerun.py`, the mirrored table started in B as this machine is;
`py/mstagerun.py --check N` compares N steps of both machines cell by cell; 2·10^6 steps match): stage for stage
the same words as the run of 6 December, which started the mirrored table in A, as `start_B_A` explains. Stopped by
its 25-minute limit at stage 357, about 10^273 events: 5,479 consecutive pairs of events run cell by cell follow the
law, none fail it, 23,604 spot checks, 0 mismatches (`stagerun/mstagerun_B.txt`).
Inside a stage the follower jumps over events by the law, which is now proved for this table; what it rests on is
that `stage_law.py`'s Python copy of `linc` and `evNext` computes the Lean functions, and the changes of stage, which
it runs cell by cell.

**Blockjump does not apply here.** The block-cycle accelerator of
1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA--- (`py/blockjump` of that machine, with the table made a parameter) made
jumps of only about 3,000 steps (87 jumps to 3·10^7 steps, no faster than direct simulation): it assumes that
each side returns the head in one state per entry state, and the base-3 counter N returns in A without a carry and in
D with one, so the first block of N's side fails on the fifth visit at every hub tried.

## How far it was run

- Direct C simulation (`c/longrun.c`): 30,000,000,000 steps, no halt; at the end cells -50 to 213 (264 cells), 118 ones.
- Stage law (December 2026, above): 365 stages, about 10^280 events, no halt.

## Open questions

- (Done: the middle is the stage layout.) (Done 7 December: the stage law in Lean for this table.)
- `StageChanges` (`lean/StageReduction.lean`): every change of stage returns to the stage layout. The sibling's
  `StageTrans.lean` (34 `change_*` theorems) is the place to start, but its rule does not carry over as it stands
  (next paragraph).

**The change of stage is not the sibling's (7 December 2026).** `py/mstagechange.py check 60` runs the family's
checker (`stage_change.py`: the return in C rewrites items 1 to R as the phases of the chain law say) on this machine:
of the 51 changes of stage with Z empty that the rule covers in 60 stages, 29 match it cell by cell and **22 differ**
(the sibling: 116 of 116 match); 235 are set apart at an empty word, 4 with no item after item 0, 2 where the head
goes past R (`stagerun/mstagechange_60.txt`). `py/mstagechange.py diffs 40` shows why
(`stagerun/mstagechange_d1_40.txt`): in every change that differs, D reads a 1 on the right of the event cell during
the return, at the `01` cell of an item (offsets 23, 27, 37, 33, 85, 89, 241: each the `01` of item 0, 1 or 3).
That is the one transition where the two tables part: here D1 = `1RB` (mirrored and renamed), in the sibling D1 =
`1LF` and then F0 = `1LE`. D1 also fires in most changes that match, but on the left words (negative offsets) or
in item 0, which the rule does not compare. So the change of stage of this machine needs its own rule for the
return in C at an `01` that D reads as 1; the stage law inside a stage does not use D1 and is unaffected.

**Most changes are returns, and a return is the event with the overflow dropped (7 December 2026, trusted).** In
the follower's words a carry out of R is followed either by a *return* (the next reading in the layout is at the same
event cell: 2,132 of them in 357 stages) or by a new event cell (a stage). `py/mreturns.py 12` lists every carry out
and what follows it (`stagerun/mreturns_12.txt`). After a return the event cell, the alignment of every item and
the widths stay; the left words get one increment (`linc`); and the words of the chain are what one more event of the
chain law gives when the carry out of R is simply lost (`drop_event` in `py/mreturn_rule.py`: Z empty, a unit into
item 0, three increments of Q per unit, three of P per wrap of Q, a unit into the next item per wrap of P, nothing
past the last item). The D1 step at an `01` is what turns the return in C back into this. In 60 stages
(`stagerun/mreturn_rule_60.txt`): of 233 returns, 216 read exactly as predicted in every item but the last (the
others read the same tape with two items merged across an empty P), the left words are `linc` of the old ones in
232, and the cells agree with the prediction up to the last item in 134; in the other 98 they differ only in the P
word just before the last item, where the dropped carry turns back. Open: the rule for the last two items of a
return, and for the 61 changes to a new event cell (there no item reads as predicted).

**Where the return turns back (trusted).** `py/mreturn_rule.py` also reruns each return from the carry out and finds
the first cell right of the event cell where D reads a 1 (`stagerun/mreturn_rule_d1_40.txt`, 40 stages, 150
returns). In all 137 returns that have one, every cell left of it is exactly what the drop law gives; 13 returns have
none. That cell is always at a block of the chain: the `01` of an item whose phase has b ≥ 2 (82 times; b = 1 twice),
or the cell before the `11` of an item whose previous item has b ≥ 2 (51; b = 1 once), most often near the end of the
chain. Right of it the tape is rewritten differently: the item's `11` becomes `10 01` and the rest moves 2 cells
right (P words of ones are cleared on the way), which the family's C-wave rule does not describe (it applies in 6 of
these returns and matches in 5). So the open part of a return is the stretch right of the first D1; left of it the
proved chain law (with the carry dropped) is the whole story.

**The return in two halves (8 December 2026, trusted).** Right of that first D1 the head does not come back: at the
end of the return the cells right of it are the tape at the moment of the D1, except the cell next to it (the 1 that
D1 = `1RB` and B0 = `1LC` leave), in 135 of the 137 returns (2 also differ 3 cells right). So a return is: the return
in C from the end of the chain, as in the family (the sibling's `CWave.lean`), until D first reads a 1 at a block of
the chain; there it turns back, and everything left of that cell becomes the chain-law event with the carry dropped.
Left for a rule in Lean: the C-wave of this table up to that cell (a port of `CWave.lean`), which cell it is (from the
phases), the 13 returns without a D1, and the changes to a new event cell.

**Where the return turns back, from the phases (8 December 2026, trusted).** The sibling's `CWave.lean` does not
port: copied to this table, every row that fails is one that uses D1 or F (`w_qtop_F`, `cw2`, `item_a*`, `nb_a*`,
`last_11`), which are the places where this machine turns back instead. Measured on the run instead
(`py/mreturn_hit.py`, `stagerun/mreturn_hit_60.txt`, 60 stages, 233 returns): going left from the end of the chain,
the return meets the items from the last one down, and with (a, b) the phases of an item

- b = 2: D first reads a 1 at the item's `01`;
- else a = 2: at the cell before the item's `11`;
- else (a and b in {1, 3}) the wave crosses the item, leaving it in A when a = 1 and in D when a = 3, and goes on;
  if no item stops it there is no D1.

This predicts the place exactly in 217 of the 233 returns (212 places, 5 with none). The 16 others all involve an
item with an empty P, where the phases from the chain law do not say what the wave meets (13 with no D1 although the
rule gives one, 3 at another item); that case needs the entering state as well.

**The block rows of a return, and the short end in Lean (14 December 2026, proved).** `py/mwave_rec.py` records
every visit of one block (11, a Q digit, 01, a P digit, 10) made during a return whose nested visits reach past the
end of the chain: 39 kinds in the first 20 stages, each with its entry state, nested visits, exit state and cells.
`lean/MWave.lean` (generated by `py/mwave_gen.py`) proves all 39 as visit rows. `lean/MCross.lean` (generated by
`py/mcross_gen.py`) composes them for the short end, where most returns without a D1 happen: the last item
`11 [Q] 01 [R]` with Q = 1^w and R = 1 or R empty, visited in B at its 11, comes back out in A with Q cleared and the
item moved two cells right behind a new `10` (`cross_end_R1`, `cross_end_R0`, for every w). A middle item
`11 [1^w] 01 [1^m] 10` with all ones is crossed the same way, out in A, whenever the next item is (`cross_mid`), so a
whole run of all-ones items in front of a short end is crossed (`cross_run`, `cross_run_R1`; the rows are the ones
the run uses there). An item with phases (3, 1), whose 11 is already `01`, is visited in A and comes back out
in D leaving `00` (`cross31`, as a middle item or at either short end). The D1 before an item's 11 is proved
too: an item with phase a = 2 (Q = 0 1^k) is incremented, crossed and comes back out in D (`hit_a2`), and the block
10 in front of it reads that 1, visits again in B and comes back out in A (`hit_a2_10E`, `hit_a2_10B`). So is the D1 at an
item's 01 (b = 2, P = 0 1^m): the block 01, visited in A, increments P, sends the wave over P into the next item
and comes back out in D (`hit_b2`).

**A whole return with the D1 before an item's 11, in Lean (21 December 2026, proved).** `lean/MReturn.lean`: the
block 10 in front of an item with phase a = 2 comes back out in A with the same tape whether visited in E or B, so
everything from that item on acts as one more stream that takes a single carry, like a P carry. The layer law with
the chain ending in such a tail (`dUx`, `evNextX`, `event_visX`) is then the right half of the return, for every
layout of the items left of the hit: those items change by the ordinary law (the drop law of the notes), the hit
item and what is right of it as `hit_a2` and the crossings say (`return_vis_a2` for a middle hit item followed by
items crossed B to A, `return_vis_a2_R1` for the last item with R = 1). The D1 at an item's 01 (b = 2) is done the same way one level down:
the hit makes the block 01, visited in A at the increment where Q wraps, come back in D as an ordinary increment does
(`q_inc_hit`), so the item still takes its unit (`ud_hit`, for a wrap at the first, second or third increment) and
again acts as a one-carry tail (`tail_b2`, `return_vis_b2`, middle hit item followed by items crossed B to A). The end
of the chain with R = 1^(r+1), any r, is done too (`end_R`: `return_vis_a2_R`, `cross_end_R`, `cross31_R`), and
with the left words added a return is a move between configurations of the stage layout (`return_event`, as
`chain_event` is for an ordinary event). These four statements need Z not empty, while every
change of stage of the run has Z empty; the next paragraph covers that case.

**Every return is a unit into the right side, and the condition is now smaller (24 December 2026).** The law of an
event holds for any tape after the last word, so an event may be read as its first m items followed by the rest of the
tape as one tail. `lean/MTail.lean` (proved): if every carry the items send into the tail comes back out in A with the
same tape whether it is a visit in E or in B, the machine reaches the next event of the stage layout, with the items
changed by the chain law and the tail by the carries, however many there are (`dUt`, `tail_event`, Z empty). The tape
after such a return is a stage layout as it stands, with whatever the tail became behind the last word. More
generally it is enough that the whole right side takes one unit (`UD`, `ud_event`).
`py/mtail.py` tests this on the run (`stagerun/mtail_60.txt`, trusted): of the 297 changes of stage in the first 60
stages, all 236 returns from a carry out of R are of this kind (217 with a tail behind one or more items, 19 with the
whole right side), and the event predicted has the cells the machine reaches. So are 3 of the 60 changes to a new
event cell. `not_halts_of_crossings` proves that this machine never halts if every event of the run that is neither an
ordinary event nor a unit into the right side is followed by another event (`Crossings`).
*Correction:* the first version of this paragraph said that 57 changes to a new event cell and one carry off the left
words are what is left. That counts only the events the stage follower lists. `Ev` allows any tape on the far left and
after R, so the run is at an event about every 11 steps, and `Crossings` speaks about all of them. The next paragraph
counts them all.

**The changes to a new event cell, by seven rules (24 December 2026).** `lean/MCell.lean` (proved; T is any tape):

| at the event | next event |
|---|---|
| Z starts with 1 (`cell_z1`) | 8 steps, 4 cells right, that digit passes to the left |
| `0 11 0`, and an event layout from the last 0 on (`cell_110`) | 5 steps, 3 cells right |
| Z starts with 0 (`cell_z0`) | same cell, Z + 1 |
| Z empty, the right side takes a unit (`cell_unit`) | same cell |
| Z empty, Q = 1^w, then `01 00 T` (`cell_q1`) | 2 cells left: Z = 0, Q = 0^w, then `01 T` |
| Z empty, Q = 1 0 1^k, then `01 00 T`, `1 T` in the layout (`cell_q3`) | 1 cell right: k + 3 digits 0 in front of the Z of `1 T` |
| Z empty, Q = 0 1^k, then `01 00 T`, on one fixed left end of 29 cells (`cell_q2`) | 27 cells left: Z = 0, Q = 1 0 0 0 0 |

The third, fourth and fifth ask that a visit in D of the left tape (in the fifth: of the tape behind `0 1 0`) ends in E
or F, which every list of left words that can take an increment does (`leftOK_of_linc`). So a change of cell happens
when Q is 1, 2 or 3 increments short of its wrap, P is empty and `00` follows, and the visit then turns back at that
`01 00` and never reads T. `not_halts_of_open_cells`: this machine never halts if every event of its run at which none
of the rules applies is followed by another event (`OpenCells`, which follows from `Crossings`,
`open_cells_of_crossings`).

`c/mcell.cpp` classifies every event of the run (`stagerun/mcell_5e9.txt`, trusted). In the first 5·10^9 steps there
are 446,426,828 events, and **the rules cover all but 19**. All 19 have one of the two shapes above with another left end:
Q = 0 1^k 12 times and Q = 1^w 7 times. In one of the 7 the left visit had not ended after 10^9 steps, so the rule may
hold there and only the test gave up. For Q = 0 1^k the next event depends on the left end case by case (a search over
left ends found no short list), so what is missing is a statement about which left ends occur.
`py/mcell_stages.py` asks the same at the changes of stage, which reach much further
(`stagerun/mcell_stages_60.txt`, trusted): the rules cover 293 of the 297 changes in the first 60 stages, among them 56
of the 60 changes to a new event cell. The other 4 have the same two shapes. Not proved: `OpenCells`, and that no other
shape occurs later.

**A condition on the left end that always leads on (24 December 2026).** Read the left tape away from the event cell,
starting next to it. `lean/MSweep.lean` proves: if it contains none of the 14 words

`110110010111`, `00100010111`, `00100100111`, `10100010111`, `0001000100`, `1011001000`, `1100100111`, `001110101`,
`101110101`, `1100111`, `000001`, `111000`, `111011`, `1111`

(`Clean`), another event follows, for the shapes Z starting with 0 (`next_z0`), Z empty with a unit (`next_unit`),
Q = 1^w before `01 00` (`next_q1`), and Q = 0 1^k before `01 00` (`next_q2`; here the left tape must also not begin with
`0010011100` or `0011100`). The left tape is otherwise arbitrary, with 0s beyond its end. The proof is a certificate of
275 nodes that the kernel checks: the head sweeps left over cells it has not read, and each new cell leads to an event,
to one of the words, or to another node. `py/msweep_gen.py` writes it. `not_halts_of_open_ends`: this machine never
halts if every event of its run at which neither a rule nor this condition applies is followed by another event
(`OpenEnds`).

On the run (trusted): the condition covers all 19 events that the rules leave open in the first 5·10^9 steps, and the 4
changes of stage left in the first 60 stages, so **no event is open there**. The words were not found in any of the
9,305,291 left tapes tested: all those at the rare shapes, and 1 in 64 of the others.

Not proved: that the words never occur, that is, that the moves of the machine keep the left tape free of them. The
condition alone is not kept: `cell_z1`, `cell_110` and `cell_q3` pass cells of the right side to the left, and a clean
tape can get one of the words that way. So an invariant has to speak about both sides of the tape. Searches for one of a
simple kind (all words of up to 12 cells on both sides of the head, with or without the phase of the layout) failed:
each closed set found contains a halting configuration.

**A candidate for the invariant: one pattern for each side (24 December 2026, tested, not proved).** At an event, read
both sides away from the event cell.

- Left: none of the 9 words `111`, `11000`, `00011`, `00001`, `110011`, `0001000`, `1101011`, `00010011`, `11001000`.
- Right: 0, then in blocks a = 00, b = 01, c = 10, d = 11
  `(ac|cc)* d Q ( P cd Q | P b Q | Z d Q )* END`, where `Q = (ab|bb)* b`, `P = (ca|cc)*`, `Z = (ac|cc)(ac|cc)*`, and
  END is `cacc`, `acacc`, or nothing if the last item is `d abb` or `b abb`; blank behind it.

The right pattern is the layout of the stage law with two more ways to go on after `01`, and with the ends that the run
shows. `c/mpair.cpp` tests the pair (`stagerun/mpair.txt`, trusted):

- On the run to 5·10^9 steps the right side is in its pattern at every one of the 7,055,859 events tested (all in the
  first 10^6 steps, 1 in 64 later) but the first, at step 44. The left side is in its pattern at 99.97 % of them.
- Of 1,000,000 random members, with the left and the right side drawn independently, none halts within 2·10^7 steps, and
  all but 2 come back to the pair in that time. The way back can be long (18,740,301 steps in one case).

This suggested that the two sides need no link at events. The paragraphs below show that they do for a similar pair, so
this one is probably false too, although no member that halts was found among 900,000 aimed at that. If every member of the pair comes
back to the pair, this machine never halts. That is not proved. Five checkers for all members at once (sets of
automaton states for the far cells, repeated stretches as one item, exact languages by saturation) each report a halt
that no real tape was seen to have, because they lose what the head changed far from where it is now. Widening the
pair until every event stays inside it fails too: left tapes with `111` near the event cell occur, and they halt with some
right sides of the pattern, so those events need a link between the sides.
**A tighter pair, refuted (24 December 2026).** *This pair is not an invariant: a member of it halts, see the next
paragraph. The tests below did not find that member.* The 2 members above that
did not come back are not near a halt: they keep a stretch deep on the right that the grammar does not allow, so they are
only outside the pair. Two automata replace the grammar and the 9 words (`stagerun/mpair_left.aut`, 19 states, and
`stagerun/mpair_right.aut`, 29 states, format in `c/mpair_aut.cpp`):

- Left: `0 (010|110|100|1010)* 1`, that is 3-cell digits and the 4-cell separator, with at most one extra cell between two
  of them.
- Right: a language given by its 8-cell windows, grown until no tested move left it, restricted to tapes that are events.

`stagerun/mpair_aut.txt` (trusted):

- On the run to 5·10^9 steps the right side is in its pattern at all 7,055,859 events tested, the left side at all but 5
  (the first at step 166,585). So events of the run lie in the pair.
- Of 5,000,000 random members, with the two sides drawn independently, none halts and every one comes back to the pair,
  the slowest after 10,717 steps. On the way back 94,539 of them pass an event with the left side outside its pattern;
  in 150 of these the right side is outside too, never before the left.

**A member that halts, and the condition that is left (24 December 2026).** The left side
`010010010010010010010010010010011101` with the right side `01101101001010101` is in the tighter pair (at steps 0 and 5
only) and halts at step 2,475. Random members miss such tapes: all six found by a search aimed at them have 9 or more
digits `100` in a row next to the event cell, or nearly so, and the extra cell behind them. So both sides being in their
patterns is not enough.

What the left side does can be written down exactly. A visit in D to `0 y` that comes back changes y as follows; w* stands
for w after one visit, w** after two (`visit` in `py/mtop.py`; equal to the machine run directly on all 65,535 y of up to
16 cells, not proved in Lean):

| y | becomes |
|---|---|
| `0 w` | `1 w` |
| `11 w` | `10 w` |
| `10 0 w` | `010 w*` |
| `10 10 w` | `1010 w**` |
| `10 1110 w` | `010 110 w*` |
| `10 1111 w` | halts |
| `10 110 w` | `010` and then what this table makes of `10 w*`, without a new visit |

- Rule z1 puts `1010` in front of y, rule q110 puts `010`, and q3 puts one extra `1`.
- *One extra cell is safe for ordinary moves.* Take every left side made of digits and separators with one extra `1` or
  one extra `0` in front, and close it under visits and the pushes `010` and `1010`. Up to 26 cells the result is exactly
  the language of a small automaton and no visit halts. `stagerun/mleft_closed.aut` (32 states) is the union of the two.
- *Three extra cells are not.* With extra `1`s put in front at any time in between, up to 22 cells: none of the left sides
  halts with 1 (40,786 of them) or 2 (141,274), and 314 halt with 3.
- Extra cells come only from the **rare events**: Z empty, then Q = 1^w, 0 1^k or 1 0 1^k before `01 00` (the shapes of q1,
  q2, q3). From a left side without an extra cell all rare moves tested stay inside the closed set. From one with an extra
  cell some leave it.
- The extra `1` that a rare move leaves in front of j digits `100` is gone after 2·3^(j-1) - 1 visits (measured for j up
  to 6, when no other extra cell or separator is close).

On the run (`c/mrare.cpp`, `stagerun/mrare.txt`, trusted): to 5·10^9 steps the left side is in the closed set at all
9,392,256 events tested, and **all 84 rare events start from a left side with no extra cell**.

So what is missing is a statement about time, not about shape: after each rare event the extra cell is gone before the
next one. That compares the left counter with the counters on the right, and it fails for some tapes of the same shape.
Patterns for each side separately do not seem able to express it.

**The gap between rare events against the life of the extra cell (24 December 2026, tested, not proved).** Some rare
events follow each other after one or two events. Those lie inside a visit to the left side, which halts only at
`10 1111`, so they can be left out. `py/mtop.py` lists the others, the outermost ones. It does visits by the table above and
runs of events at one cell by the chain law, and it agrees with a run cell by cell over 10^8 steps (45 outermost events).

The outermost rare events form a cycle. Once in each round (type A) the right side is `011000101` and then blank, two cells
further to the right than the round before, and the left side starts with s^5 1 s 0 1 s^n (s = `1010`, digits
0 = `010`, 1 = `110`, 2 = `100`). Then comes one with a fixed right side of 44 cells (type B), and in some rounds one or
more others (type x). In 480 rounds (`stagerun/mtop.txt`, trusted):

- there are 1,071 such events, and **all of them start from a left side with no extra cell**;
- the extra cell is seen only between a type B or x event and the next type A event. It is gone after 2 visits in 431
  of 480 rounds, after at most 20 in 478, and after 140 and 4,670 in the other two;
- the gap before type A grows with n: 2·10^5 visits in round 20, at least 10^25 from round 100 on and at least 10^92
  from round 440 on. The extra cell came closest in round 4 (5 visits of 36); in round 75, where it lasted 4,670 visits,
  the gap was 10^34.

The extra cell lasts long only if many digits 2 follow it directly, and in late rounds the words between long runs of s
are mostly single digits. So a failure looks less and less likely, but this is no proof.

**The law of one round (24 December 2026; proved in Lean 25 December).** Let V be one visit to the left side (the table above) and
let HEAD y be the left side at a type A event, HEAD = s^5 1 s 0 1. Then

- the left side at the type B event of that round is V³(y): exactly three visits;
- the left side at the next type A event is HEAD V³(`10` V³(y)): `10` in front, and three visits.

So with z = V³(y) one round is just **z → V⁶(`10` z)**, and everything else in the cycle is fixed. The follower `py/mtop.py`
does this in every round from 5 to 480 (475 times each half, `stagerun/mround.txt`, trusted). The run of s in front of z doubles
the visits at each s, which is where the huge gaps come from.

**Proof (`lean/MRound.lean`, kernel).** Count a visit to y as one move. Then a round is the same list of moves for every y: 1,253
steps and three visits from type A to type B, then `10` joins y, and 1,147 steps and three visits to the next type A.
The machine is run on the known cells only (`osteps`) between the visits. The rules for one visit are proved as well,
for any tape behind the cells they read, and `visit` computes them on words. With `next` = `10` in front and six visits, and
the left side `10011010100101` in the middle of round 5 (reached from blank tape):

- `not_halts_of_orbit`: if `next` can be repeated for ever, this machine never halts from blank tape;
- `halts_of_orbit`: if a round comes to `halt`, it halts.

One case is left out: at `10 11111` the function `visit` gives no answer. It has not come up. So the whole question is now about `next`,
a map on words of 0 and 1 with no head and no right side.

What it says about halting:

- In every test a visit halts only when an extra cell from one round is still there as a later `10` comes in. If all extra cells are gone after the
  six visits, the next round starts clean again.
- The `10` runs over s, 0 and 1 until it meets a 2, and then over the 2s that follow. The number of visits it needs is at
  most reach(z) = the largest 3^(digits) / 2^(number of s) over the cells it runs over (at least 1; no exception among
  all plain z up to 28 cells). **So, if that bound holds in
  general, reach(z) ≤ 6 is enough for a round.**
- Following the law alone up to round 2,500, reach(z) is above 6 only in round 11, where the extra cells were gone in time all the
  same. From round 501 on it is at most about 2^-333, from round 2,001 on about 2^-2,915: trouble needs a word of digits about
  0.6 times as long as the run of s in front of it, and the words there are a few digits long.
- The law without its timing is not enough. If the numbers of visits between two `10`s may be chosen freely, a plain
  side of 46 cells halts (`py/mround.py free`; also run cell by cell; visits 613, 531, 74, 3 and then the halt). So no closed set of left sides can do
  without the count of visits.

What is left is a proof that `next` never halts, for instance of reach(z) ≤ 6 for ever (with the bound itself). That needs a
bound for the digits that come up from deep in the left side when a run of s is used up. They look random, as in a Collatz-like problem.
- Why D never reads 1 with a 1 to its left (millions of times per 10^8 steps): a local invariant that no CTL window
  up to 8 cells captures; it should follow from the decoded layout.

## One round is one map on a word (25 December 2026)

`lean/Push.lean` proves a short form of the whole run (an instance of `tools/lean/TM/Push.lean`, which covers the 13 open
machines with the same six table entries up to names and mirror; kernel only). Between rounds the tape is a word y on
the right of the head, then the cells 0, 0, 1 going away from y with the head on the second in state C, and blank beyond. One round is

    y  ->  V(10 y)

where y is read away from the head and V is one visit: the head starts in state E on the 0 next to the word and comes
back out over that 0 in state D. The run gets there at step 13 with y = `1`. **The machine never halts if every
round's visit ends (`not_halts_of_rounds`), and halts if one of them halts (`halts_of_round`).** This replaces no open
question: whether the visits always end depends on what comes up from deep in the word.

`tools/py/bbtools/push.py` follows the rounds with many visits at once: 8,000 rounds, more than 10^4794 steps, no halt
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
`python3 -m bbtools.tokens tail 1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB--- 600`): the front reached the last block in 238 rounds, each time with at least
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
  block, all but its last 1 to 5 digits, with random strings of the kind that a stop needs. In 106,740 rounds nothing stopped.
- **The earlier blocks may matter.** With every block overwritten in the same way there was no stop in 51,450 rounds (but
  sibling machines did stop). The
  run never makes such words freely: its earlier blocks were left by the counts of the rounds before.

So the likely route to a proof compares each round with the round before it, place by place, and needs no statement about how the
digits of the last block are spread. A first attempt on `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---` (all pairs and triples of small counts
that consecutive rounds could bring to one place) did not work: the set reaches stops, by combinations not seen in
real runs. A proof has to remember more of the earlier rounds.

Reproduce: `cd tools/py && python3 -m bbtools.token_weights hostile 1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB--- 25` (also `inside`, `weights`).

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

Reproduce: `cd tools/py && python3 -m bbtools.front_end near 1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB--- 1500` (seconds; also `weight`, `write`).

<!-- end sweeper end -->

### The low ends of the word (27 December 2026)

**Computed, not proved** (`tools/tail-check/`, with the method and all 11 machines). An exhaustive check of the low ends of the word, with the digits farther up left free, does find ends that stop the program here, even with the
number of visits within 1% + 1 of its expected size: after 4 rounds in a row whose front gets down to the same low level. The run is not known to do
that. For seven of the 11 related machines the same check finds no stop; for this one a proof has to know more about the digits.

## Scripts

- `c/cross.c`, `c/longrun.c`, `c/d1ev.c`, `c/vislaws.c` (as in 1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---).
- `c/mcell.cpp`: which rule of `lean/MCell.lean` or `lean/MSweep.lean` applies at every event of the run (5·10^9 steps:
  about 100 s);
  `py/mcell_stages.py`: the same at the changes of stage (`ST=60`: about a minute).
- `c/mpair.cpp`: tests the candidate pair of patterns on the run and on random members (the log: first two lines of
  `mpair 5000000000 1000 1000000`, last line of `mpair 1000 1000000 20000000`).
- `c/mpair_aut.cpp`: the same test for the tighter pair (a minute; the log: `mpair_aut stagerun/mpair_left.aut
  stagerun/mpair_right.aut 5000000000 5000000 20000000`).
- `c/mrare.cpp`: extra cells on the left at the events of the run, and the member of the tighter pair that halts (under a
  minute; the log: `mrare stagerun/mleft_plain.aut stagerun/mleft_closed.aut 5000000000`, then with the two sides above and
  10000 steps).
- `py/mtop.py`: the outermost rare events, their gaps and the life of the extra cell (`run 480`: under two minutes;
  `check 100000000`: half a minute; the log holds the first and last lines of the
  one, rounds 44 and 75, and the other).
- `py/mround.py`: the law of one round, against the follower, alone, and what the extra cells need (the log: `check 480`,
  `far 2500`, `life 28`, `free`; two minutes at most each).
- `py/msweep_gen.py` writes the word lists and the certificate of `lean/MSweep.lean`, or checks them (a second).
- `py/make_lean.py py/lean_config.json lean/` (from this folder; the config holds the renaming) writes
  `lean/VisitL.lean`, `lean/VisitR.lean`, `lean/Counter.lean`, `lean/Stream.lean`; `py/rows.json` holds the rows.

## Earlier notes

- `bbtools.macro` with blocks of 3 / 6 cells needs one macro step per about 3 / 6-7 steps over 10^7 steps;
  `bbtools.cycles` (k = 4) finds no linear cycle in 10^7 steps; CTL windows up to 8 cells do not close (group scan).

## First look

Growth class **fixed/fixed** (left: fixed, exponent 0.074; right: fixed,
exponent 0.082). After 1,000,000,000 steps: 239 cells visited (46 left of the
start, 192 right), 103 ones.

## Pages

- [`pages/holdouts/1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---/explainer.html`](../../pages/holdouts/1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---/explainer.html)
- [`pages/holdouts/1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---/proof-status.html`](../../pages/holdouts/1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---/lean/check.sh
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same tapes at another pace (observed, not proved).** Leave the states aside and compare only the tape and the place of the head. Then a large part of the first 10^7 configurations of this machine are configurations of the machines below, in the same order and up to the end of the run. The steps at which they occur differ, the tables are not renamings of each other, and equal tapes with different states may be continued differently, so this does not tie the halting questions together.

- [`1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---`](../1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---/README.md) (in a mirror): 9,285,736 configurations, the last at step 10,000,000 here and step 9,285,895 there

<!-- end of related machines -->
