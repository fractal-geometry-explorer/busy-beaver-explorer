# 1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB

bbchallenge id 56057. One of the six-state holdouts whose halting from blank tape is open. Family: **binary counter moving a marker through a word**.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LC |
| B | 1LA | 1RE |
| C | 0RD | 0LA |
| D | --- | 1LB |
| E | 1LD | 0RF |
| F | 0RE | 1RB |

## What it does

Each time the head, in state C, is at the left end reading `0 1 0` (an **overflow event**), the tape from the head on
is `C>0 (1 0)^z W` with W a word of odd blocks of 1s separated by single 0s. Read in pairs of cells (`1 0` = digit 0,
`1 1` = digit 1) the tape is a string of binary digits, and `(1 0)^z` is a run of z zero digits.

**Two counters on one clock.** Between two events the head shuttles around a point near the left end of W. Each
shuttle (a *tick*) adds one to a binary counter L on its left (the z digits of the prefix, written in pairs of cells
`0 0` / `1 1`, least significant digit next to W) and one to a binary counter R inside W (its least significant bit
next to the shuttle point): the turning points of the head left of the point follow the ruler sequence of L and those
right of it the ruler sequence of R. An event is an overflow of L: L has counted 2^z ticks, it is reset and gets one
more digit (z -> z + 1).

**The overflow law.** So at each event R has gained exactly 2^z. In W the bits of R sit at fixed digit positions
(slots), mostly 3 digits apart (`11b`, b the bit), with a few separating stretches between them. Running one event
again with every z from 0 to 16 (`py/overflows.py slots`) shows it directly: the next event has W changed by exactly
one binary carry that starts at slot z (digits p1 < ... < pk, 1 -> 0 at all but the last, 0 -> 1 at the last). In the
run, 55 of the 106 pairs of consecutive events up to 2·10^9 steps are such carries (`py/overflows.py check`); the
others are the restructures and the carries through the separating stretches just after them, which also rewrite
some separator digits.

**The marker.** Late in an epoch only the top bits move: W = P `111110` (`110`)^b `111`, where `110` is a 0 bit,
`111110` is the single 1 bit of the high part (the **marker**, cells `1^11 0`) and `111` is the end. Each event moves
the marker one block right (b -> b − 1), and the gap between events obeys **D' = 2D + 2** exactly (all 23 pairs of
consecutive marker moves in the first 5·10^10 steps).

**Restructures.** When R overflows (the marker meets the end) the word is rebuilt and z starts again. Started from one
event with different z, the restructure comes after the same number of steps for every z large enough, so it is
triggered by R, not by L; what it writes depends on z (L's digits are copied into the new word). In the first 10^11
steps the last three restructures came at steps 17,682,600 (102 digits), 5,745,422,543 (131) and 49,800,461,566
(163). At step 96,162,430,390 the run is at z = 30 with 192 digits.

**The accelerated run.** At a *tick start* the head, in A, reads 0 at the shuttle's base cell and turns right onto a
1. From one tick start to the next only the digits of L (cell pairs left of the base) and of R (single cells right
of it, with dead stretches between them) change, each by one binary increment, and the tick costs G(k) steps left of
the base plus F(j) steps at or right of it, k and j the carry lengths. `py/accel.py` learns the digit positions and the
two cost tables from directly simulated ticks, applies runs of ticks whose carries stay inside the known digits
arithmetically, and simulates everything else (new digits, overflows of either counter, rebuilds) cell by cell; every
directly simulated tick is checked against the cost tables. It gives exactly the events of the direct run to 2·10^10
steps (`py/test_accel.py`), and in 85 seconds reaches 1.6·10^45 steps: 842 events, 23 rebuilds (the last at
1.47·10^42 steps), W grown to 782 digits, 8,416 cost checks with no mismatch, and no halt.

**The right end.** The machine halts only in D on a 0. D is entered by C0 = 0RD, onto the cell A1 = 1LC has just
written (C is entered only by A1), so on a 1, and by E0 = 1LD, back onto the cell E came from; that cell is a 0 only
if E came by F0 = 0RE. So the machine halts exactly when F reads two 0s in a row, `F>0 0`. Inside the word W blocks
are separated by single 0s, so on the right sweep this happens at the end of the tape: the sweep must reach blank
tape in state F. On a block of 1s the sweep cycles E -> F -> B -> E (E1 =
0RF, F1 = 1RB, B1 = 1RE), so a sweep entering the last block in E halts at the end of the tape exactly when the block
has length 1 mod 3 (`lean/Edge.lean`, `lean/EdgeHalt.lean`). In the accelerated run to 1.6·10^45 steps the head reaches
blank tape at the right 83 times, always in E (24) or B (59), never in F; each epoch does it three times, in E and
then B at the first overflow of R and in B at the rebuild, with the end of the tape `...011011011011`,
`...110110110101` and `...101101101101`.

The machine halts only in state D reading a 0. From configurations of the same shape with random short words it often
halts within a hundred steps (`D>0 1` at the right end), so non-halting depends on the words the run writes.

**The right end as a residue (8 December 2026).** Let k be the number of trailing 1 digits of W at an event. The last
block of the tape is then 2k cells long, so a sweep that reaches it in E halts exactly when **k = 2 (mod 3)**
(`edge_stops`); the sibling `1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC` has the same condition through its
`halts_iff_edge`. In the accelerated run k mod 3 is never 2: over 1,280 events to 1.5·10^67 steps (29 rebuilds) k is
3, 4, 6 or 7 (once 1, at the start). Within an epoch k cycles: 3 during ordinary carries, +3 for each top bit of R
that joins the end, then 4 after R overflows (the end is visited in E, then B), then 3 after the rebuild (visited in
B). `py/endres.py vary` replaces the trailing run by k' = 1..9 at every event whose transition visits the end and runs
to the next event exactly (`c/evsim.c`): once the tail has at least 3 slots `1 1 b`, the outcome depends only on
k' mod 3, namely 0 -> R overflow -> k = 4, 1 -> rebuild -> k = 3, 2 -> halt at that visit (every such event to
3·10^9 steps; the sibling gives the same table to 2·10^9 steps). Re-running the event before the rebuild of step
17,682,600 with z = 10..21 or with 0 to 10 tail slots, the rebuild always writes k = 3; only its length changes
(doubling per tail slot). So non-halting at the right end reduces to three statements about the tail of W: the end is
visited only at R's overflow and at the rebuild, the rebuild writes k = 3, and a carry into the end adds a multiple of
3 to k (true while the last slots are three digits apart; in early epochs, with tails like `1 0 1 0 1 1 1`, one
carry took k from 3 to 7). The number of standard slots left at the end by each rebuild falls by 2 every two epochs
(17, 17, 18, 15, 16, ..., 7, 8, 5, 6 at the rebuilds from 1.8·10^7 to 1.5·10^67 steps), so in about six more epochs
the tail will be short; that is where the third statement has to be checked again.

**The tail runs out (9 December 2026).** Continuing the accelerated run from the last event before 1.5·10^67
(`py/tailext.py`, longrun job `1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB-tail-ext`; summary in
`runs/tail_ext_1e127.txt`) shows the prediction coming true sooner than six epochs, and **the second statement is false
as stated**:

* The rebuild at **5.554·10^73** steps (epoch 31) leaves no standard slot at the end: W ends
  `...1100011011011000110111111111`, so it writes **k = 9**, not 3. That is still 0 mod 3, and the epoch goes on
  safely: k = 9 -> 4 (R overflows) -> 10 (a carry adds 6) -> rebuild at **2.023·10^91** with k = 3.
* Epoch 32 (2.0·10^91 to 1.74·10^106): k = 3 -> 6 -> 7 -> 3, the end visited 6 times in E or B; the rebuild at
  **1.741·10^106** visits the end 7 times (E, B, B, B, E, B, B) and writes k = 3 with a new kind of tail,
  `...110111011010101101010111`, like the irregular tails of the early epochs.
* Epoch 33 (to **1.275·10^127**): k = 3 throughout, the end visited once, in B, at the rebuild, which writes
  `...1101101010110111`.

Over the 1,155 events of this stretch k is 3, 9, 6, 4, 10 or 7, never 2 mod 3, and the right end is reached 14 times
(from 2·10^91 on, where the arrivals were logged), 4 in E and 10 in B, never in F. So to 1.275·10^127 steps the
residue argument holds, but not for the reason given: the rebuilds do not always write k = 3, and carries into an
irregular tail add 6 as well as 3. Re-runs of the 1.5·10^67 word with its last 6, 5 or 4 standard slots deleted by
hand (an artificial word, not one of the run's) show what is at stake: with 6 deleted, k becomes 5 during the epoch
and the machine **halts** at the next R overflow, about 1.7·10^72 steps later; with 5 or 4 deleted it survives two
rebuilds. So non-halting now depends on which irregular tails the rebuilds actually write, not on a fixed tail.

From epoch 34 (1.275·10^127) the tick bases alternate between two cells several hundred cells apart (one regime lasts
about 10^10 steps, the other 10^7), which `py/accel.py` cannot jump: it makes about one event per minute, each event
twice as long as the one before. In epoch 32 the left counter also holds a counter of its own (one tick of about
4·10^7 steps per event), which is why `py/accel.py` now steps long direct stretches in C (`c/accel_fast.c`; the
certificate `lean/cert.txt` comes out byte-identical) and `py/tailext.py` allows direct ticks of up to 1.5·10^8 steps.
The run is continued with the sibling's exact engine `tools/py/chain2/chain2x.cpp` (left side memoised hashlife style,
right side as transducers; every assumption checked), which needs no tick model: run from blank tape it gives the same
tape as `py/accel.py` at every common event (545 events to 10^40, and all 988 overflow events it logged between
2.2·10^71 and the rebuild at 1.275·10^127), and it reaches 10^40 in 19 s and 1.275·10^127 in about 30 minutes. Entering
epoch 34 it ran out of memory on a 15 GB machine, and with lower memory caps it made no progress there (job
`1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB-chain2x`, stopped). See *Nested bases* below.

**Nested bases (10 December 2026).** The stall at 1.275·10^127 is not two bases taking turns but bases that nest.
From the event at 1.275·10^127 (z = 44): 2^13 ticks at base 163, then 2^10 ticks at base 349, then 163 again (a
*cycle*, about 1.25·10^6 steps; cells counted from the event's left end). About 2^33 cycles later a second pair takes
over, 2^15 ticks at 817 and 2^8 at 1011 (2.9·10^6 steps a cycle), for about 2^22 of its cycles (1.2·10^13 steps), and
then (163, 349) comes back: a level-3 cycle of about 1.08·10^16 steps. Seen from one return of a pair to the next, the
cells inside come back unchanged and again only two binary counters move, so the same model as `py/accel.py` applies
one level up, and again one level above that.

`py/nest.py` (with `c/nest_fast.c`) is `py/accel.py` generalized to *anchors*: a base is a leaf anchor, and a pair
(X, Y) of anchors occurs when X occurs after Y has occurred since its own last occurrence. Every anchor has two
counters (digit pairs left of it, single digits right of it), a cost C + G(k) + F(j) per tick, tables learned from
directly run ticks and checked on every later one, and batches of ticks applied arithmetically. A tick of a pair is
run by running X's regime (batched) until Y occurs and then Y's until X occurs, recursively, so each level batches the
one below. The levels are found as the run goes: a long leaf tick with another frequent base gives a pair, and a tick
that cannot be finished (an unknown phase) is driven by a nested search until the anchor comes back. While a tick is
measured, batches inside it keep off that anchor's own digits, so every step its tables count is taken in C. Before
any batch the cells around the anchor's digits must be as at its last measured tick, and a batch writes only the
digits its carries change.

Checks. From the 1.275·10^127 event its tape equals plain C simulation (`tapeat`) after exactly 7,777,777,777,
10^10, 123,456,789,012 and 3·10^11 steps; with anchors limited to level 2 (`NEST_MAXLEVEL=2`) it gives the same tape
as with level 3 after 5·10^16, 3.3·10^17 and 10^18 steps; and started from the event at 1.497·10^67 it reproduces all
1,154 events of `runs/tail_ext_1e127.txt`'s run to 1.275·10^127 exactly (step, z and W), through the two-pivot epoch
32 and the rebuilds. (A first version failed that last check at one event late in epoch 33: a batch rewrote digit
cells beyond its carries that no longer held digits. Batches now write only the digits that change.)

**The run continued (10 December 2026).** From the 1.275·10^127 event (longrun job
`1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB-nest3`, about an hour on one core; summary in `runs/nest_from_1e127.txt`):
epoch 34 ends with a rebuild at **3.562·10^146** steps (z = 470, W grows from 2460 to 2933 digits), epoch 35 with a
rebuild at **9.074·10^182** steps (z = 490, W 3425 digits). Over the 918 events k is 3, and 7 once (after R's overflow
in epoch 35); the right end is reached 4 times, in E, B, B at the first rebuild and in B at the second, never in F. So
there is **no halt in 9.07·10^182 steps**, and the right-end residue stays off 2 mod 3 through two more epochs. Both
rebuilds wrote the tail `...0110111` (k = 3). A run made before the last fix to the batches agrees with this one at all
377 events it shares (to 2.1·10^131).

**Through epoch 36 (11 December 2026).** Epoch 36 stopped that run because the nesting goes deeper and the bases
move. At its start the pair (879, 699) (in coordinates with the rebuild's first cell at 0) is itself paired with a base
near 1405, and that level-3 anchor with a base near 1669: every 2^6 turns of the level-3 pair the head spends 10^10
steps or more far to the right. There the counter of each level is the upper digits of the counter one level down, so
the fence (a batch may not carry into the region whose steps an enclosing measured tick is counting) stopped the level
below from batching at all; and from one level-5 cycle to the next the second base of a pair moves by a few cells
(310, 300, 308, 298, ...), so every anchor built on it dies. `py/nest.py` now has four more rules (see its
docstring): a long tick inside a *pair* spent at another base makes the next level; every anchor learns from its own
measured ticks how many of its steps fall left and right of each enclosing measurement's bounds, so its batches can
carry into those regions and report the steps there (the fence is kept only where these are not known yet); a leaf
that gets stuck before its first batch is skipped; and a nested drive that finds only dead anchors gives up so the
structure is found afresh. The longrun driver also saves the whole configuration every 10 minutes between events
(epochs now go a long time without one) and takes an exact integer step bound (a float bound of 10^300 had clipped
the batches long before the run reached it; the run passes 1.8·10^308).

Re-run from the 1.275·10^127 event (longrun job `1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB-nest5`, under 2 hours on
one core; summary in `runs/nest_from_1e127.txt`), it reproduces all 918 events of the earlier run exactly (in 20
minutes instead of 55) and goes on through **four more rebuilds: at 3.879·10^203 (W 4066 digits), 7.960·10^255
(4713), 5.411·10^287 (5517) and 4.141·10^347 steps (6346)**. Over the 3,865 events k is 3, 4, 6 or 7 (3 at every
rebuild), never 2 mod 3; the right end is reached 14 times, in E or B, never in F. So there is **no halt in
4.14·10^347 steps**.

The epoch that starts at 4.141·10^347 stops it again, at z = 33: three pairs take turns there (near cells -5823/-6051,
-5289/-5005 and -7599/-7413, in the run's coordinates), and their bases move by two cells between cycles, so the
anchors keep dying and being rebuilt (about 10^94 steps in three minutes, not enough). A cycle of three pairs, and
bases that drift, are the next things to handle; the configuration there is in the project files
(`alt-counter-1RB1LC/cfg_4.14e347.txt`).

The model is machine-specific in its counters: binary digits, pairs on the left and single cells on the right, and
this machine's tick start (A reads 0 and turns right onto a 1). The anchors, their nesting, the measured ticks and the
fences do not depend on the machine. To use it on another holdout whose run is counters around bases, change `M`, the
tick-start test in `c/nest_fast.c` and the digit encoding in `measured_tick`/`batch`.

## A round from rebuild to rebuild, computed directly (27 December 2026)

`py/rounds.py` computes the word after a rebuild from the word before it, without running the steps between and without
a tick model. It is the block method of the sibling `1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC`: cut the tape at the
start of every run of 1s; as long as the head comes back in C, each part turns an eventually periodic word of states
into another one, and big integers give the cells of every part at the moment of the rebuild.

**The table is the sibling's in disguise.** C is entered only by A1 = 1LC, so it has a 1 on its right, and on a 0 it goes
0RD, 1LB, 1LA: in effect C0 = 1LA, as in the sibling. The other difference (E and F change roles in E0 and F0) lets a head
leave a run on the left in B; it then comes straight back in E. With these two rules every run of odd length tried
(1 to 15, under 40 words of states) keeps to the protocol. The left end sends the head on in B every time, and after
the n-th time its cells are the binary digits of n, each written twice, then `0 1`.

**Check.** From the cut `0 0 V` at step 161,244 the first four rounds give the V of the plain run at steps 8,516,391,
12,449,298, 17,682,485 and 5,745,421,968. That is the rule for a restructure that was missing, as a computation: what
the rebuild writes depends on the binary digits of the number of sendings.

**Where it stops.** 13 rounds take a second. In the 14th the way back of the head, run cell by cell, does not end within 4
million steps: the head turns back inside old digits and a new counter starts on top of them, which overflows and
restarts again and again. These are the nested bases of `py/nest.py`. In the sibling this has not happened in 52 rounds,
which is why the same rule reaches 10^144000 steps there and gives no new bound here. To go on, a counter on top of old
digits would have to become a block of its own.

## Status

Open. Proved in Lean (kernel): the halting configurations, no halt in 10,000 steps, and the right sweep through the
last block (halt at the end of the tape exactly for length 1 mod 3 when entered in E); with `native_decide`: no halt
in 10^7 steps, and, from a certificate accepted by a checker whose soundness is kernel-checked, **no halt in
1.2·10^70 steps** (`lean/Long.lean`). Computed (trusted C and Python): no halt in 10^11 steps, and with `py/nest.py` none in 4.14·10^347 steps; the overflow events and
their carry law as above; the accelerated simulator agrees exactly with the direct run to 2·10^10 steps. Not proved:
any of the counter laws for all parameters and all words (the certificate checks each tick shape only for the layouts
the run actually meets), and the question.

## How far it was run

Accelerated, nested anchors (`py/nest.py`, exact; checked as above): from the 1.275·10^127 event to
**4.141·10^347 steps** (the rebuild that opens the epoch after the fourth new one), no halt.

Proved in Lean (`lean/Long.lean`, `native_decide`): 12,198,487,909,209,082,368,679,859,826,732,096,416,911,140,917,107,868,
420,374,132,270,946,987 ≈ 1.2·10^70 steps without a halt. Accelerated (`py/accel.py run 1e70`): to 1.2·10^70 steps
in 9 minutes, 20,226 batches, no halt. Direct C simulation to 10^11 steps
(z = 30, the fourth recorded epoch). With the marker law (`py/overflows.py
predict` on the events of an epoch whose marker is in the periodic tail) the end of an epoch can be placed exactly
from its last two events, since each further event is one doubling (D' = 2D + 2); the restructure itself is not
predicted, so the macro run stops at the end of the current epoch.

## A long proved run (27 December 2026)

**No halt in the first 2^6,000 steps** (more than 10^1,806), proved in Lean with `native_decide` (`runs_far`, `lean/LongRun.lean`, 5 minutes,
1 GB). Computed runs had reached 4.14·10^347 steps, and Lean 1.2·10^70.

The program is `tools/lean/TM/Stream.lean`. It works for any machine and is proved in the kernel; nothing about this machine is given to it. It
cuts the tape into blocks and looks at the states in which the head crosses each cut.

- A half of the tape gets a list of crossings "in with state q, back with state t", a *stream*, and a block turns its stream into the stream
  for the cells behind it. Streams repeat, so they are kept as shared terms with powers, and 2^k equal crossings cost about k terms.
- Which answers come back is guessed from earlier crossings at the same block. A wrong guess costs time only: the program puts the head where
  the guess first fails and goes on from there.
- When the two halves have answered each other in a cycle, the cycle is repeated as often as both sides allow, at once.

This is a bound. Whether the machine ever halts stays open.

## Similar tapes: a halt comes early or not at all (28 December 2026)

`tools/lean/stream/many.sh` starts the stream program of the section above from any tape. So one can ask which tapes like those of this machine halt.
The program first got stuck on most of them: a short cycle that goes round once or twice inside a longer one made it forget the longer
one. With that mended (`TM/Stream.lean`, `loop`) it finishes 39 of 40 test tapes instead of 5. The tapes come from `py/similar.py`:

| tapes | followed to | halt | no halt | undecided |
|---|---|---|---|---|
| `0 0 V`, V of 3 to 20 random runs of 1, 3, 5, 7, 9 or 11, then a 6 | 2^300 steps | 40 | 2,107 | 2 |
| the machine's own rebuilds, a random number of the right length in the left counter | 2^400 steps | 0 | 991 | 12 |

**All 40 halts come within the first 2^17 steps**, and a plain simulator finds the same 40. (The counts are from an earlier sample of the same kind, so the commands below give slightly other numbers.) After that nothing halts. The rebuilds come at exponents that grow by a factor
of about 1.3, so each surviving tape goes through ten or so more, some 20,000 rebuilds in all, without a halt. If each had the same chance to
halt, that chance would be below about 1 in 7,000. The tapes grow with every rebuild, and the halts we saw need short ones. So this machine probably never halts.

This is an estimate from other tapes, not a proof. For the sibling `1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC` tapes chosen on purpose do halt
late (see its README), and here too nothing shows that the run's own words keep away from such tapes.

```sh
python3 holdouts/1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB/py/similar.py random 2149 | tools/lean/stream/many.sh 1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB 6 8 300 8000
python3 holdouts/1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB/py/similar.py real 100 | tools/lean/stream/many.sh 1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB 6 8 400 12000     # about 20 minutes each on one core
```

## Damaged tapes: a halt can take longer, but it stays tied to the damage (28 December 2026)

The tapes above start with short counters. A harder test (`tools/c/damage.c`, as in part 4 of `holdouts/SHAPE_SCREENS.md`): stop the machine at a random
step t, flip one to three random cells, and follow the tape for 2^200 more steps. Now halts come later than step 2^17:

| t | tapes | halt | last halt | no halt in 2^200 steps | undecided |
|---|---|---|---|---|---|
| 10^5 to 10^6 | 800 | 152 | after 2^27 steps | 646 | 2 |
| 10^7 to 10^8 | 320 | 63 | after 2^34 steps | 252 | 5 |

A typical t is 2^19 in the first row and 2^26 in the second. So the last halts come after about 2^8 t steps in both, within the next few rebuilds, and none of the 898
tapes that got past that halted on the way to 2^200 steps. A shorter test, which stops at 100 t, sees halts up to its end and cannot tell whether they
go on. **The damage halts the machine within a few rebuilds or not at all.** A plain simulator, run for 3·10^8 steps on 200 of these tapes, finds the same 37 halts.

The same test on eight other machines whose chance of a halt was not known (t from 10^5 to 10^6):

| machine | tapes | halt | log2 of the step of the last halt | no halt in 2^200 steps | undecided |
|---|---|---|---|---|---|
| `1RB1RE_1LC1RD_1LA1LC_0RA0RB_1RF0LE_1RA---` | 280 | 23 | 16 | 257 | 0 |
| `1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---` | 280 | 23 | 19 | 257 | 0 |
| `1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD` | 280 | 24 | 17 | 256 | 0 |
| `1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF` | 280 | 24 | 16 | 256 | 0 |
| `1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---` | 250 | 23 | 20 | 143 | 84 |
| `1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LD---` | 250 | 62 | 21 | 0 | 188 |
| `1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA---` | 250 | 118 | 21 | 0 | 132 |
| `1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---` | 250 | 8 | 18 | 0 | 242 |

Undecided tapes are those on which the program found no more jumps; half of them had passed 2^70 steps or more. No halt came after 2^22 steps on any of the eight machines. All counts are in
`runs/damaged_tapes.tsv`. This says how the machines treat a damaged tape. It is not a proof for the real one.

```sh
gcc -O2 -o damage tools/c/damage.c
./damage 1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB 100 1 1e5 1e6 | tools/lean/stream/many.sh 1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB 6 8 200 6000     # about 2 minutes
```

## What is established

**Proved in Lean, kernel only** (`lean/Blank.lean`): the halting configurations (`step_none_iff`); no halt in 10,000
steps (`blank_runs_kernel`).

**Proved in Lean, kernel only** (`lean/Edge.lean`, generated by `py/gen_edge.py` with `bbtools.symtm`, and
`lean/EdgeHalt.lean`): `sweep`, E> `(111)^n` -> `(011)^n` E> for any tape; `edge_stops`, a last block `1^(3n+1)`
entered in E ends in D on a 0, which halts; `edge_B_runs` and `edge_E_runs`, lengths 3n + 2 and 3n + 3 turn back in A
or D on a 1.

**Proved in Lean with `native_decide`**: no halt in 10^7 steps (`blank_runs_native`).

**Proved in Lean, kernel only** (`lean/Tick.lean`, generic over the machine, and `lean/Cert.lean`): the certificate
checker is sound, `checkCert_sound`: if `checkCert s = some N` then `steps N init = some c` for some `c`. See *The
certificate* below.

**Proved in Lean with `native_decide`** (`lean/Long.lean`): the certificate `lean/cert.txt` (770 KB, 60,256
operations, made by `py/accel.py cert 1e70`) is accepted, `cert_ok`; so `runs_N`, a run of N ≈ 1.2·10^70 steps from
blank tape; `no_halt_within`, every run of at most N steps is defined; `halt_late`, a halt, if any, comes after more
than N steps. The evaluation trusts Lean's compiler (`check.sh` compiles the checker to a shared library with the
toolchain's C compiler and loads it, about 4 minutes); the axioms are the usual three and the `native_decide` one.

**Computed** (trusted C): no halt in 10^11 steps (`tools/c/tmrun.c`; 385 cells, 312 ones). All 144 overflow moments
of the run have the shape `(1 0)^z W` with W of odd blocks; z rises by one between them except at 16 restructures.

**Computed** (Python, `py/overflows.py`): the carry law at 55 of the 106 event pairs to 2·10^9 steps; the slot map of
one event for z = 0..16; 96 carries among the 162 event pairs to 5·10^10 steps; the gap law D' = 2D + 2 at all 23 pairs of
consecutive marker moves to 5·10^10 steps.

**Computed** (Python, `py/test_accel.py`): the accelerated simulator gives the 126 events (C at the left end on a 0)
of the direct run to 2·10^10 steps exactly, with the same step counts, z and W.

**Computed** (`py/accel.py run 1e45`): the right end of the tape is reached 83 times in 1.6·10^45 steps, never in F.
(The tick model of the simulator is no longer needed for the step bound: the Lean checker checks every tick shape the
certificate uses.)

**Heuristic**: the two counters on one clock (from the ruler sequences of the head's turning points); random words of
the same shape halt quickly.

**Open**: the tick in shift rules for all layouts, the restructure rule, why the run's words are safe, and the question.

The closed-tape-language search (`bbtools.ctl`, K up to 6) does not confine the halt to an edge: it allows `D>0 1` with
blank beyond, one cell from the right end.

## The certificate

Lean cannot run 10^70 steps one at a time, so `py/accel.py cert` writes a certificate and `lean/Cert.lean` checks it.
The configuration is kept as two lists of cells. An operation is `D n` (n plain steps), `L`/`R` (a new layout of the
left or right counter: gap lengths between the digits) or `B d` (d ticks of both counters at once). Most of the run is
in the 20,226 batches; the plain steps between them are the overflows, new digits and rebuilds.

To accept `B d` the checker trusts nothing from the simulator:

1. The head must be on the base cell, a 0, in state A. The left list is cut by the layout into a first gap and digit
   pairs (`00`/`11`) with their gaps, the right list into a first gap and single digits with their gaps; the cut is
   confirmed by rebuilding both lists from it. This gives the counter values a and b.
2. A tick is three visits: right of the base cell, left, right again (arrivals at the base cell in `(A,1)`, `(E,1)`,
   `(A,0)`). The checker runs the left part for every carry length k on a window holding only the first k + 1 digits
   of L and their gaps, and the right part for every carry length j on a window with the first j + 1 digits of R. A
   window run fails if the head would leave the window, so its result holds whatever the rest of the tape is
   (`wrun_sound`). Each part must arrive at the base cell in the same states as a reference tick and end with its low
   digits incremented; G(k) and F(j) are the step counts it took. Results are cached while a layout keeps its first
   blocks, so each carry length is checked once per layout.
3. `TM.side_sound` puts the two parts together into a whole tick, `TM.tick` turns the checks into "from any a, b
   (with no carry out of the known digits) one tick adds one to both in G(tz1 a) + F(tz1 b) steps", and `TM.batch`
   into d ticks in `csum G a d + csum F b d` steps, where `cnt a d k = (a+d+2^k)/2^(k+1) − (a+2^k)/2^(k+1)` counts
   the values with k trailing ones.

## Open questions

* Prove that the right end is never reached in F (see *The right end as a residue* and *The tail runs out*): the last
  block must have length 0 or 2 mod 3 whenever a sweep enters it in E. Up to 5.5·10^73 steps the rebuilds wrote the
  fixed tail `(110)^m 111` (k = 3); since then they write irregular tails (k = 9 once), so a proof needs the rebuild
  rule for the tails it can produce, not a statement about one fixed tail.
* Decode one tick (a sweep of L's last digit and R's last bit, then the carries) as shift rules and prove them in
  Lean; that would make the overflow law a theorem `(z, R) -> (z + 1, R + 2^z)` for all z.
* The restructure: `py/rounds.py` computes it for the first 13 rounds. Missing: a rule for the counters that start on top
  of old digits on the way back (from round 14 on).
* Which words reach the halting configuration `D>0 1` at the right end, and whether a restructure can write one.

## Layout

| path | what it is |
|---|---|
| `lean/Machine.lean`, `lean/Blank.lean` | the machine, the halting configurations and bounded runs (generated) |
| `py/rounds.py` | a whole round from one rebuild to the next, computed directly, compared with the plain run |
| `py/overflows.py` | the overflow events as (z, W), the carry law check, the slot experiment, the end-of-epoch prediction |
| `lean/Edge.lean`, `lean/EdgeHalt.lean` | the right sweep through the last block and the halt at the end of the tape |
| `py/gen_edge.py` | generates `lean/Edge.lean` with `bbtools.symtm` |
| `py/accel.py` | the accelerated simulator (two learned binary counters, ticks applied arithmetically), its right-end log, the certificate writer |
| `py/test_accel.py` | its test against `tools/c/tmrun.c` (events to 6·10^9 steps by default) |
| `lean/Tick.lean` | window runs, two-sided ticks and batches of counter ticks, with their soundness (any machine) |
| `lean/Cert.lean` | the certificate checker for this machine and `checkCert_sound` |
| `lean/Long.lean`, `lean/cert.txt` | the certificate and the theorem: no halt in 1.2·10^70 steps (`native_decide`) |
| `py/tmsim.py` | a plain simulator started from a given tape, run to the next event |
| `c/evsim.c`, `py/endres.py` | exact event-to-event runs from `z W` (either machine) and the right-end residue: k mod 3 over a run, and the k' = 1..9 variation test |
| `c/evsim.c`, `py/endres.py` | exact event-to-event runs from `z W` (either machine), and the right-end residue: k mod 3 over a run, and the k' = 1..9 variation test |
| `py/nest.py`, `c/nest_fast.c`, `py/nestjob.py` | the nested-anchor accelerated simulator (any depth of bases), and its longrun driver from one event |
| `py/tailext.py`, `c/accel_fast.c`, `runs/tail_ext_1e127.txt` | the accelerated run continued from one event (C stepping for long direct stretches), and its k and right-end log from 1.5·10^67 to 1.275·10^127 steps |

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB/lean/check.sh
holdouts/1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB/lean/check_long.sh     # the long run with compiled code (5 minutes, 1 GB)
gcc -O2 -o tmrun tools/c/tmrun.c && ./tmrun 1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB 100000000000 records 100000
./tmrun 1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB 2000000000 at C L 1000 > ev.txt
python3 holdouts/1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB/py/overflows.py check ev.txt
python3 holdouts/1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB/py/overflows.py slots ev.txt 17857444 0 17
python3 holdouts/1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB/py/test_accel.py 2e10
python3 holdouts/1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB/py/accel.py run 1e45
python3 holdouts/1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB/py/accel.py cert 1e70 cert.txt   # 9 minutes; = lean/cert.txt
```

## Pages

- [`pages/holdouts/1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB/explainer.html`](../../pages/holdouts/1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB/explainer.html)
- [`pages/holdouts/1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB/proof-status.html`](../../pages/holdouts/1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB/proof-status.html)
