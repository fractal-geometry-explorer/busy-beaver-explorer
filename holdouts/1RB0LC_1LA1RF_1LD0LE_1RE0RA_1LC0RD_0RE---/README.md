# 1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---

bbchallenge id 71372. A hierarchy of frozen segments (10)^a 11 (01)^b whose sizes grow level by level (43, 403, 893, …); the active end eats the last run of pairs 01 at a steady rate, 400 pairs per sample, and turns it into a growing reservoir of the word 1010101 at the far left.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LC |
| B | 1LA | 1RF |
| C | 1LD | 0LE |
| D | 1RE | 0RA |
| E | 1LC | 0RD |
| F | 0RE | --- |

## What it does

The tape at step 987,150,465 (66,000 cells):

    C> (01)^4 (1010101)^6123 (01)^7 [(10)^11 11 (01)^43] x9 (10)^11 11 (01)^86
       [(10)^83 11 (01)^403] x6 (10)^83 11 (01)^187 (10)^162 11 (01)^893 (10)^565 11 (01)^893
       (10)^565 11 (01)^1162 (10)^6 11 (01)^3523

The middle is frozen: identical at steps 8.39e8, 9.11e8, 9.87e8. Only the reservoir r (5323, 5723, 6123) and the
last run m (4323, 3923, 3523) change, by 400 per sample, and the tape grows 2000 cells to the left (heuristic).
Segment sizes grow by level (43, 403, ~900): nested levels, each presumably built when a drain runs out. The head
crosses runs of pairs in one go (`lean/Rules.lean`, four rules, kernel).

## Status

Open. Kernel: halting configurations, no halt in 10^4 steps (10^7 native), the four crossing rules, the walk of the
reflector Q (`lean/Walk.lean`), and the movers: the head crosses any run of them unchanged, so every bounce of a drain
or a rebuild is a lemma except where the head turns (`lean/Movers.lean`). On these lemmas an exact simulator reaches
1.5·10^18 steps without a halt (below). Halting needs F to read a 1, which happens only as `D> 1 0 1 1`, and only a
collision run cell by cell could do that. Every collision at the ends of the movers seen to 1.6·10^18 steps is a lemma
for all values of its gaps (`lean/Collisions.lean`, `lean/ZList.lean`); none halts. No regular invariant was found: CTL
by SAT up to 16×16 and 20×12 states, NGramCPS (widths 2-14, -H, -U) and RepWL fail.

## For later

1. Prove the drain step (one pair per round trip) as a rule with r and m as variables.
2. Done 22 November: the end of a drain starts a rebuild (see below).
3. Partly done 22 November: the movers are proved (`lean/Movers.lean`), the simulator on them is exact, and every
   collision at the ends of the movers seen to 1.6·10^18 is a lemma with its gaps as variables (`lean/Collisions.lean`).
   Still to do: an invariant, in terms of movers, that shows no other collision ever happens; in particular that a
   gap of one pair is never followed by another swept mover at the right end. A first abstract search for one
   (23 November, below) does not close, nor does one on blocks of movers; in block terms a rebuild maps each gap
   `g` to `3g`, `3g + 4` or `3g + 8` by a three-state transducer, with a rule for drain ends (observed on every
   consecutive transfer checked), with rules for drain ends, nesting, un-nesting and the one-block start; still to
   do: the level changes at the reservoir (5 to 1.88·10^12 steps), and theorems composed from `walkm` and the
   collisions.

## Whole runs in one operation (25 December 2026)

**No halt in more than 10^2449 steps** (8,711 births of a cursor, 1,343 phases without one, more than 10^1224 rounds;
computed, not proved). This table is one of the cursor-core tables, up to renaming and mirroring. The law of a whole
crossing (a run n becomes 3n, 3n+4 or 3n+8, for n+1 to n+3 rounds) is proved in Lean for lists of any length in the
folder of [`1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---`](../1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/README.md), on that machine's table; `py/births.py` there applies it to whole periodic stretches
of the list at once (300 seconds for this run; the step count is a lower bound). For this machine it gives the same
tape as the round-by-round simulator after each operation that ends within the first 6,000 rounds (`py/births.py check`). `1111` stood
at 32 round starts, and the only words directly before a separator were `"1"`, `"0"`, `"11"`, `"10"`, `"00"`; every known halt needs `"110"` or `"1110"`
there. The machine stays **open**.

    python3 holdouts/1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/py/births.py run 1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE--- 300

**Further in C++:** 29,952 births, more than 10^3865 rounds, no halt and never a `"110"` or `"1110"` before a separator
(`c/births.cpp` in the same folder, `run 1RD D 480`). Its random lists say why a halt is unlikely: the word appears
only when the numbers near the front are small (a heuristic, see there).

## Halting odds (26 December 2026)

**About 10^-8 or less** (heuristic). The known way to halt needs two exact stops of a cursor. The sizes are linked by tripling, so near
misses do happen between numbers of 25 digits, but they thin out like 1/log(round), and a halt needs two at once. The measurements, for all 12
machines on these tables together, are in the folder of
[`1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---`](../1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/README.md) (`c/births.cpp plant`, `hazard`).

## Reproduce

```sh
./tmrun 1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE--- 1000000000 records 100000000 | awk 'NR%2000==0' | tail -3
. /etc/profile.d/lean.sh && holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/lean/check.sh
```

## Accelerated run (13 November 2026)

Observed, not proved: the accelerated simulator `rsim.py` ran 7.30x10^14 steps from blank tape without reaching a halting transition. Its tape, state and head position were equal to those of a plain C simulator at 6 checkpoints, the last at 1.75x10^10 steps. Of these steps, the part after the last checkpoint rests on the simulator alone, including 1,080 trip-level jumps: a jump applies many identical round trips at once after seeing the same tape shape recur with constant count changes, which is validated against direct simulation but not proved.

```sh
python3 holdouts/1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC---/py/rsim_screen.py 1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE--- 400
```

## When the last run is used up (22 November 2026)

**Short answer.** A rebuild, not a halt, every time it has been watched: 5 drain ends in direct simulation (to
2.2·10^9 steps) and 3 more in the accelerated run (to 6.0·10^14). The rebuild is a particle system, decoded below.
Whether some rebuild can end in a halt is still open.

**The tape as a list.** Read from the left, the tape is `(10)^3` blocks (the reservoir, the words `1010101`) and
then a list of blocks `(10)^n` separated by single `1`s, `10, n_2, n_3, ..., m`. In the drain each round trip moves one
pair from the last block `m` to the reservoir. When `m` reaches 1, the next trip does not come back to the left end.

**What follows: a reflector walks left and triples what it passes.** The head now bounces between the right end of
the tape and a reflector `Q`, one extra cell in a background of pairs (`L (01)^c 0 (01)^a E>` or the same with an
extra `1`):

* one bounce moves Q two cells left and the right end two cells right (`lean/Walk.lean`: `bounce0`, `bounce1`,
  `bounce2`, and `walk` for k double bounces, kernel);
* when Q passes a separator of the list (`001100` in the phase the head leaves there), the separator turns into a
  *mover* `11` that the head carries four cells to the right on every bounce (observed);
* so stuff Q has passed moves away from it at 4 cells per bounce while Q moves 2: the part of the list Q passes comes
  out stretched three times. Block by block, `n` becomes `3n` (n even) or `3n - 4`, `3n + 4` (n odd, alternating),
  for example `(11 43)` becomes `(29 133)` and then `(83 403)`, and the reservoir's `3`s become `(5 13)` or `(19 35)`;
* the walk ends when the first mover reaches the right end (which grows only 2 cells per bounce): on the next
  bounce Q is left behind as a *scar*, a stationary `00` or `11`, and a new Q starts near the right end;
* a later Q passes a `00` scar (it becomes a mover) and stops at a `11` scar. In the event at 1.4·10^8 the walks
  stop at 10631, 15634 and again at 10631; in the event at 1.79·10^9 at 54482, 54321 and again at 54321.

When the walks are over the head runs back to the left end and the next drain starts with a new last block.
`c/sweeps.c` prints the turning points of the head; during a rebuild its left turns are the positions of Q.
`c/parts.c` prints, at those times, where the tape has `00` or `11`: these are exactly the particles.

**Three kinds of rebuild have been seen.**

| drain ends at step | last blocks before | after | source |
|---|---|---|---|
| 9,061 | `5 5 6 1` | `16 11 6 111` | direct |
| 272,814 | `16 11 6 1`, reservoir 128 | `10 (11 43)^16 11 19 18 (101 61)^2 130 541 269 821 2335`, reservoir 83 | direct |
| 142,359,375 | `... 130 541 269 821 1` | `... (11 43)^9 11 86 (83 403)^6 83 187 162 (893 565)^2 1162 6 7228` | direct |
| 1,793,526,413 | `... (893 565)^2 1162 6 1` | `... (893 565)^2 1552` | direct |
| 2,230,168,743 | whole list, reservoir 11,198 | `10 (5 13)^388 5 37 (19 35)^5209 19 90 (107 379)^9 107 774 739 24448 6659 5707 81162 (19709 98389)^2 19709 158069 468864`, reservoir about 0, at 1.79·10^12 | accelerated |
| 6.48·10^12 | `... 81162 (19709 98389)^2 19709 158069 1` | `... 5707 563005 177397 4764477 4737114`, at 1.26·10^14 | accelerated |
| 6.05·10^14 | `... 563005 177397 4764477 1`, reservoir 5,205,977 | a rebuild that reaches back to `(107 379)^9`; not finished at 7.3·10^14; with `block_sim.py` it ends at 4.84·10^18 in one block (below) | accelerated |

A *short* rebuild only touches the last few blocks (1.79·10^9: `1162 6 1` becomes `1552` in 562,000 steps). A
*partial* one re-makes the right part of the list (1.4·10^8 and 6.5·10^12). A *full* one reaches the left end and
turns the reservoir itself into blocks, so a new reservoir starts from nothing (2.7·10^5 partly, 2.2·10^9
completely: 11,198 copies of `3` became `(5 13)^388 5 37 (19 35)^5209`). So the "frozen levels" of the 13 November
picture are made by rebuilds: each block value is a reservoir `3` or an older block tripled a number of times.

**Where a halt could come from.** The machine halts only when F reads a 1. B is entered only from A reading 0
(moving right, writing 1), so B reading 0 goes back onto that 1; F is therefore entered only through `A>0 1 x`, and
the machine halts exactly when `x = 1`. A is entered from B (onto the 1 just written) or from D reading 1, and D
from C (which writes the 1 the next A reads) or from E reading 1. So **every halt is the head in D, moving right,
on `1 0 1 1`**: a block of a single pair `01` between two extra `1`s, crossed by D. In 3·10^9 steps F is entered
63,295,957 times, always on a 0, in 22 different 17-cell windows (`c/fwatch.c`). The drains never meet this word;
the place to look is the rebuilds, where the last run is down to one pair and Q, scars and movers sit close together.

**Open.** An exact list-to-list map for a rebuild (the offsets where Q is born and where scars sit are not yet
written down as rules), and with it a proof that no rebuild produces `D> 1 0 1 1`. The Lean walk theorem covers Q
in a clean background; the collisions with separators, movers and scars are only observed. The accelerated rows of
the table rest on `rsim`'s jumps (not proved); in the middle of the long rebuild, at step 107,877,479,194, rsim's
tape and state equal those of a plain C simulator (822,161 cells; `rsim ... dump 1e11` against a direct run).

```sh
gcc -O2 -o blkev holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/c/blkev.c && ./blkev 1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE--- 3000000000 | grep -v mon
python3 holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/py/rsim_events.py 2e14 > ev.txt && python3 holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/py/drain_ends.py ev.txt
gcc -O2 -o sweeps holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/c/sweeps.c && ./sweeps 1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE--- 142000000 407100000 200
gcc -O2 -o parts holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/c/parts.c && ./parts 1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE--- $(./sweeps 1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE--- 1793600000 1793910000 40 | awk '$4=="min"{print $1}' | paste -sd,) 54200
gcc -O2 -o fwatch holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/c/fwatch.c && ./fwatch 1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE--- 3000000000
python3 holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/py/gen_walk.py     # writes lean/WalkRules.lean
```

## Movers: an exact simulator to 1.5·10^18 steps (22 November 2026)

**Short answer.** The rebuilds are now simulated exactly, not just watched: every bounce is a Lean lemma except the
few cells where something collides, and those cells are run one machine step at a time. From step 273,791 this
reaches 1.57·10^18 steps in five minutes without a halt, through the drain ends at 6.5·10^12 and 6.0·10^14. Its tape
equals that of the accelerated run above at 1.0·10^12 and 7.0·10^14 steps (57,654,285 cells), so its unproved jumps
were right that far. The rebuild that starts at 6.0·10^14 has not finished at 1.57·10^18. Whether a later collision
can halt is still open.

**Everything is a mover.** Read at a right-end turn (head in E on the blank), the tape is

    Y | movers g_k ... g_1 | E>        a mover at rest = 0 0 1 1 0 (01)^g   (g pairs of gap on its right)

The separators of the list, the separators Q has passed, and the reservoir's words (`g = 1`) are all movers; only
Q, the scars and the few cells at the left end are not. `lean/Movers.lean` (kernel):

* `left_all`: the left sweep, in state E on a 0, crosses any movers (gaps of at least one pair) and comes out on
  their left in state E on a 0;
* `right_gen`: the right sweep crosses them all again and comes out in state D, every mover four cells further
  right. After a one-pair gap it runs in state F for a while (`rm1`, `fm1`, `fm`), which changes only the first cell
  it writes;
* `bounce_gen`: so **any** bounce is the same, whatever happens left of the movers, as long as the head, sent in
  from the right in state E on a 0, comes back out in state D or F without looking right. The gaps between movers
  stay the same and the last gap shrinks by one pair;
* `bounce0m`, `bounce1m`, `walkm`: with Q on the left, Q's walk with movers in closed form (Q's gap grows by
  three pairs per bounce).

In a drain the same lemmas apply with the left end of the tape in place of Q: the whole list and the reservoir move
four cells right per trip while the left end grows by one word. So the drains and the rebuilds are one system,
and a bounce needs work only where the head turns: at Q (or the left end) and at the right end when the last gap
is under two pairs.

**The simulator.** `py/mover_sim.py` keeps the tape as `Y | movers | Z` (runs of pairs as counts, movers as a list
of gaps) and moves it a bounce at a time: k bounces at once by `walk` or `walkm` when Q is in a clean background;
`bounce_gen` when only the left end of the bounce is unusual (that end run cell by cell); and all cells one step at a
time otherwise, crossing runs of pairs with the four rules of `lean/Rules.lean`. Its only unproved part is its own
bookkeeping. Checked against direct simulation (`c/dump.c`), the whole tape and state are equal after 20,000
bounces (step 438,724,239) and after 203,633 bounces (step 29,361,299,373, 441,628 cells, past four drain ends).
Checked against the accelerated simulator `rsim` (`rsim MACHINE dump T`), the tapes are equal at steps
1,008,073,404,791 (2,227,034 cells) and 695,788,802,905,521 (57,654,285 cells, inside the rebuild that converts the
reservoir of 5.2 million words). To 10^15 it makes 25.8 million bounces: 18.0 million inside 1.3 million jumps, 7.8 million with a collision run
cell by cell, and 5.7 million times it opens up the rightmost mover to run it cell by cell. To 1.57·10^18 it makes
1.57 billion bounces, nearly all inside 3.8 million jumps: after 1.6·10^15 the rebuild is a long series of walks,
each Q walking left across the clean stretch the walk before it left behind, and passing a few movers.

| drain end (last gap down to one pair) at step | reservoir | list |
|---|---|---|
| 142,241,195 | 2,415 | `10 (11 43)^16 11 19 18 (101 61)^2 130 541 269 821 1` |
| 1,793,081,823 | 9,643 | `... (893 565)^2 1162 6 1` |
| 2,229,667,575 | 11,195 | `... (893 565)^2 1` |
| 6,481,607,828,757 | 468,863 | `10 (5 13)^388 5 37 (19 35)^5209 19 90 (107 379)^9 107 774 739 24448 6659 5707 81162 (19709 98389)^2 19709 158069 1` |
| 604,987,560,783,867 | 5,205,978 | `... 5707 563005 177397 4764477 1` |

(The steps differ from the table above by part of a round trip: there a drain end is the last left-end record,
here the right-end turn where the last gap reaches one pair.)

**Where a halt could still come from.** Inside the lemmas F always reads the first cell of a gap or the 0 that
starts the next mover, so the lemmas never halt. A halt can only come from a collision run cell by cell. To 10^13
steps there are 57 different such runs, all made of the same few pieces: the left sweep crossing a gap (`E0 <`) or
a mover (`C0 D1 A1 C0 D1 A1 C0 D0 ~ E0 <`), the right sweep passing a mover (`E1 D1 A0 B1 F0 ~`) or turning at
one (`E1 D1 A0 B0 A1 C0 D0 ~`, `D1 A1`), and the turns at Q and at the ends. In every one F reads a 0. What is left
is to show that no future collision is different: either an invariant of the lists, or a proof of each collision
family with its gaps as variables.

```sh
python3 holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/py/mover_sim.py check 203633   # compares with c/dump.c
python3 holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/py/mover_sim.py run 1.5e18     # drain ends, no halt (5 min)
python3 holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/py/gen_movers.py              # writes lean/MoverRules.lean
```

## Collisions with their gaps as variables (22 November 2026)

**Short answer.** Every collision the exact simulator runs cell by cell at the ends of the movers, up to 1.6·10^18
steps, is now a Lean lemma for every value of its gaps (`lean/Collisions.lean`, `lean/ZList.lean`, kernel). None of
them can halt, whatever the gaps. What stays open is whether a collision of another shape ever halts, and new shapes
do still turn up: two of the 20 first appear after 10^15 steps. The search for a regular invariant of the whole tape,
which would settle that, found none.

**How the lemmas are made.** `py/gen_collisions.py` runs `mover_sim.py` and groups the runs it makes cell by cell by
the (state, symbol) pairs they read. Up to 1.6·10^18 steps there are 46 families at the ends of the movers ("Z": the
right end, after the last mover is opened up; "macro": the left end of a bounce, at Q or at the left end of the
tape) and 43 whole-tape runs ("plain", 130 runs, made when no mover lies between the two places where the head
turns). For each of the 46 the first occurrence becomes a symbolic configuration: every run of pairs becomes
`(01)^(a+k)` with its own variable (`k` the least count the run needs), and whatever the run never reads becomes a
context. `bbtools.symtm` runs it to the end of the collision and writes the proof. They come down to 20 distinct
lemmas, for example

    0^inf 1 E> 0 R                                  ->  0^inf 1 0 0 1 1 F> R       (9 steps; 5,217,085 times)
    L 0 (01)^(a+1) 1 0 0 (01)^(b+2) E> 0 R          ->  L 0 (01)^(a+1) 1 1 0 0 1 1 0 (01)^b 0 D> R
    L 0 (01)^1 1 0 (01)^a 0 C> 1 (10)^(b+1) 1 (10)^(c+1) R
                                                    ->  L E> 0 0 1 0 1 1 0 (10)^a (10)^(b+1) 1 (10)^(c+1) R

The first is a drain trip turning at the left end of the tape: F comes out reading the first cell of the movers,
which is a 0 (`right_gen`). At the right end a collision can sweep back over any number of swept movers
`1 (10)^(g+2)`, then a last one `1 (10)^1` and blank tape; the lemmas stop at the second one, and `zlist` and `zend`
(`lean/ZList.lean`) take any list: each swept mover becomes a mover at rest. Here is the one place a halt was close:
on a swept mover with a gap of one pair the head reads `E1 D1 A0 B1` and F reads the next cell, which is the blank
only because that mover is the last. A gap of one pair anywhere else in that list would halt. In every list seen,
the gaps before the last are at least two pairs (three or more, in fact).

One family is left out: a run, once, at step 32,044,261, that crosses about 85 movers stored as cells, more than the
simulator's snapshot holds. The whole-tape runs are not generalised either.

**No regular invariant found.** A closed tape language would settle the question, and none was found:

* `tools/py/satctl.py` (two automata found by SAT, CaDiCaL): none with 6×6, 8×8, 10×10, 12×12, 16×16 or 20×12 states
  (16×16 took 32 minutes);
* NGramCPS (`tools/c/ngramcps.c`) with windows of 10, 12 and 14 cells: it reaches a halt in under 300 steps; the
  first step that leaves the real run glues a 1 onto its left window where the real tape is blank;
* RepWL (`tools/c/repwl.cpp`): it reaches a halt with blocks of 2 cells, and passes 2 million abstract
  configurations with blocks of 4 to 12;
* `c/runcps.cpp`, the same idea with runs of alternating cells as letters: it fails the same way, by gluing the end
  of the tape in where it is not, and with counts of the runs to each end it does not close (90 million
  configurations).

The reason is the same in each: the left end of the tape matters (drain trips turn there), and a window of cells or
runs forgets how far away it is. An invariant would have to be written in terms of movers.

```sh
python3 holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/py/gen_collisions.py 1.6e18 # writes lean/Collisions.lean (20 min)
holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/lean/check.sh                       # ALL CHECKED
```

## Toward an invariant in terms of movers (23 November 2026)

**Short answer.** Not found yet. Two things were measured, and a first abstract search in terms of movers was
built; it does not close.

**What the moving list looks like.** Sampled every 50 bounces to 1.06·10^13 steps (`py/gap_patterns.py`), the gaps
of the movers the head crosses, after the rightmost one, are always some gaps of three pairs or more followed by
some gaps of one pair (the reservoir's words, at the far end). A gap of two pairs, or a one-pair gap before a
longer one, never occurs. At every bounce where the rightmost gap is under two pairs, the next gap is 3, 4 or more.
So the one-pair gaps only reach the right end when everything in front of them is gone. When that happens
(1.4·10^8 steps, the reservoir of the drain that ends there) they are opened up one after another inside one
bounce, and no halt follows.

**An abstract search** (`py/mover_cps.py`). It runs `mover_sim.py`'s bounce on an abstract state:
* runs of pairs are capped at 6;
* the moving list and each block of movers at rest are queues with a few explicit gaps at each end and a middle
  taken from a learned graph of adjacent gaps;
* the static part of the tape below its top 12 items is a path in a learned graph of adjacent items;
* a block of movers at rest is crossed in one step by `left_all` and `right_gen` when the head meets it in E on
  a 0 (or comes back in D or F).

It fails, started at 4.2·10^9 steps, after about 2,000 states. One state leaves only `0 1 1 0 4` above the static
part, and the run that follows walks into it without end: the head crosses the movers of a block one cell at a
time, in states where `left_all` does not apply, and the abstract block can be as long as it likes. This is the
same loss as in the tape-level searches: the abstraction forgets how far the next turning point is. A version that
can close needs the static part written as mover-level items whose crossings are lemmas in every state the head
can meet them in, not only E on a 0.

```sh
python3 holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/py/gap_patterns.py 1e13    # gap patterns (10 min)
python3 holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/py/mover_cps.py 3e9        # FAIL after ~2,000 states
```

## Blocks of movers as items; the rebuild's tripling, gap by gap (23 November 2026)

**Short answer.** The tape is now a short stack of items (single cells, runs of pairs, and *blocks* of movers at rest,
each a list of gaps), and the head crosses a block in one step by a Lean lemma in every state it was seen to meet
one in (`py/block_sim.py`, `lean/BlockTail.lean`). On this stack the whole tape never has more than 21 items to
1.88·10^12 steps. In these terms a rebuild copies the gaps of one block into the next by a three-state transducer (`3g`,
`3g + 4` or `3g + 8`), with exact rules for a drain end in the middle of a gap, for nesting one level deeper and for
un-nesting; they hold on every transfer checked to 1.88·10^12 steps. This is most of the list-to-list map for a
rebuild that is still open above: what is left is a few level changes at the reservoir. A finite abstraction of the stack
does not close.

**The one-stack simulator.** At each right-end turn the tape is a stack; a bounce runs on it with these hooks:

* `left_all` (head in E on a 0 with a block on its left) and `right_gen` (head in D or F with the swept block on its
  right), as in `lean/Movers.lean`;
* a swept block that *ends* with one-pair gaps (the reservoir's words): the head crosses `k + 1` of them in
  `7(k+1)` steps and comes out in state F, leaving `1 1 0 0`, then `k` movers with one-pair gaps, then `1 0 p`
  (`tail_D`, `tail_F`, `ones_D_movers`, `ones_F_movers`, new; `p` is 1 from D, 0 from F);
* a swept block met in another state (seen once, in A) is opened from its far end, `W g` as cells (the definition
  of `swL`); pairs pushed onto a block join its first gap (`mv_pairs`).

Everything else runs cell by cell. `block_sim.py check` compares the tape with direct simulation: equal after 400,000
bounces (1.1·10^11 steps).

**Drains and rebuilds as blocks.** The leftmost block is some long gaps, then the reservoir (one-pair gaps). In a
rebuild the top of the stack is `… M[g …] X n M[f …]` (`X` a single cell, `n` pairs: Q and the gap between Q and the
first mover): each bounce takes one pair from `g`, flips `X`, adds three pairs to `n` and takes one from `f`
(`walkm` is two of these). When `g` runs out, `n` becomes a new gap at the far end of the right block and the next
gap of the left block starts; when `f` runs out, the activity moves one block to the right. The new gaps follow a
small transducer. A gap's transfer starts with `0 n0` above it: `n0 = 4` with the gap whole (S1), `n0 = 3` with one
pair already taken (S0), or `n0 = 2` after a drain end (S2). Each bounce adds three pairs to the run and flips `X`; if
the fuel `f` (the right block's first gap) outlasts the gap, the run joins the right block with three more pairs if
`X` is a 1 at the end, seven if it is a 0:

| state | g even | g odd |
|---|---|---|
| S1 | `3g + 4`, stay in S1 | `3g + 8`, go to S0 |
| S0 | `3g + 4`, stay in S0 | `3g`, go to S1 |
| S2 | `3g + 2`, go to S1 | `3g + 6`, go to S0 |

So an even gap gives `3g + 4`, and odd gaps give `3g + 8` and `3g` by turns (539 → 1617, 128 → 388, 59 → 185,
99 → 297, 9 → 27, 41 → 131; the reservoir's `1^n` becomes `(3 11)^n`). If the fuel is smaller than the gap, it runs
out after `f` bounces with the run at `n_e = n0 + 3f` (a drain end): a drain moves the run to the right end, one pair
in, two pairs out, per bounce, and the transfer starts again on the rest of the gap with new fuel. For even `f` it
starts in S2 with the gap `f + 3` pairs shorter and fuel `2 n_e + 7` (`166` → `339`, `354442` → `708891`); for odd
`f`, in S0 with the gap `f + 2` shorter and fuel `2 n_e + 6`. If the fuel block has more gaps `h, rest…` the rebuild
*nests* instead: the run freezes as an item `X (n_e + 3)` (X a 1 for even `f`), the left gap is left with `g − f − 1`
pairs, `h` becomes the new fuel (`2h` in S1 for odd `h`, `2h + 3` in S0 for even `h`) and `rest` the left block of
a transfer one level deeper (at bounce 10,769: fuel 2 in `M[2 809 1617 …]` gives `1 13 M[1617 388 …] 0 4 M[1618]`).

When an inner level has copied its last gap (ending in state `s`), it *un-nests*: its frozen run `r` is copied like
a gap, one pair a bounce, and at its end either merges into the first gap of the block on its left (for odd `r`
from S1, even `r` from S0: that gap grows by `3r + 5`, or `3r + 1` from S0, two more if the run sits after a 1)
and that block joins the right block, or joins the right block as a gap of its own, `3r + 4` from S1, while the gap on
its left starts again in S0 (at bounce 73,739: `M[488 243 …] 0 225 M[1456] 0 4 M[31985 …]` gives
`M[31760 … 4372 1168 243 …]`; at 160,243 the run 3004 becomes the gap 9016).

At the bottom of the stack, when the whole tape is one block `[G, h, rest…]`, `G` drains into the reservoir (one
pair a bounce, the reservoir one mover longer each time), then `h` becomes the fuel and `rest` is copied by the same
rule as a nesting: in S1 with fuel `2h` for odd `h`, in S0 (the first gap one pair shorter) with fuel `2h + 3` for
even `h` (5,164: `[2333 819 267 …]` gives `M[267 …] 0 4 M[1638]`).

`block_sim.py rule 1.3e6` checks all of this to 1.88·10^12 steps: 10,627 gaps copied one at a time, 5,616 times two
one-pair gaps at once (too short to show a start of their own), 6 drain ends, 11 nestings, 7 un-nestings and 3
one-block starts and 2 starts where the fuel ends with the gap (`f = g + 1`, see below), all as predicted. Not
covered: 5 level changes in the first 1,000 bounces or where the left block is the reservoir; the rule for a run after a 1 rests on
one case. The stretch is `walkm` (`lean/Movers.lean`); the two ends of a gap are collisions at Q, most likely the two
frequent families 4 and 5 of `lean/Collisions.lean` (not yet matched). None of this is one composed theorem yet. The
reservoir drains completely at bounce 1,283,663 (step 1.79·10^12, `B 1 M[1] 0 1 1 8 M[11228]`); eight bounces later
the block on the right merges back as one block of 11,232 movers:
`468865 158067 19707 98387 19707 98387 19707 81160 5705 6657 24446 737 772 (105 377)^n 88 (17 33)^n … (3 11)^n 8`
(`block_sim.py cycle`).

`block_sim.py` runs a stretch of a rebuild at once: two bounces are run and checked against the shape above, the
rest applied with the cost `s(t+2) = s(t) + 16` (`n` grows by six pairs, +24 steps; `f` loses two, −8). To 1.3
million bounces it skips 540,118 bounces in 5,399 stretches and gives the same step count as the plain run,
1,880,381,285,307 (6 seconds). Accelerated, the one-block moments go on at bounce 11,499,387 (step 1.26·10^14), 480,093
movers: `4737114 4764475 177395 563003 5705 6657 24446 737 772 (105 377)^n 88 (17 33)^n … (3 11)^n`. In exact mode a
block's gaps are stored as runs of a repeated gap or a repeated pair (`RQ`), so the reservoir and each
`(a b)^n` stretch is one entry: the tape of 5.2 million movers is about 30 entries. Three things are skipped
instead of run bounce by bounce:

- a stretch of a transfer, as above;
- the drain of a lone block's first gap (`1 M[G ..]`: each bounce takes one pair off `G` and adds a one-pair mover
  at the far end, 20 steps more than the bounce before);
- any repeating stretch (`Periodic`): a period of P moves (P at most 48; a move is one bounce or one of the two
  skips above) such that the tape has the same shape at four points P moves apart, every tracked number (each run
  of pairs, and the values and counts of the entries at each end of each block) changes by the same amount each
  period, each move covers as many bounces as the one P moves before, and each move costs a fixed number of steps
  more than that one. Then m more periods are applied at once. m keeps every decreasing number, and every closing
  difference of two numbers, at least three periods from zero. This is extrapolation, not a lemma; it is checked
  below. Counting moves rather than bounces lets it skip a whole transfer of an `(a b)^n` stretch, one pair of gaps
  per period.

Checks: `check 4e5` (119 billion steps) gives the tape of the direct simulation, and `goto N` stops at exactly
bounce N and gives the same step count as `mover_sim.py` at its bounces 92,078, 3,290,107, 25,809,417 and
318,337,968 (step 100,000,211,421,072,259). The one-block moment at 1.26·10^14 now takes 2 seconds. The rebuild that
starts at 6.0·10^14 ends at bounce 2,101,653,447 (**step 4.84·10^18**, ten minutes) in one block of 5,217,194
movers:

`455602186 (55982777 202297545)^2 55982777 110559213 30578956 (18661379 67432059)^2 15975304 1771468
(407219 655659)^37 407219 100566 (45243 72851)^5037 37377 2602 (24305 15057)^134 25763 (4851 8267)^388 4851 7288
(977 3393)^2024 148 (377 105)^24294 54 (9 41)^1383232 9 28 1^2386877`

and the run goes on without a halt. That moment now takes 3 seconds, and in 15 minutes the run passes 37 one-block
moments, the last at step 2.9·10^73 with 2.5·10^34 movers (still no halt; the `step` and `movers` columns are rounded):

| bounce | step | movers |
|---|---|---|
| 1.15·10^7 | 1.26·10^14 | 480,093 |
| 2.10·10^9 | 4.84·10^18 | 5.22·10^6 |
| 1.14·10^10 | 1.54·10^20 | 4.61·10^8 |
| 3.38·10^10 | 1.50·10^21 | 8.20·10^9 |
| 2.07·10^12 | 4.16·10^24 | 9.14·10^9 |
| 9.80·10^16 | 1.21·10^34 | 3.72·10^15 |
| 5.07·10^20 | 3.14·10^41 | 7.21·10^18 |
| 1.36·10^30 | 1.46·10^60 | 4.01·10^28 |
| 5.62·10^36 | 2.94·10^73 | 2.53·10^34 |

The lists show the tripling rules above at work: `(9 41)^n` comes back as `(35 123)^n` and `(377 105)^n` as
`(1139 315)^n`, each with a new reservoir at the far end. Before the exact-mode cap on numbers was removed (`norm`),
the run stopped at step 2.7·10^61 on a number above 10^30.

**The same lists from the copy rule alone.** `py/rule_sim.py` runs the same stack without `Periodic`. A copy at the
start of a transfer `M[g ..] 0 n0 M[f ..]` is done by the transducer: the gap leaves the left block, its image goes
to the far end of the right block, and the fuel drops by the gap as shown plus 2 when the next state is S1 and plus
3 when it is S0 (read off the traced transfers; a gap is copied only while the fuel is more than the gap plus one).
A run `(a b)^c` in the left block is copied a period at a time, as many periods as the fuel allows. Everything else
is run bounce by bounce, with the checked skips of `run_bounces`, which now has two more of the same kind: a block or
run whose first gap drains into the last run (`A X n`: each bounce takes a pair off A, puts two on n and flips X), and
a transfer out of a run instead of a block. Each of them runs four bounces and checks the shape and that the cost
grows by a fixed amount per pair. With them `goto` still gives `mover_sim`'s step counts at the four bounces above.
`rule_sim.py` keeps no step count, since the copy rule says what a copy leaves but not what it costs.

Its one-block lists are the same as those of `block_sim.py blocks` at all 37 moments to step 2.9·10^73: the same
number of movers and the same hash of the whole gap list (`qhash`, the sum of gap_i · R^i mod 2^61 − 1, which does
not depend on how the list is coded). The two simulators share the bounce code and the lemma-shaped skips, but one
fills in a whole period by extrapolating, the other by the tripling rule. `rule_sim.py` goes on to 48 one-block
moments in five minutes, the last with 6.9·10^45 movers, without a halt.

**A finite abstraction does not close.** `py/block_search.py` runs the abstract bounce with pair counts capped at K
and each block a queue with explicit ends and a learned middle. With K = 6 there is no halt in 1.76 million abstract
tapes and no closure (it ran out of memory: small exact counts everywhere multiply). With K = 2 or 3 it reaches a
halt, and replaying it shows an artefact of the capping (`K+` plus one pair is `K+`, then minus one pair may be
`K−1`); every concrete version of the last tapes on that path runs on without a halt. Beyond the capping, the
abstraction forgets a correlation: it lets the reservoir be short while the block it feeds is small, but every mover
that leaves the reservoir lands in that block. A proof has to follow the rebuild as arithmetic on gap lists.

```sh
python3 holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/py/block_sim.py check 4e5    # tape equal to direct simulation
python3 holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/py/block_sim.py cycle 1.3e6  # reservoir lows, one-block moments (25 min)
python3 holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/py/block_sim.py blocks 2.2e9 # one-block moments, accelerated, to 4.84e18 steps (3 s)
python3 holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/py/block_sim.py goto 318337968 # step count at that bounce, as mover_sim (2 min)
python3 holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/py/rule_sim.py 37          # the same 37 one-block lists from the copy rule (seconds)
python3 holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/py/block_sim.py rule 1.3e6   # every rebuild event checked as predicted (15 min)
K=3 python3 holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/py/block_search.py       # FAIL: a capping artefact
holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/lean/check.sh                        # ALL CHECKED
```

## Toward a non-halting proof: why it is not in reach yet (23 November 2026)

Both simulators show the same thing: rebuild after rebuild, the tape comes back to one block of movers, and no
halt occurs up to 2.9·10^73 steps. Turning that into a proof would take two things, and neither exists.

**1. Every event of a rebuild as a theorem, with its gaps as variables.**
- *Proved:* the stretch inside a transfer is `walkm` (`lean/Movers.lean`). The collisions seen at the ends of the
  movers are lemmas (`lean/Collisions.lean`).
- *Not proved:* the copy of one gap. That is the few bounces where the fuel passes from one gap to the next,
  giving the transducer row and the fuel drop of `rule_sim.py`. Also not proved: drain ends, nesting, un-nesting,
  the one-block start, and the two drains into the last run found today. These are observed rules only.
- *Feasible:* each of them is a short run around symbolic gaps, the same kind of lemma as the collisions. The copy
  of one gap, from one transfer start to the next, is the natural first one.
- *But the list of events is not closed.* It has five level changes at the reservoir that are not characterised,
  the boundary case f = g + 1, and shapes that were found only today, when the long run first reached them.

**2. An invariant on the whole tape that is closed under those events and excludes `D> 1 0 1 1`.**
- *The recurrence does not have a fixed shape.* From the one-block moment at 1.26·10^14 to the one at 2.9·10^73:
  - the movers grow from 4.8·10^5 to 2.5·10^34;
  - the coded gap list grows from about 25 entries to about 150;
  - between moments, the stack nests up to about 27 items deep.
- *What a proof would need.* A description of every gap list that can occur: an infinite family, such as a
  grammar of runs with arithmetic side conditions. Then an induction over rebuilds of growing depth.
- *Why the arithmetic is hard.* The events branch on parities and on comparisons between gaps at different levels:
  whether the fuel exceeds the gap plus one, and whether f = g + 1. The fuel at each level is about twice a gap
  from the level below, so the invariant must bound gaps across levels.
- *What has been tried.* Finite abstractions of the stack (`py/block_search.py`) do not close, because they forget
  that every mover leaving the reservoir lands in the block it feeds.

So a proof is a research project, not a next step. The useful next steps are proving the copy of one gap in Lean,
which turns the transducer table into a theorem, and characterising the reservoir's level changes, so that the rule
list is complete and `rule_sim.py` can run without the bounce-level fallback.

## Collision kinds to 1.7·10^74 steps (14 December 2026)

**Short answer.** Every collision in the accelerated run to 1.7·10^74 steps is now an instance of one of 34 Lean
lemmas, each proved for all values of its counts and none of which can halt (`lean/Kinds.lean`, kernel). The last of
the 34 is first needed at 1.5·10^20 steps; from there to 1.7·10^74 no new kind appears. This is the census of
brainstorm item 6 of 14 December ("every collision kind is one already in Lean"). What it does not give is the
exhaustiveness proof itself: a closed description of the stacks the run can reach, showing that no other kind ever
comes. That is still open, and is now a precise statement (below).

**How the census is taken.** `py/collision_census.py` runs `block_sim.py`'s accelerated exact run (the run of the
`blocks` mode) with an instrumented bounce. Inside a bounce, every application of a mover lemma (`left_all`,
`right_gen`, the one-pair tail `rm1`) cuts the machine run into *segments*; a segment is what is run cell by cell
between two of them (runs of pairs crossed by the crossing rules count as one token). Read as token sequences, there
are 29 kinds to 1.7·10^74 steps, the last first seen at 1.3·10^70. `py/gen_kinds.py` takes the stack items around
the head at the start of each segment (cells exactly; runs of pairs and the gaps of the movers it opens with counts
exact below 8 and as `8+` above), 2,084 distinct patterns in all, and turns the first occurrence of each into a
symbolic configuration: each count `x + k` with the least `k` the run needs, everything the segment does not read a
context, a block of movers left as a context unless the segment opens one of its movers. `bbtools.symtm` runs it to
the next lemma point (the head about to cross a block by `left_all`, to sweep one by `right_gen`, or back at the right
end) and writes the proof. The 2,084 patterns give 34 distinct lemmas; no needed offset or fixed count reaches 8, so
every later occurrence of a pattern is an instance of its lemma.

| first needed at step | lemmas |
|---|---|
| below 10^6 (the first rebuilds) | 16 |
| 10^6 to 2·10^9 | 12 |
| 1.8·10^12 to 7.3·10^13 | 4 |
| 1.1·10^16 | 1 (`kind33`) |
| 1.5·10^20 | 1 (`kind34`: `0^inf (01)^(a+2) E> 0 R`, a turn at the left end of the tape with no `1` before the first run) |

The 20 lemmas of `lean/Collisions.lean` are cut at different places (a whole collision at the ends of the movers,
including the crossings of the runs in it); `Kinds.lean` is the finer cut, which is why its kinds stop appearing.
Two cautions. Segments inside the stretches that `block_sim.py` skips by extrapolation (`Periodic`) are not seen;
those stretches repeat what was run, but that is the simulator's claim, not a proof. And the run's bookkeeping
(which segment comes next) is `block_sim.py`'s, checked against direct simulation to 1.1·10^11 steps and against
`mover_sim.py` to 10^17 as described above.

**What exhaustiveness needs.** The bounce is made of lemmas (`left_all`, `right_gen`, the crossing rules, the tails
of `BlockTail.lean`) and of segments. So the machine never halts if every segment it ever runs starts in one of the
34 start patterns of `Kinds.lean`. Each pattern reads a bounded neighbourhood of the head: at most four runs of pairs
and cells, one or two movers of the block on each side, with counts needed to be at least 1 or 2 and, in a few
lemmas, exactly 1 (`(01)^1`, the reservoir's one-pair gaps next to a swept mover). The stack shapes the run reaches,
with counts classed as `1p`, `2p` and `n` (3 or more), are 1,564 to 1.7·10^74, at most 31 items long, and look like
a regular language: `B 1 M` followed by frozen frames `X n M` (`X` one of `0`, `1`, `0 0`, `0 1p 1`, `0 1p 1 0 0`,
…) and a short active top (`/mnt/project-files/g10-collisions/stack_shapes_1e74.txt`). A proof would show that
grammar is closed under a bounce, with the side conditions on small counts that the 34 patterns need. Abstracting the
counts to a few classes alone is known not to close (`block_search.py` above: the capped counts lose the link between
the fuel and the gap being copied), so the invariant has to carry relations between counts, such as the transducer
rules of the rebuild.

```sh
python3 holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/py/collision_census.py 74   # 29 token kinds to 1.7e74 (3 min)
python3 holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/py/gen_kinds.py 74          # writes lean/Kinds.lean (5 min)
holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/lean/check.sh                      # ALL CHECKED
```

## The copy of one gap in Lean (15 December 2026)

**Short answer.** The transducer table of the rebuild is now a theorem: `copy_even` and `copy_odd` in
`lean/Copy.lean` (kernel, axioms `propext` and `Quot.sound`) give all six rows, for every gap, fuel and block. This
is the first of the two missing pieces named above ("every event of a rebuild as a theorem"): the copy of one gap.
Drain ends, nesting, un-nesting and the level changes at the reservoir are still observed rules only, and the
invariant on the whole tape is still open, so this is not yet a proof that the machine never halts.

**What the theorems say.** A transfer start `M[c ..] 0 (a+2) M[f ..]` is `Cfgm false c (a+2) (f :: rest) (w0 (mv (x+1) Z))`:
the left block's top gap `c`, Q (a `0`), the run, and the right block with fuel `f`; the left block's next gap is
`x + 1`. Traced bounce by bounce, a copy is `walkm` over the gap and then a few bounces in which the left block's top
mover, with Q and the run, becomes a mover of the right block at its far end:

* `copy_even` (`c = 2k`, fuel `n + 2k + 3`): `walkm`, then two `bounce_gen` with the turns `turnA_gen` and
  `turnB_gen`; the next start is `M[x+1 ..] 0 4`, the new gap `a + 6k + 2`, the fuel `n + 1`;
* `copy_odd` (`c = 2k + 1`, fuel `n + 2k + 5`): `walkm`, `bounce0m`, then three `bounce_gen` with `turnC_gen`,
  `turnD_gen`, `turnE_gen`; the next start is `M[x ..] 0 3` (one pair of the next gap taken), the new gap
  `a + 6k + 9`, the fuel `n + 1`.

With `a = 2` the start is S1 (`n0 = 4`), with `a = 1` S0 (`n0 = 3`, `c = g - 1`), with `a = 0` S2 (`n0 = 2`). Putting
in `g`: S1 even `3g + 4` to S1, S1 odd `3g + 8` to S0, S0 odd `3g` to S1, S0 even `3g + 4` to S0, S2 even `3g + 2` to S1,
S2 odd `3g + 6` to S0, and the fuel drops by `c + 2` into S1 and `c + 3` into S0, which is the table and the fuel rule
above. The two turns after `walkm` were found on the transfer at bounce 4,859 (step 25,826,597, gap 4, then gap 3) and
the five turns are generated runs of `bbtools.symtm`. Not covered: fuel `c + 2` (`c` even) or `c + 3` (`c` odd),
where the last bounce of the copy meets a one-pair fuel gap.

```sh
python3 holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/py/gen_copy.py holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/lean/Copy.lean
holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/lean/check.sh                       # ALL CHECKED
```

## The drain end in Lean (15 December 2026)

**Short answer.** The drain end of a transfer is now a theorem in all four parity cases: `drain_even`, `drain_odd`,
`merge_odd` and `merge_even` in `lean/Drain.lean` (kernel, axioms `propext` and `Quot.sound`). With the copy above, two
of the rebuild's events are theorems. Nesting, un-nesting, the level changes at the reservoir and the invariant on the
whole tape are still open, so this is not yet a proof that the machine never halts.

**What the theorems say.** When the fuel `f` is smaller than the gap, the transfer runs out of fuel inside the gap.
Traced at bounce 620 (step 985,671, gap 131, fuel 54), the end has four phases: `walkm` runs the transfer down to one
pair of fuel; two bounces (`dissolve_gen`) dissolve the fuel mover, so that its run becomes the background of Q's walk;
Q walks back through the run (`bounce1`, `walk`); and one bounce (`refuel_gen`) turns that run into the new fuel mover.

* `drain_even` (`f = 2k + 2`, run `n0 = 2b + 2`): `M[x + 2k + 5 ..] 0 n0 M[f]` becomes `M[x ..] 0 2 M[4b + 12k + 23]`,
  the gap `f + 3` shorter, the next start in S2 with fuel `2 n_e + 7` (`n_e = n0 + 3f`);
* `drain_odd` (`f = 2k + 3`, run `n0 = 2b + 3`): `M[x + 2k + 5 ..] 0 n0 M[f]` becomes `M[x ..] 0 3 M[4b + 12k + 30]`,
  the gap `f + 2` shorter, the next start in S0 with fuel `2 n_e + 6`. Traced at bounce 26,975 (gap 1159, fuel 11);
  it has one more bounce before the dissolve, and the run it leaves ends in a `0` (`dissolve_odd_gen`, `refuel_odd_gen`).

With `b = 1` (S1) and `b = 0` (S2) `drain_even` is the drain rule above for even fuel, and with `b = 0` (S0) `drain_odd`
is the rule for odd fuel. In the other two cases (S1 or S2 with odd fuel, S0 with even fuel) Q's walk back ends one pair
short, and one more bounce merges the rest of the gap, Q and the run into the left block's top mover, with no right
block left:

* `merge_odd` (`f = 2k + 3`, run `n0 = 2b + 2`): `M[x + 2k + 5 ..] 0 n0 M[f]` becomes `M[4b + 12k + x + 32 ..]`;
* `merge_even` (`f = 2k + 2`, run `n0 = 2b + 3`): it becomes `M[4b + 12k + x + 30 ..]`.

A drain leaves fuel of the other parity (`2 n_e + 7` after even fuel, `2 n_e + 6` after odd), so a merge is what
happens when the fuel runs out a second time in the same gap. `block_sim.py rule 1.3e6` has 7 fuel run-outs with one
fuel mover: 5 from S1 with even fuel and 1 from S0 with odd fuel (drains), and 1 merge, at bounce 27,028 (S0, gap
1146, fuel 78, just after a drain). `merge_even` with `b = 0`, `k = 38`, `x = 1065` gives the top gap 1551, and the
block simulator has `M[1551 563 891 563 ..]` at bounce 27,348 (step 1,793,906,775), the third moment at which the
tape is one block. The six runs are generated by `bbtools.symtm`.

```sh
python3 holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/py/gen_drain.py holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/lean/Drain.lean
holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/lean/check.sh                       # ALL CHECKED
```

## Nesting in Lean (15 December 2026)

**Short answer.** Nesting is now a theorem: the six `nest_*` theorems in `lean/Nest.lean` (kernel, axioms `propext` and
`Quot.sound`) give the README's nesting rule for every fuel, every left block and every right block in which the
next mover has at least two pairs and another mover follows it. With the copy and the drain end, three of the
rebuild's events are theorems. Un-nesting, the level changes at the reservoir and the invariant on the whole tape are
still open, so this is not yet a proof that the machine never halts.

**What the theorems say.** A transfer `M[c ..] 0 n0 M[f, h, g, rest]` with fuel `f < c` runs out of fuel while the
right block has more movers. Traced on a direct simulation of `M[20 ..] 0 4 M[6, 3, 7, 5]`:

1. `walkm` and `bounce0m` (and `bounce1m` for odd fuel) bring the fuel mover down to one pair, and `bounce_f1`
   empties it;
2. `bounce_f0` is an ordinary bounce at Q, but at the right end the empty fuel mover disappears and the mover `h`
   becomes the background of Q's walk. Q and its run stay behind, frozen: `1` after even fuel and `0` after odd fuel,
   with run `n0 + 3f + 3` and the left block's top gap `c - f - 1`;
3. Q walks over the `h` pairs (`bounce1`, `walk`);
4. one bounce (`restart_odd_gen`, `restart_even_gen`) starts the new transfer on the right block's next mover `g`.
   For odd `h` it is `M[g, rest ..] 0 4 M[2h]` (S1), and for even `h` it is `M[g - 1, rest ..] 0 3 M[2h + 3]` (S0).

`nest_even_odd`, `nest_even_even`, `nest_odd_odd`, `nest_odd_even`, `nest_one_odd` and `nest_one_even` cover even fuel,
odd fuel from 3 and fuel 1, each with odd and even `h`. The frozen part is `w0 (movers rest (rep run (cons bit (rep
(c - f - 1) L))))`, which is the new transfer's tape below its left block. Not covered: `h = 1` and a right block
with only two movers. In the 11 nestings that `block_sim.py rule 1.3e6` checks, `h` is between 124 and 59,073 and
there is always a mover `g`; one of them has fuel 1 (bounce 1,862).

**Un-nesting.** After a nesting the old transfer stays frozen below the new level as `rep r [true, false] (cons bit
(rep m [true, false] (w0 Y)))`: its run `r`, its Q (`bit`) and its left block's top gap `m`. When the new level copies
its last gap, the gap below it is the frozen run. `copy_even_any` and `copy_odd_any` in `lean/Unnest.lean` are the copy
theorems with any tape below the next gap, so the last copy of a level ends at the transfer start on the frozen run.
The frozen run is then copied like a gap, and four theorems give its end (kernel, axioms `propext` and `Quot.sound`):

* `unnest_own1`, `unnest_own0` (even remainder): the run becomes a gap of its own at the far end of the right block,
  `3r + 4` from S1 or `3r` from S0, and the old transfer goes on, in S2 on `M[m ..]` after a frozen `1` and in S0 on
  `M[m + 1 ..]` after a frozen `0`;
* `unnest_join1`, `unnest_join0` (odd remainder): the run, Q, the frozen bit and `m` become one gap at the far end of
  the right block (`m + 3r + 5 + 2 bit` from S1, `m + 3r + 1 + 2 bit` from S0), and the old left block's other movers
  follow it, so the two levels are one block. With a frozen `0` this needs no step at all: Q, the `0` and the gaps on
  both sides already read as one gap.

These are the README's un-nesting rule with its two outcomes. Checked on a direct simulation of `M[7 ..] 0 4 M[40]`
over a frozen `1` and `m = 13`: run 25 gives `M[11 ..] 0 2 M[5, 29, 75]` and run 24 gives one block
`M[6, 29, 88, 6 ..]`, as the theorems say. With the copy, the drain end and nesting, all four events of a transfer
are now theorems for the parameters seen in the run. What is still open is the one-block moments, the reservoir's
level changes and the whole-tape invariant (the order in which these events follow each other) and the rare cases left
out above (`h = 1`, a right block of two movers at a nesting, fuel `c + 2` or `c + 3` at the end of a copy).

```sh
python3 holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/py/gen_nest.py holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/lean/Nest.lean
python3 holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/py/gen_unnest.py holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/lean/Unnest.lean
holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/lean/check.sh                       # ALL CHECKED
```

## One-block moments in Lean (15 December 2026)

**Short answer.** The rule for a one-block moment is now a theorem: `bottom_odd` and `bottom_even` in
`lean/Bottom.lean` (kernel, axioms `propext` and `Quot.sound`). With the four transfer events above, every event that
`block_sim.py rule` checks is now a theorem for the parameters seen, except the boundary cases listed below. The
invariant on the whole tape is still open, so this is not yet a proof that the machine never halts.

**What the theorems say.** At a one-block moment the tape is `0^inf 1` and one block `M[G + 1, h, g + 1, rest]`
(top gap first), with the head at the right end. Every bounce sweeps the whole block. At the left end the head turns
in 9 steps (`res_turn_gen`) and leaves a new mover with one pair at the bottom of the block, and on the way back the
top gap loses a pair (`res_step`, `res_drain`). With one pair left, `res_f1` and `res_f0` (as `bounce_f1`,
`bounce_f0` of a nesting, with the left end in place of Q) make `h` the background of Q's walk, and `nest_tail_odd`
or `nest_tail_even` starts the transfer. For odd `h` this is `M[g + 1, rest ..] 0 4 M[2h]` and for even `h` it is
`M[g, rest ..] 0 3 M[2h + 3]`, in both cases with `G + 2` new one-pair movers at the bottom. At bounce 27,348 the
block `M[1551 563 891 ..]` gives `M[891 ..] 0 4 M[1126]` at bounce 29,465, as `bottom_odd` says.

**What is left.** These cases are not covered:

* starts where the fuel ends with the gap, `f = c + 1`: 2 cases to 1.88·10^12 steps, at bounces 100 and 10,769 (now
  proved, next section);
* the other boundary fuels between a drain (`f ≤ c - 2`) and a copy (`f ≥ c + 3` or `c + 4`), none of which occurs;
* `h = 1` and a right block of two movers at a nesting;
* the level changes in the first 1,000 bounces.

Beyond these cases, the open step is the whole-tape invariant: a description of the tape that these theorems carry
from one event to the next.

```sh
python3 holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/py/gen_bottom.py holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/lean/Bottom.lean
holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/lean/check.sh                       # ALL CHECKED
```

## Fuel that ends with the gap, in Lean (21 December 2026)

**Short answer.** The boundary case `f = g + 1` is now a theorem: `fuel_gap_odd`, `fuel_gap_even` and
`fuel_gap_solo` in `lean/FuelGap.lean` (kernel, axioms `propext` and `Quot.sound`), for S1 and an odd gap, which are
both cases seen. `block_sim.py rule 1.3e6` now predicts both of them, so every event it checks to 1.88·10^12 steps is
predicted by a theorem. The whole-tape invariant is still open.

**What the theorems say.** In a transfer `M[g ..] 0 4 M[g + 1, ..]` with odd `g = 2k + 1`, the gap and the fuel run
out on the same bounce. `walkm` and `bounce0m` bring Q against the left block's mover with the fuel at one pair
(`fg_lead`). Then `turnC_gen` empties the fuel (`bounceY_f1`). `turnD_gen` turns Q and its run of `3g + 4` pairs into
a mover `3g + 8` with a `1` below it, and the empty fuel mover goes (`bounceY_f0`, `fg_turns`). The right block's
other movers and the new one are now a level of their own, on a `1` above the old left block:

* with movers `h, g', ..` behind the fuel, Q walks over `h` and a transfer starts on `g'`, as in a nesting:
  `M[g', .., 3g + 8] 0 4 M[2h]` for odd `h`, `M[g' - 1, .., 3g + 8] 0 3 M[2h + 3]` for even `h` (`fuel_gap_odd`,
  `fuel_gap_even`). At bounce 100, `M[1 ..] 0 4 M[2, 34, 40 ..]` becomes `M[39 .. 11] 0 3 M[71]`;
* with nothing behind the fuel, Q walks over the new mover itself (`tail_any_odd`). The restart
  (`restart_any_gen`, the nesting's restart with anything below) starts a transfer on the `1` with no pairs, and
  `unnest_own1` with run 0 makes it a gap `4` of its own: `M[m + 2 ..] 0 4 M[g + 1]` becomes
  `M[m ..] 0 2 M[6g + 15, 4]` (`fuel_gap_solo`). At bounce 10,769, `M[1617, 388 ..] 0 4 M[1618]` becomes
  `M[386 ..] 0 2 M[9717, 4]`.

Not covered: `f = g + 1` from S0 or S2, or with an even gap, none of which occurs; and a right block of exactly two
movers, which `fuel_gap_head` reduces to `nest_tail_odd` or `nest_tail_even` on the new mover.

```sh
python3 holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/py/gen_fuelgap.py holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/lean/FuelGap.lean
holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/lean/check.sh                       # ALL CHECKED
```

## Every transfer start to 1.88·10^12 steps, in Lean (21 December 2026)

**Short answer.** `py/cover.py` matches each of the 21,913 transfer starts that `block_sim.py rule 1.3e6` meets
against the left tapes and side conditions of the Lean theorems, cell by cell. Every one is covered.
`lean/Boundary.lean` adds the eleven rare starts that the copy, drain, nesting, un-nesting and fuel = gap + 1 theorems
left out (kernel, axioms `propext` and `Quot.sound`). This is coverage of the starts that occur, not yet the
whole-tape invariant.

**What the new theorems say.**

* A nesting with only two movers on the right (bounces 17 and 30,359): Q walks over the last mover and the new
  transfer starts on the frozen run itself (`nest2_*`, via `tail_any_odd` and `tail_any_even`). Un-nesting follows:
  at bounce 17, `M[14, 1 ..] 0 4 M[1, 27]` becomes `M[11 ..] 0 3 M[42, 34]`, as `unnest_own0` then says.
* Fuel three pairs past an odd gap (bounce 586) or two past an even one (bounce 107,180): the copy runs out of fuel on
  its last bounce (`copy_odd_f3`, `copy_even_f2`) and the next start has fuel 0, which nests at once
  (`nest_head_zero`, `nest_head_zero0`; `f3_zero_odd`, `f3_zero0_odd`).
* On the reservoir: an even gap with a `1` right below its mover (`copy_even_bit`), a frozen `1` on a one-pair mover
  (`unnest_res1`), and an odd gap above the `1 1 0 0` that `nest_head_zero0` leaves (`frozen_1100`).
* Two moments where the tape merges into one block at the left end. At bounce 5,163 Q stands on no pairs above
  `1 1 1 0 0` and a one-pair mover on the reservoir; one bounce and the walk back give the single block
  `M[f-1, rest, a+6, reservoir, 1]` on `0^inf 1` (`merge_res`). At bounce 1,283,669 the start is right on
  `0^inf 1`; Q's run becomes the mover `a+6` at the far end (`bot_start`).

**What is left.** The invariant: a grammar of tapes that these theorems map into itself. `py/cover.py` shows which windows below the active gap occur; whether they form a closed
set is the open question.

```sh
python3 holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/py/cover.py 1.3e6    # all 21,913 covered (15 min)
python3 holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/py/gen_boundary.py holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/lean/Boundary.lean
holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/lean/check.sh                       # ALL CHECKED
```

## Fuel level with the gap, or one or two pairs past it, in Lean (21 December 2026)

**Short answer.** Apart from f = c + 1 in S1 (`fuel_gap_*`, twice), the run to 1.88·10^12 steps never meets these starts, but a proof has to: with a mover below the left block's top
gap and at least two movers on the right (the next one `h` at least two pairs), every relation between the fuel `f`
and the gap `c` now has a theorem. `lean/Cases.lean` proves the missing ones as nesting heads, ending in
`Q1 (n+2) 2 (w0 ...)`, which the tails of `Nest.lean` and `FuelGap.lean` (`nest_tail_*`, `tail_any_*`) finish for
any right block. Kernel, axioms `propext` and `Quot.sound`.

| start | theorem | what it does |
|---|---|---|
| `f = c`, c even | `eq_even_head` | walk, two bounces, then a fuel-0 start on the bare mover (`nest_head_zero0`) |
| `f = c + 1`, c even (c = 0: `p1_zero_head`) | `p1_even_head` | Q and its run become the mover `A + 6k + 7` (`turnA_gen`), then `turnB_gen` |
| `f = c`, c odd (c = 1: `eq_one_head`) | `eq_odd_head` | three bounces leave Q long on the bare mover; `turnC_gen` |
| `f = c + 1`, c odd, any run on Q | `fuel_gap_head_any` | `fuel_gap_head` for S0 and S2 as well as S1 |
| `f = c + 2`, c odd | `p2_odd_head` | `turnC_gen`, `turnD_gen` (mover `A + 6k + 8`, a `1` below), `turnE_gen` takes a pair of the next gap |

`py/cases.py` runs the coverage predicates of `py/cover.py` over a grid of generic starts. With a mover below,
the cases still open are a right block of one mover (`rl = 1`; the drain theorems take only some of them) and a
next mover with one pair (`h = 1`). With a frozen bit and run below, or at the left end, more stay open. Direct
simulation of each open case shows a nesting with a new separator shape and no halt
(`/mnt/project-files/g10-collisions/`).

**Toward the invariant.** A symbolic closure check at the level of bounces is in
`/mnt/project-files/g10-collisions/closure2.py`. Each bounce is a `bbtools.symtm` run, and the two sweeps over
blocks of movers are taken as `left_all` and `right_gen`. It finds no halt in 60,000 abstract tapes, but the set
does not close: the window of stack units that the abstraction keeps gives about 12,800 shapes. The next attempt
should abstract by whole separator frames, the stack grammar `B 1 M (X n M)*` of the collision census above.

```sh
python3 holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/py/cases.py              # open fuel/gap cases per shape (seconds)
holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/lean/check.sh                       # ALL CHECKED
```

## Which starts a theorem takes, as a Lean case split (23 December 2026)

**Short answer.** With a mover below the left block's top gap, every transfer start is taken by a theorem, for every
gap, every fuel, every run on Q of at least 2 pairs and every right block (one mover or more, every gap at least one
pair): `mover_below_taken` in `lean/StartCover.lean`. No case is open in that shape. Until now this was a scan of a
grid of sample starts (`py/cases.py`), and it left out a next gap of 1 and most starts with one mover on the right.
With fuel under the gap every start is taken whatever lies below the gap (`fuel_under_gap_taken`). This is about one
start at a time. The whole-tape invariant is still open.

**How it is stated.** Every transfer start is one shape, `Cfgm false c n0 (f :: rest) L`: the top gap `c`, the run
`n0` on Q, the fuel `f`, the other gaps of the right block and the tape below the top gap. `Taken a b` has one
constructor per transfer theorem (40 of them), with that theorem's own start and end, read from the Lean files by
`py/gen_startcover.py`; `taken_runs` gives the run. The case split is arithmetic on `c` and `f` (parities and
differences), proved with `omega`:

| fuel `f` | gap `c` | theorem |
|---|---|---|
| 0 | 0; at least 1 | `nest_head_zero0`; `nest_head_zero` |
| 1 | 0; 1; at least 2 | `p1_zero_head`; `eq_one_head`; `nest_head_one` |
| even, at least 2 | above `f`; `f`; `f - 1`; `f - 2`; `f - 3`; below | `nest_head_even`; `eq_even_head`; `fuel_gap_head_any`; `copy_even_f2`; `copy_odd_f3`; `copy_even` or `copy_odd` |
| odd, at least 3 | above `f`; `f`; `f - 1`; `f - 2`; below | `nest_head_odd`; `eq_odd_head`; `p1_even_head`; `p2_odd_head`; `copy_even` or `copy_odd` |

**Any next gap, or no next mover (`lean/NextAny.lean`).** The 14 theorems of the table other than the copies end
with the fuel running out and Q walking on the right block's next mover, and they were stated for a next gap of at
least 2. Their proofs use that only in four lemmas, the bounces that end a fuel. `NextAny.lean` proves those four
again in two more settings and then repeats the 14 proofs word for word (`py/gen_nextany.py` copies them from the
Lean files):

- `*_any`: a next gap `h` of at least one pair. A mover with a one-pair gap leaves the right sweep in state F, so the
  right end is met in F (`right_gen1`, `end1F`, `end0F`, 8 and 14 steps by `rfl`).
- `*_solo`: no next mover (`end1S`, `end0S`). Q then walks on its own frozen run, or on the mover it has just made.
  `QS T` is Q in its long form with a run of two pairs on the tape `T`.

`two_movers_taken` uses the `*_any` theorems, `one_mover_taken` the `*_solo` ones, and `mover_below_taken` joins
them. The earlier open list for one mover on the right (`Open1`) is gone.

**Other shapes below the top gap.** `fuel_under_gap_taken`: fuel under the gap (a nesting) is taken for any tape
below. `frozen_taken`: a frozen bit and a run of `m` pairs below, fuel at least the gap plus 2 (the `unnest_*`
theorems); for an even gap the bit 1 needs `m` at least 2, and the bit 0 needs fuel at least the gap plus 3 and `m` at
least 1. `left_end_taken`: the left end below, no gap left, fuel at least 3 (`bot_start`).

**Not covered.** A frozen bit below with fuel from the gap to the gap plus 1 or outside the bounds above, the left
end with fuel under 3 or with a gap left that the fuel reaches, a mover with no pairs directly below the top gap, and a run on Q under 2 pairs (`merge_res`
and the other boundary theorems take some of those starts). And the end of a taken start is a walking Q or the next
start, not yet shown to be one of these shapes again. The regular-set checker `tools/lean/TM/Cover.lean` does not
apply here, because the conditions compare two counters.

```sh
python3 holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/py/gen_nextany.py holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/lean/NextAny.lean
python3 holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/py/gen_startcover.py holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/lean/StartCover.lean
holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/lean/check.sh                       # ALL CHECKED
```

## Three experiments on the closure step (23 December 2026)

**Short answer.** The closure step is not done: no grammar of tapes is known that the transfer theorems map into
itself, and a local one does not exist (experiment 3). Three experiments say what an invariant has to look like. Halting starts exist once the tape below the top
gap is arbitrary, but they are rare and all carry one of ten short patterns. And random starts drawn from a simple
item grammar always reach a next start (none of 8,000 halts), with about 9 in 10 landing inside the same grammar.
All three are experiments on bounded runs, not proofs.

**1. Which starts halt (`c/start_halts.c`).** The tape is the real left end (`0^inf 1`, a mover, one pair), then
every bit string `L` of `n` cells, then a transfer start: gap 0 to 3, run 2 to 4 on Q, fuel 0 to 4 and four right
blocks, 240 starts per `L`, each run for 20,000 steps.

| cells of `L` | strings | strings with a halting start |
|---|---|---|
| up to 6 | 126 | 0 |
| 7 | 128 | 6 |
| 8 | 256 | 14 |
| 9 | 512 | 32 |
| 10 | 1,024 | 69 |
| 11 | 2,048 | 170 |
| 12 | 4,096 | 369 |

Every halting string to 12 cells contains one of ten patterns (left to right): `0000110`, `0000111`, `1000110`,
`1000111`, `0011110`, `0011111`, `01111110`, `01111111`, `11111110`, `11111111`. In the six of length 7 the pattern
is the whole string: a mover (`00110`) or its variant `00111` standing directly on two single bits with no pairs
between them, or two single bits with no pairs standing on `00111`. Containing a pattern is not enough to halt (at
12 cells, 777 of the 1,146 strings that contain one do not halt in these runs), so the patterns are a list of what
a grammar must keep away from the top, not a characterisation.

**2. Where grammar starts lead (`py/closure_census.py`).** The tape left of Q is read as items, nearest first: a run
of pairs and then a separator, which is a mover `M` (`00110`), the variant `J` (`00111`, what `nest_head_zero0`
leaves) or a single frozen bit. Starts are drawn at random from: movers below the top have a gap of at least 1,
frozen bits a run of at least 2 pairs, the left end is a mover on `0^inf 1`. Each is run cell by cell to the next
configuration of start shape.

| seed | starts | halt | no next start in 200,000 steps | next start inside the grammar | outside |
|---|---|---|---|---|---|
| 1 | 4,000 | 0 | 0 | 3,552 | 448 |
| 2 | 4,000 | 0 | 0 | 3,600 | 400 |

The ends outside the grammar are of three kinds: the left block is used up and a frozen bit stands on the left end
(about half), a frozen bit with a run of 0 or 1 pairs, and a mover with no pairs right below a frozen `0`. Many of
these come from starts that the real run may never meet (a frozen bit on top with fuel 0 or 1, for example), which
is why experiment 3 starts from the shapes of the real run.

**3. Iterating from the real run's shapes: a local grammar does not close (`py/closure_iter.py`).** The run from
blank tape meets 12,599 moments of start shape in its first 3·10^9 steps (`c/run_shapes.c`). Left of Q its items are
very regular: movers with one pair (the reservoir, on the left end), movers with three pairs or more, a frozen `0`
or `1` with a run of three pairs or more or a frozen `1` with none, and `00111`, in 13 adjacent pairs only. The
grammar tried is the local one: the whole start read as a chain of tokens (fuel, right block, Q and its run, the
items on the left), gaps capped at 3, with the set of adjacent token pairs and the triples (fuel class, fuel minus top
gap, top item). Each round draws 20,000 random starts from the grammar, runs each to the next start shape
(`c/next_start.c`) and adds what is new.

| round | token pairs | triples | halting starts drawn |
|---|---|---|---|
| seed (real run) | 78 | 28 | |
| 0 | 117 | 81 | 0 |
| 1 | 187 | 110 | 0 |
| 2 | 247 | 120 | 1 |
| 3 | 338 | 144 | 4 |
| 4 | 383 | 147 | 11 |
| 5 | 389 | 148 | 7 |
| 6 | 389 | 148 | 9 |

It does stop growing, but at five times the seed and with halting starts inside (for example three frozen `1`s with
no pairs on the left end, or `00111` and an empty mover under a frozen `1`). So the set of shapes that a local
grammar with capped gaps generates from the real run is not safe. The first round already leaves the real shapes:
with the gaps above the cap drawn at random, a top gap runs down to one pair above a frozen bit, two `00111`
stand in a row, and the right block gets one-pair movers in new places. What keeps the real run away from this is the arithmetic between levels (the fuel
is about twice a gap of the level below, and the gaps of a block follow the tripling rule), which a capped grammar
forgets. This agrees with the section "Toward a non-halting proof" above, now with a measured failure.

**What this changes.** The closure step needs an invariant that carries exact relations between the fuel and the
gaps, not a list of local shapes, so no list of lemmas falls out of the census yet. The remaining small cases of the
case split (a frozen bit with fuel at the gap or one more, a mover with no pairs below the gap) stay open: whether
the run needs them depends on that invariant.

```sh
gcc -O2 -o /tmp/start_halts holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/c/start_halts.c && /tmp/start_halts 8 20000
python3 holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/py/closure_census.py 4000 200000 1 2 MMMJ01      # about 2 minutes
gcc -O2 -o /tmp/run_shapes holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/c/run_shapes.c && /tmp/run_shapes 3000000000 14 40 > /tmp/real.txt
gcc -O2 -o /tmp/next_start holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/c/next_start.c
python3 holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/py/closure_iter.py /tmp/real.txt 3 20000 2000000 10 6 /tmp/next_start   # about 3 minutes
```

## Pages

- [`pages/holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/explainer.html`](../../pages/holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/explainer.html)
- [`pages/holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/proof-status.html`](../../pages/holdouts/1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/proof-status.html)

## No halt in the first 10^1000 steps, in Lean (27 December 2026)

`far_11 : Runs t11 1000` in [`FarRun3.lean`](../1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/lean/FarRun3.lean): this machine makes 10^1000 steps from
blank tape without halting (`native_decide`, about 80 seconds). The program behind it moves whole crossings of a cursor at once and
follows the meetings of cursors cell by cell; it is proved correct for all twelve machines of the cursor core together. See the same
section in [`1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---`](../1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/README.md). The machine stays open.

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RD1LF_0LA---`](../1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RD1LF_0LA---/README.md): rename A→D, B→E, C→B, D→C, E→A, F→F and exchange left and right; it is this table started in state E, in a mirror
- [`1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LC---`](../1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LC---/README.md): rename A→D, B→E, C→A, D→B, E→C, F→F and exchange left and right; it is this table started in state C, in a mirror
- [`1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LD1RF_0RB---`](../1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LD1RF_0RB---/README.md): rename A→D, B→E, C→C, D→A, E→B, F→F; it is this table started in state D
- [`1RB1LC_1LA0RE_0LD---_1RE0LF_1RF0RD_1LD0LB`](../1RB1LC_1LA0RE_0LD---_1RE0LF_1RF0RD_1LD0LB/README.md): rename A→B, B→A, C→E, D→F, E→D, F→C and exchange left and right; it is this table started in state B, in a mirror

<!-- end of related machines -->
