# 1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD---

bbchallenge id 152108. Halting from blank tape is open. The tape is a few large blocks of `1110` separated by short defects, rewritten as `10011110` by the sweeps.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RA |
| B | 1LC | 0RE |
| C | 1LE | 0LD |
| D | 0LB | 1LB |
| E | 1RA | 0LF |
| F | 1LD | --- |

## What it does

With `u = 1110` and `w = 10011110`, at step 4,797,529,835 (head in E at the right end) the tape is

    u^3608 1^5 u^2 1^3 u^11238 1^3 u^2 1^2 u^2 1^2 0 u^1167 1^7 u^2 1^374 u^4 1^6 u^526 1^8 u^2 1 u^2 1^3 u^783 1^2 0 u^3 1^2 0^2 E>

and at the next left extension the same blocks read `w^1804 ... w^5618 ... w^583 ...` (the sweeps rewrite the tape
eight cells at a time; those sweeps are the Lean rules). The large blocks change irregularly: 888, 1502, 22, 120, 286 at step
1.25·10^8; 2000, 5064, 646, 983 at 1.36·10^9. The width grows like sqrt(t) (19,664 at step 3.95·10^8, 69,788 at
4.80·10^9).

## The block rule: one trip at a time

A *trip* runs from one moment "E on a new leftmost cell" to the next. At those moments the tape is `0`, then groups
`a.b = 1^a (01)^b` separated by `00`. A block `(11110100)^n` is `n` groups `4.1`; a wall between two blocks is a few other
groups. The run at trip start 14,000 and after, `python3 py/trip.py list`:

    2.1 4.1 4.1 4.1 4.1 6.1 2.1 7.1 4.1 4.1 4.1 4.1 4.1 8.1 7.1 1.1 5.2 5.0
    2.1 4.1 4.1 4.1 4.1 4.1 6.1 4.1 1.1 4.1 4.1 4.1 4.1 5.2 6.2 5.1 8.2 5.0
    2.1 4.1 4.1 4.1 4.1 4.1 4.1 8.0 1.1 7.1 4.1 4.1 4.1 5.2 6.2 5.1 8.2 5.0

- **Passing.** The head crosses any groups `a.1` with `a >= 2` and brings them back unchanged. Each trip puts one new `4.1`
  behind the leading `2.1`. (Lean, any list.)
- **Turning.** The list changes only where the trip turns. At `6.1 1.1 k.1` the last group `a.1` in front becomes
  `(a+2).1`, the wall's 1.1 stays and `k` becomes `k+3`. (Lean.) What happens at the other turning groups:
  `py/trip.py table`.
- **Steady phase.** If the group in front is `4.1` (a block), the wall comes back as `6.1 1.1`. So a block of `m` words lasts for
  `m` trips with the same number of steps and the same depth, its words move one by one to the left end, and a run of
  `3 m` ones grows behind the wall. (Lean, `phase`.)
- **Jump.** When the block is used up, the group in front belongs to the next wall, and the turning wall itself changes
  (Lean, `block_ends`). The trips then work through the run of ones, which makes the new blocks and walls: these are the
  splits and merges.

So the long stretches of equal depth are blocks being used up. Up to step 6·10^9 the stretches of more than 800 trips
are 1423, 917, 2473, 926, 2531, 944, 4156, 1557 trips long, and each is one steady phase (1389, 882, 2438, 891, 2496, 909, 4121 and
1523 trips counted down to the last 24 words, plus the end of the block).

**The slip at the right end.** Every 8th visit to the right end goes 15 cells deep. Among the first 89 such visits (3·10^9
steps) the gap differs from 8 eight times, the last time (47) between steps 391,802,143 and 756,275,042. These are the
times when the block nearest the right end is used up: after the start-up (first 5.3·10^5 steps) that happens only inside
one of the eight windows or at most 13 trips before one. In the last window end blocks of 1424 and of 920 words are
used up, and during 1,389 trips in a row no trip reaches the right end.

**One trip is a finite transducer.** Only 125 different crossing sequences (the states at the successive crossings of a
cell border, at most 20) were seen on the run and on 4,000 random tapes, joined by 181 edges. `c/trips.cpp` uses
this to take very many trips in one step, exactly: no halt in 10^70 trips from blank tape, nor in 10^47 and
10^61 trips of the same table started in E and in F (the two related machines below). All needed edges were in the table.

## The jump rule: only runs of 1s matter, and only mod 8

A jump is everything between two steady phases: 35 to 402 trips in the last 12 jumps below step 2·10^10, counted from 24 trips before the
block is used up. For each of them, every long block was made 1 to 16 words (or cells, for a run of ones) longer and the jump was run again:

- **A block of 8-cell words** never changes the jump: the same number of trips, the same walls, and that block is longer by the
  same amount at the end (60 blocks, 16 lengths each).
- **A run of ones** either stays a run of ones and has no effect either, or it is turned into a block, one word for every 8 ones.
  Then its length mod 8 decides the jump, and nothing else about it does. For the jump after the phase from step 4,734,741,325, `k + 0, 1, ..., 7` ones
  give 49, 54, 58, 78, 50, 48, 74 and 62 trips and different walls; `k + 8` gives the first again with one word more
  (as long as the new block is not itself used up in the jump).
- **A short block** (less than about as many words as the trips that end at it) is used up inside the jump, and then it does matter.

So a jump is a finite rule on the walls and the residues mod 8, and on the sizes it is `n + c` or `(k - c)/8`. In a phase a block of `n` words
becomes `n` words at the left end and `3 n` ones. Three jumps of the real run are proved for **every** size of all their
long blocks (`lean/Jump.lean`), with a simulator checked in Lean that runs on tapes with open block sizes (`lean/Sizes.lean`).

**In general** (`lean/General.lean`, kernel): the rule holds for every jump, not only for these. Let `k` trips lead from one tape to another. If every
marked block, of any of the eight rotations of `11110100` or of runs of 1s taken as `11111111`, has more than `4 k` words, then the same `k` trips are
made for all other sizes above `4 k`, and the resulting tape is the same except that each block is longer or shorter by the change made at the start.
In particular a run of 1s counts only modulo 8 (`ones_mod_eight`). The proof uses the table of crossing sequences (`lean/Table.lean`, 125 sequences, 181
edges, each checked): when a trip crosses a block, all but at most four of its words are read in the same way. The rule is about trips that stay in this table;
all trips of the deep runs do. The bound `4 k` is what the proof needs; in a phase the block in front loses one word per trip.

There is no short list of jumps: the walls keep taking new forms, and trips that reach the right end carry its slow changes
into every jump.

## What a halt needs

`python3 py/trip.py halts`: no wall of one or two groups (`a <= 9`, `b <= 5`) between regular groups halts a trip. Two of the small groups
`1.0`, `2.1` side by side with one of 23 pairs behind them do, for example `2.1 2.1 5.0 2.0`; each of the 23 starts with `5.0`, `5.1` or `5.3`.
More irregular groups behind the wall give a few further halts, such as `2.1 2.1 5.3 2.1 4.1 13.5 1.1`. A few random walls halt without two small groups;
those have a `0.b` or a `1.0`, for example `5.1 0.2 1.0 5.0 2.0`, and the run has neither inside the tape.

In 1.05 million trips outside steady phases (the three starts of the table, each to at least 10^27 trips) two such small groups
stood side by side inside the tape once, with a harmless `7.1` behind them. A `1.0` inside the tape was never seen in 958,000 such trips of shorter runs. Nothing excludes the
halting walls, though: of 1.5 million made-up tapes that obey the rule for neighbours seen in the run (a group `a.0`, or `a.b` with `b >= 3`, is followed by
`1.1`, `2.1`, `2.2` or `3.2`, or by a last group `1.0`), three halt in the next trip, all three with `2.1 2.1 5.b`. Tapes put together at random from
neighbouring groups of the run get two small groups more often (386 of 60,000 tapes within 100 trips), and none of them halted in that time.

**Where the pair comes from.** No rule that ignores the sizes of long blocks can exclude two small groups for the run from blank tape: when the long blocks and runs of 1s of its tapes are given random
sizes between phases (the jump rule says that only residues and the order in which blocks are used up can matter), `6.1 2.1 2.1 a.b` appears,
about once in several hundred thousand irregular trips. In all cases seen `a` was at least 6. By the trip table, a `5.b` behind two groups `2.1` can only come from `2.1 a.b` with
`a` from 3 to 7 that the trip enters with the crossing sequence `BBEDABEF`, among the windows of 21 cells that occur (with the table of 125 sequences). In 300,000 stretches of tape collected from such runs that
sequence met a group `2.1` ten times, always the second one of an existing pair, with `7.1` or `9.1` behind it, although `2.1 3.1` and `2.1 4.1` occur thousands of times. In these
runs (more than 7 million irregular trips), and in 145,000 tapes joined at long blocks from pieces of their tapes (16 million trips), nothing halted.
So the halts seem to be blocked by how a trip arrives at a group, not by which groups stand side by side. This is observation, not proof.

**Not found: a set of tapes that is closed under trips and has no halt.** Windows of 5 to 26 cells, and windows of 1 to 3 groups with
`a`, `b` cut off at 6 to 10 and their residues, all reach a halt. The list of groups keeps making new triples.
The next section repeats this with longer windows.

## If the lengths of the blocks were free

A proof would be easier if it could ignore how long the blocks are. So take the larger set of runs in which the length of every long block may be changed at any time.
Does one of those halt? None was found (`c/pieces.cpp`; long means at least 12 words):

- **Lengths free.** The run from blank tape with its block lengths changed at random all the time: no halt in more than 200 million trips. (Some of these used the older table of
  125 crossing sequences; every trip that left it was run directly and did not halt.)
- **Order free too.** Walls of such runs, joined in any order with a block of 12 to 17 words between them, run, cut into walls again and joined again, up to about 28 times over:
  no halt in more than 90 million trips and more than a million different walls. In these walls a pair `2.1 2.1` stands 1,047 times, always with a group of at least 6 ones behind it, and
  `1.1 2.1` 440 times, with 6 to 9 ones behind it. A group `a.0` is only ever followed by `1.1`, `2.1`, `2.2` or `3.2`; a `0.b` or a `1.0` never stands inside.
- **Built from short pieces.** Take only the pieces of `K` cells of these walls, build tapes from overlapping pieces, add the pieces that a trip makes, and repeat. For every `K` tried
  this ends in a real halt, though mostly later as `K` grows: with `K = 16` in the first round of 20,000 trips, 20 in the 3rd, 24 in the 7th, 30 in the 9th, 36 in the 5th, 42 after 1.2 million trips, 50 after more than 3 million
  (one halt in three runs, with about 8 million pieces by then). The halts have the same form, for example `2.1 2.1 6.1 5.0 1.1` and `2.1 5.0 1.1 6.1 5.0 1.1`.
  Before any piece is added, 100,000 tapes built from the 6,270 pieces of 24 cells do not halt at all.

So no rule about windows of up to 50 cells can be closed, while whole walls between long blocks show no halt. If there is a proof without block lengths, it has to
follow whole walls, not windows. These are experiments; none of this is a proof.

## When two walls meet

Write `a` for a plain group `a.1` with `a >= 2`, and keep `a.b` for the others (*special* groups). Plain groups are inert: a trip passes them and brings them back unchanged. So a
tape is a list of numbers, and the only thing that moves is the leftmost special group. Trip starts of the run after start 14,000:

    2 (4)^14 6 (1.1) 7 5 (5.1+101)        a trip turns at the 1.1 and uses up the number in front of it
    2 (4)^15 9 (1.1) 10 5 (5.1+101)
    2 (4)^15 (6.2) (2.2) 4 16 5 (5.1+101)     the 9 changes the special group
    2 (4)^16 (9.2) 4 16 5 (5.1+101)
    2 (4)^17 14 16 5 (5.1+101)            it has merged into plain numbers; now the next special group moves

- **What a meeting is.** A special group walks left, uses up one number after the other and leaves plain numbers behind it (in a block `4 4 4 ...`: `6 (1.1) k`, with `k` growing by 3 per trip).
  When it reaches the plain numbers of the next wall they change its form, until it turns into a plain number itself. Then all groups up to the next special group are plain.
- **So the walls that arise are lists of plain numbers.** Among 756,896 different plain walls of the joined runs above every pair of neighbours occurs (numbers from 18 on taken mod 8).
  The triples most clearly missing are `2 2 3` (262 expected) and `x 4 2` for most `x`. No linear rule mod 2, 3, 5 or 7 on the numbers and their places holds.
- **Lists that halt.** Random plain lists, with no regard to the run, rarely halt: of 200,085 lists of up to 16 numbers from 2 to 7, without `2 2 2` and `2 2 3`, 27 did. The lists found contain `2 2` followed by small numbers, such as `2 2 3 4`,
  `2 2 6 3 6.0` and `2 2 6 6 5 1.0`, or a longer row of 2, 3 and 5, such as `2 3 2 5 2 5 4`.
- **Where `2 2` comes from.** Usually in two trips: `a 2 s` with `a` odd, at least 5, and a special group `s` becomes `(..) 1.1 2 c`, and then `.. 2 2 c`. In the walls `2 2` is followed by a number from 6
  on (one 4 in 640 cases). For 2 and 3 there is an exact reason: `py/before.py` goes back one trip through the whole table (trips that cross no border more than 20 times) and finds no cells behind `a 2`
  that give `1.1 2 2` or `1.1 2 3`; for `c` = 4 there are 2 ways, for 5 there are 5, for 6 there are 11. With a 6 in between, `1.1 2 6 3` can be made (97 ways).
- **Aimed joins.** 19 million trips on joins that prefer walls with `2 2` or `a 2 6` (`groups aim`) did not halt. `2 2 6` came up more than 10,000 times and was never followed by 3, 4 or 5,
  and 499 times `2 2 6 6 3` was always followed by a number from 8 on. At the right end of a tape, `2 2 6 5 1.0`, `2 2 6 6 3 6.0` and `2 2 6 6 3 5 5.0` do halt.

A rule behind this has not been found:

- **Neighbours only.** Allow every plain list whose rows of `K` neighbours have been seen, run it, add the new rows, repeat (`groups close`). With `K = 3` and 4 this halts from the first or second
  round on, at `2 2 6 5 1.0`; with `K = 5` and 6 also, later.
- **With memory.** Remember everything since the last `2 2` or `a 2` (`a = 1 mod 4`) as long as only 6, 2 and at most two more numbers followed. The halts then need about 10 rounds or more
  (for example `2 2 6 6 6 6 6 5 1.0`), but they come: 32 in 23 million trips.
- **Exact sets.** The tapes that halt within `n` trips form a regular set. Among tapes with the 20-cell windows of the run, its smallest automaton has 2,767, 13,204, 61,661 and 279,961 states for
  `n` = 1 to 4, so this set does not close either.

**Memory only where a halt needs it** (`groups refine`). Allow all pairs of neighbours that have been seen. When that leads to a halt, cut the list to its shortest bad ending, forbid the rule to
glue that ending together, and start again. This gives much smaller rules than the ones above (about 50 to 100 contexts), and it shows what the halts are:

- After about eight minutes (four runs side by side) there are 50 bad endings of at most 13 groups. All reach to the right end of the tape. 48 contain `2 2`, then any number of 6s, then 2, 3 or 5; the other two
  begin with `2 3 2 8`. In the turns with nothing bad the rule survived up to 2.7 million trips, but new endings kept coming, 17 in the last three minutes, so it has not closed.
- **One 4 disarms them.** With a single `4` between `2 2`, `2 2 6`, `2 2 3` or `2 2 6 6 3` and a random ending, the halts drop from 6 to 30 in 1,000 to less than 1 in 1,000 (`groups tails`). So these halts need
  the right end of the tape close behind the `2 2`; behind a long block they are gone. The few that remain have a second bad ending of their own.
- **One form halts behind a block too:** `2 2 6 ... 6 3 2 x` with `x = 4 mod 8`, on about 5 of 100 ordinary tapes, whatever stands behind it. All other `x` from 2 to 17 gave no halt in about 1,500 tapes each.
- **The walls come within one number of it.** Joined walls contain `2 2 6 6 6 3 2 3`, but `x` = 4 or 12 never came up, also not in 3.5 million more trips of joins aimed at exactly this form. `a 2 3 2 4` with `a = 1 mod 4` is
  common in the walls; it led to no halt.

So two separate things are left to show: that `2 2 6 ... 6 3 2 x` with `x = 4 mod 8` never arises, and that no bad ending arises at the right end. Neither is proved, and a rare halt is still possible.

## What is proved

- Lean, kernel (`lean/Rules.lean`, from `py/rules.py`): the sweep rules

    L A> (1)^n R -> L (1)^n A> R
    L A> (01001111)^n R -> L (01110111)^n A> R
    L A> (10100111)^n R -> L (10111011)^n A> R
    L (10100111)^n B> 0 R -> L B> 0 (01001111)^n R
    L A> (11010011)^n R -> L (11011101)^n A> R
    L (11010011)^n C> 1 R -> L C> 1 (10100111)^n R
    L (11101001)^n D> 10 R -> L D> 10 (10100111)^n R
    L 10 E> (00111101)^n R -> L (01110111)^n 10 E> R

- Lean (`lean/Trip.lean`): the trip rule. Kernel, for every list, every tape on the right and every length:
  `right_pass`, `left_pass` (crossing), `trip_wall` (one trip that turns at the wall), `phase` (`m` trips cost `m * tripCost`),
  `block_ends` (the jump), `trip_merge` (the turn at `1^a 0101 00`). With `native_decide` for the first 244,337 steps from blank tape:
  `reach₀`, and `phase₀`, a phase of 35 trips of the real run with 3,931 steps each.
- Lean (`lean/Sizes.lean`, kernel): `trips_sound`, the simulator with open block sizes is right for every size. `lean/Jump.lean`
  (`native_decide`): `jump1`, `jump2`, `jump3`, three whole jumps of the run (35, 49, 77 trips) for every size.
- Lean (`lean/General.lean`, kernel, with the generated table `lean/Table.lean`): `trip_sound`, a path in the table is a run of the machine; `jump_general`,
  `jump_run`, the jump rule for any number of trips and any number of long blocks; `ones_mod_eight`, the same for one run of 1s.
- Lean (`lean/Blank.lean`, generated): the halting configurations, no halt in 10^4 / 10^7 steps.

Everything under "What it does" is observation from simulation, not proof. So are the stretches, the slip and the
deep runs under "The block rule".

## Open

Halting. The change made by one trip and by one jump is known (above). What is not known is which lists of groups can come up at the turning place in
the long run: a halt needs a list there that makes F read 1, and no invariant that excludes it has been found.

## For later

Parked on 25 December 2026. Where to go on:

- Prove that the crossing sequence `BBEDABEF` never enters `2.1 a.b` with `a <= 5`, or that `a >= 6` whenever `1.1 2.1 a.b` stands in the tape and the trip passes it. This would exclude
  nearly all known halting walls. It needs a statement about which of the two ways of crossing a long block can meet which wall.
- The few halts without two small groups (with a `0.b` or `1.0`) and the right end need their own argument.
- The walls that arise when two meet are lists of plain numbers ("When two walls meet"). What is missing are the two statements at the end of
  that section. The first is about a fixed form inside the tape, so going back trip by trip from it (`py/before.py` does one trip) is the natural next step.
- The table of 125 crossing sequences holds what the run needs. Joined tapes need a few more. `py/trip.py edges20` gives all trips that cross no border more than 20 times
  (179 sequences, 279 edges); no trip of the experiments above that was run with it needed more.

## No halt in 10<sup>23</sup> steps, in Lean (27 December 2026)

`rsim_long` (`lean/RSimLong.lean`, `native_decide`): no halt in the first 10<sup>23</sup> steps from blank tape, by the
checked accelerated simulator `tools/lean/TM/RSim.lean`, in which every move and every jump over repeated stretches is
proved. It uses no rule of this folder. The bound in Lean was 10<sup>7</sup> before. The machine stays open.

```sh
holdouts/1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD---/lean/check_big.sh      # 99 s
```

## Reproduce

```sh
tools/c/tokrun 1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD--- 6000000000 w=10011110,u=1110 LR 100000
cd holdouts/1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD---
python3 py/trip.py list 30; python3 py/trip.py table
g++ -O2 -std=c++17 -o /tmp/trips c/trips.cpp -lgmpxx -lgmp
python3 py/trip.py edges /tmp/edges.txt; python3 py/trip.py start A /tmp/state.txt
/tmp/trips /tmp/edges.txt /tmp/state.txt /tmp/log.txt 60
g++ -O2 -std=c++17 -o /tmp/pieces c/pieces.cpp; python3 py/trip.py edges20 /tmp/edges20.txt
python3 py/trip.py start A /tmp/state.txt; /tmp/pieces walls /tmp/edges20.txt /tmp/state.txt /tmp/walls.txt 300 1
/tmp/pieces close /tmp/edges20.txt /tmp/walls.txt 24 60 1
g++ -O3 -std=c++17 -o /tmp/groups c/groups.cpp; /tmp/groups close 3 -1 240 1; /tmp/groups close 3 2 240 3; /tmp/groups aim /tmp/walls.txt 240 4
/tmp/groups refine 2 60 1 /tmp/bad.txt; /tmp/groups tails 60 1 "2 2" "2 2 3" "2 2 6 6 6 3 2" "2 2 6 3 2 3"; python3 py/before.py; python3 py/before.py 6 3
cd ../..
python3 holdouts/1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD---/py/rules.py > holdouts/1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD---/lean/Rules.lean
. /etc/profile.d/lean.sh && holdouts/1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD---/lean/check.sh
```

## Deciders tried (F11, 13 November 2026)

None closes. Each reaches a halting configuration in its abstraction, which says nothing about halting.

- n-gram CPS (`tools/c/ngramcps.c`), equal widths on both sides: a halting local configuration is reached with plain up to width 22, history 1 up to width 20, history 2 up to width 20, history 3 up to width 18, LRU history up to width 4 (larger widths ran out of the 150 s or 60 million configuration budget).
- n-gram CPS with every cell tagged by its position mod p: fails for p = 2 up to width 20, p = 3 up to width 16, p = 4 up to width 16, p = 6 up to width 16.
- n-gram CPS where each side also carries the state of a small automaton that has read that side from the far end (every automaton with up to 3 states on both sides, or 4 states on one side), with position mod 1..4 and widths 4, 6, 8: no closed set without a halt in all 120 parameter sets.
- Run-length windows (the K nearest runs of equal macro cells on each side, run lengths kept exactly below T and mod M above): fails for all 72 parameter sets (cells of 1 to 4 bits, K = 2, 4, 6, T = 2, 4, M = 1, 2, 4).
- Two-automaton closed tape language by SAT (a deterministic automaton reading each side inward, n states each, CaDiCaL): no solution for n = 2..7; n = 8 not finished in 150 s.

## Where a halt can come from

`lean/Route.lean` (kernel, written by `py/route.py`): `halt_route`, two steps before any halt the machine is in one
of: C with 1 two left, 1 left, 0 under the head.

## Pages

- [`pages/holdouts/1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD---/explainer.html`](../../pages/holdouts/1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD---/explainer.html)
- [`pages/holdouts/1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD---/proof-status.html`](../../pages/holdouts/1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD---/proof-status.html)

## A long run in Lean: no halt in 10^27 steps (27 December 2026)

`no_halt_27` ([`lean/SpanRun.lean`](lean/SpanRun.lean), `native_decide` with compiled code, `lean/check_spans.sh`): the machine makes
10^27 steps from blank tape without a halt (Lean had 10^23). The tape is a list of irregular spots and of stretches between them,
each one word repeated many times. What the head does at a spot depends only on the spot, the side, the state and a few copies of
the words around it, so each meeting is run once and remembered. When the last meetings repeat the ones before them, the cycle is
run once more with the lengths of the stretches as variables, and then all the cycles that the lengths allow are done at once.

The program is [`tools/lean/TM/Span.lean`](../../tools/lean/TM/Span.lean) and `TM/SpanFind.lean`, `TM/Meet.lean` extended from the pattern `0101...` to any
repeated words. Every move is proved for every machine (`move_ok`, `moveRest_ok`, `jump_more`, `far_sound`, kernel). Only the
choice of the meetings, words and cycles is unproved, and a wrong choice can only make the check fail. A bounded run says nothing
about later steps.

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE---`](../1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE---/README.md): rename A→B, B→C, C→D, D→E, E→A, F→F; it is this table started in state E
- [`1RB---_0RC1RC_1RD0LE_1RE0RB_1LF0RA_1LC1LF`](../1RB---_0RC1RC_1RD0LE_1RE0RB_1LF0RA_1LC1LF/README.md): rename A→F, B→C, C→D, D→B, E→E, F→A and exchange left and right; it is this table started in state F, in a mirror

<!-- end of related machines -->
