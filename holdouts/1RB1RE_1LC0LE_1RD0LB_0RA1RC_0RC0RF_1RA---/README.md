# 1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---

bbchallenge id 116343. One of the six-state holdouts whose halting from blank tape is open. Group G07
(fixed/sqrt growth), family **nested run counter, x10/3 per epoch**.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RE |
| B | 1LC | 0LE |
| C | 1RD | 0LB |
| D | 0RA | 1RC |
| E | 0RC | 0RF |
| F | 1RA | --- |

## Status

Open; conjectured not to halt. No closed invariant was found in the dedicated pass of 15 November 2026; what was
settled instead:

* The machine is exactly a rewriting system with twelve local rules on two stacks (`lean/Macro.lean`, kernel), and
  it halts only through the rule `A> 111`.
* **No halting case exists among short left contexts.** Call an *excursion* the run from "A on blank tape at the
  right end of the written tape" to the next such moment. For *every* tape to the left (not only those of the run
  from blank tape), every excursion that reads at most 60 cells left of where it starts ends in another such moment
  without halting: 200,500,042 cases, none halts (`c/excursion_tree.c`, a complete case tree by direct simulation).
  So the epoch map has no halting case whose outcome is decided by 60 cells of context; a halt would need the head
  to go further left than that in one excursion and then meet something no shorter context produces.
* **There is a halting excursion.** With 10,784 suitable cells to its left, the machine started in state A on blank tape
  halts after 6,884,155 steps (`py/halting_left.py`, a plain simulation). So "it never halts, whatever stands to the
  left" is false, and a proof has to use which left tapes the run from blank tape builds. See "A left tape that halts".
* **A description of the left tapes alone will probably not give a proof.** With a suitable counter every word seems to be
  reachable, the halting one too, so a proof would have to follow the actual value of the counter. Checked by replaying
  cases, not proved. See "Which left tapes the run builds".
* Every rule found continues without halting, and the accelerated simulation runs 8,000 epochs (about 10^8021 steps)
  from blank tape without a halt.
* Why a proof is still missing: the natural invariant, "any tape to the left, A at the right end", is false, and
  excursions go arbitrarily deep (through chains of runs of 2 and units); the configurations inside an excursion
  tie the tape left of the head to the tape right of it over unbounded distances, and no finite-automaton
  certificate of the kinds tried captures that (see "Certificate searches that fail").

## Halts only if the stack map reaches a small case (8 December 2026)

This machine is one of four holdouts with one table. A stack map phi on the whole tape, proved in Lean for all four
in `holdouts/1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD/lean/` (`Stack.lean`, `Twins.lean`, kernel), shows that this
machine halts only if the orbit of phi from its start stack reaches one of a few small uncovered cases. The orbit
stays covered for about 2.34 million steps of phi, no small case halts in a plain scan, and a random model gives
about 9e-14 per event for meeting one. Details in
[that README](../1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD/README.md).

**No halt in the first 10^140,359,000 steps (27 December 2026).** Proved in Lean for all four machines of this table, by leaps
over 2^27 epochs of the counter (`long116343` in `holdouts/1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD/lean/EpochsRun.lean`; the
last evaluation trusts the compiler). See [that README](../1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD/README.md).

**No halt in the first 10^17120 steps by Lean's kernel alone (27 December 2026).** The kernel runs 16,384 epochs of the counter, by the leaps of `Epochs.lean`. About 10 seconds, 2 GB. (`time_kernel116343`, `holdouts/1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD/lean/LongKernel.lean`)

## Symbolic class search (13 November 2026)

The engine with several free counts of `holdouts/1RB0LE_1RC---_0RD0RE_1LE0RB_0LA0LF_0RC0LD/py/closure/` (programs, not Lean), with the tape
mirrored so that the right end is the near end:

```sh
D=holdouts/1RB0LE_1RC---_0RD0RE_1LE0RB_0LA0LF_0RC0LD/py/closure
export BBM=1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA--- BBEV=0 BBMIRROR=1 BBNODE='^00 \(1\)\^n' BBMOD=1
python3 $D/pclosure.py bfs /tmp/c116343.json 5 900
```

A node is the tape `... 1^n 0 0 A>` with n >= 20 (the active run at the right end, no units); a class is such a tape
with n and every other run or block of at least 20 words free. Each class is run symbolically to the next node, for
all values at once and every residue. In 15 minutes: 2,517 classes cut into 67,561 pieces; every piece reaches a
node, **none halts**, none is undecided. The set is not closed (555 classes still queued; the list of runs left of
the active one keeps getting longer), as for the relative 1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD. A plain simulator
agrees on a random sample of 200 classes (8,165 piece runs, 0 problems).

## What it does

Read the tape, at the moments the head is in state A just right of the last written cell, as a list of **runs of
1s separated by single 0s** (two adjacent 0s are an *empty run*, of length 0). A run of length 1 is a *unit*;
`u^k` is k units in a row. The tape is then always

    ... runs ...  [a]  u^B   A>

with one long *active* run `a` followed by B units. Everything happens at the right end:

* **cycle** (`cycle` in `lean/Rules.lean`, 6B+39 steps): the head walks left over the units to the active run,
  takes 3 cells from it and comes back writing 5 more units: `[a+3] u^B  ->  [a] u^(B+5)`.
* The cycles repeat until the active run has 0, 1 or 2 cells left: an *epoch* ends, and what happens next depends
  on `a mod 3`, and on the run to the left of the active one:
  * **a = 1**: the active run is now a unit itself; the active run becomes the next run to the left (the units
    merge). Its own cycles start.
  * **a = 0** (two adjacent 0s): the run on the left gives up one cell (`q0_unit`: a unit disappears; `q0_long`:
    a long run shrinks by 1 and merges with the new run), and the B units are filled into one new run of 2B+11.
  * **a = 2** after a long run `x+3` (`q2_long`): that run loses 3, 7 units join the units before the 2, and the B
    units become a new run of 2B-1. After an empty run or blank tape (`q2_zero`, `q2_blank`): the m units before
    the 2 become a run of 2m+4 (2m+6 after an empty run), then 6 units, then a new run of 2B-5.
  * only units, blank on the left (`units_blank`): they become one run of 2B+11.

Since B grows by 5 for every 3 cells taken from the active run, the new run is about 2·(5/3)·a = **(10/3)·a**: each
epoch multiplies the tape by about 10/3 and the step count by about (10/3)^2, which is why the tape grows like
the square root of the step count. Which branch is taken is decided by `a mod 3`, a residue of a number that is
roughly multiplied by 10/3 every epoch, so the branches come in a pseudo-random order (in 8,000 epochs: 2,634
times 0, 2,629 times 1, 2,737 times 2). The runs left of the active one form a short second-level counter that the
branches decrement, refill and occasionally merge away; in 8,000 epochs it never held more than one long run and
one block of units, and its long run never exceeded 32.

The first epochs (`python3 py/epochs.py 16`):

    epoch     3  step          21645  runs: 4 u^6 [338] u^3      (active run mod 3 = 2)
    epoch     4  step         216882  runs: u^14 [1122] u^3      (active run mod 3 = 0)
    epoch     5  step        2338267  runs: u^13 [3753] u^3      (active run mod 3 = 0)
    epoch     6  step       25890901  runs: u^12 [12523] u^3     (active run mod 3 = 1)
    epoch     7  step      287483938  runs:  [41778] u^3         (active run mod 3 = 0)
    ...
    epoch    14  step       [~10^15]  runs: 32 u^4 [191048923] u^3   (active run mod 3 = 1)
    epoch    15  step       [~10^16]  runs:  [32] u^318414878        (the run 32 becomes active)

## Where it could halt

The only halting transition is F reading 1. F is entered only from E reading 1 (`0RF`), and E from A reading 1
(`1RE`) or B reading 1 (`0LE`, moving left: then F reads the 0 that B just wrote). So a halt needs A moving right
onto `1 1 1`: A entering a run of three or more 1s from the left. In the rules above A moving right meets only
units and, in the a = 2 rules, the run of 2 itself (`A> 1 1 0`: E reads 1, F reads 0); the three near misses of the
first 10^9 steps (steps 97, 21,273 and 215,726) are of that kind. Each rule is a theorem that the stated number of
steps runs without a halt, so none of them halts. Window-based closed tape languages (`bbtools.ctl`, K up to 6; K = 8 does not
close) cannot rule this out: the invariant needs counting.

## Evidence and proofs

* `lean/Macro.lean` (kernel): the twelve local rules, including `aa111` (the only halting move).
* `c/excursion_tree.c` (trusted): the case tree of all excursions within N cells, by plain simulation.
* `lean/Rules.lean` (kernel): the cycle rule and the epoch-end rules listed above, each for all values of its
  parameters, generated from symbolic traces by `py/rules.py` (shift rules `cross_l`/`cross_r`, `rfl`, `omega`).
* `py/epochs.py` (trusted): an exact accelerated simulator, `py/fastsim.py` (run-length tape, shift rules of
  `bbtools.symtm`, words re-cut when a shift rule needs a multiple) with the proved cycle rule applied k times at
  once (`k(6B+39) + 15k(k-1)` steps). `python3 py/epochs.py 12 check` compares the whole tape at the start of each of
  the first 8 epochs (up to step 3,197,349,547) with the C simulator: identical. 8,000 epochs take 18 s and reach
  about 10^8021 steps without a halt.

## The machine as twelve rules on two stacks

Every step sequence of the machine is a sequence of these moves (`lean/Macro.lean`, each a kernel theorem for
arbitrary tapes on both sides; `py/macro.py check 14` compares them with the plain machine on all words up to 14
cells). `X> w` is state X with `w` under and right of the head; `cb <B` is state B standing on b with c to its left.

    A> 00  -> <B 01     A> 01 -> 01 A>     A> 10 -> 10 C>     A> 110 -> 101 A>     A> 111  halts
    C> 0   -> 1 D>      C> 1  -> <B 0      D> 0  -> 0 A>      D> 1   -> 1 C>
    10 <B  -> <B 01     00 <B -> 11 C>     01 <B -> 01 D>     11 <B  -> 01 A>

So B walks left over the tape two cells at a time: a pair `10` is flipped and put on the right, any other pair sends
the head back to the right (`00`: filling 1s, which builds the new long run; `11`: the bite of 3 cells out of the
active run; `01`: a unit). What the left-moving rules put on the right is only `01` and `0`, so the right tape is a
stack of pieces `01` with single 0s in between. Two 1s side by side appear on the right only when `A> 00` is applied
to `0 0 1` (it leaves `0 1 1`); in every reachable configuration found, B then stands on a pair `01`, and the two
1s are used up at once by `D> 0` and `A> 110`. A halt needs a third 1 there, and whether that can happen depends on
what is on the left at that moment.

## Excursions: the exhaustive check

An excursion starts from `w A>` (any word w, blank from the head on) and ends at the next configuration of that
form; the run from blank tape is a sequence of excursions, so **if no word w has a halting excursion, the machine
never halts** (since 27 December 2026 a halting word is known, see below). `c/excursion_tree.c` builds the complete case tree by plain simulation: the cells left of the start
are unknown and a cell is fixed, both ways, only when the head first reads it.

    N (cells that may be read)   excursions that end   halting   not decided within N cells
    32                                    17,566           0              11,111
    48                                 3,531,878           0           2,350,679
    60                               200,500,042           0         134,459,620      (3.1x10^10 steps, 3 minutes)

No branch runs long (the longest excursion within 60 cells has 1,553 steps). The fraction of contexts in which the
head goes d cells deep falls by about 0.7 per cell (`py/macro.py depth 60 100000`); the deep ones are chains of runs
of 2 and units such as `2 2 u 2 2 u^3 2 2 2 0`, which the head threads through pair by pair.

What this does and does not show: it excludes a halting case in any excursion confined to 60 cells, for arbitrary
tapes. The excursions of the real run cross the whole block of units, far more than 60 cells, so it is not a
statement about them; for those the evidence is the proved rules (uniform in the block lengths) and the symbolic
class search below. A proof needs the excursions with *blocks of arbitrary length*, for arbitrary depth.

## The tape at the left edge of an excursion (27 December 2026)

Look at an excursion only at its **edge moments**, when the head is about to read a left cell that the excursion has not
read yet. Nothing is known about that cell, so the future depends only on the state (B, C or E) and on the tape right of
the head, the **edge word**. `c/edge_words.cpp` lists all edge words that can be reached through edge words of at most N
cells, for every tape to the left. For N = 52 there are 2,759,618, no continuation halts, and all have one form:

* a list of blocks `(01)^a0 0 (01)^a1 0 (01)^a2 ...` (after an overhang `1` in state C, `0` in state E);
* never two empty blocks next to each other, and an empty block always has a block of at least 3 before it.

They are also described exactly by a small automaton. Reading from the head outwards, call two prefixes equivalent when
the same endings of at most 22 cells complete them to a listed word: there are 60 classes, and the 60-state automaton
`c/edge_set.txt` made of them accepts the 2,759,618 listed words and no other word of at most 52 cells.

This would settle all four machines of the table if one trip (from an edge word and a value of the unread cell to the
next edge word) never led out of the set. **It nearly holds, but not quite** (`c/edge_set.cpp`, trips by plain simulation):

    words of the set tested, both cells each        halts    trips that leave the set
    all with at most 51 cells        2,065,559      0        0
    all with at most 58 cells       15,693,800      0        57
    random, up to about 100 cells    5,000,000      0        14
    random, up to about 1,000 cells    300,000      0        3

The first words outside have 53 cells, such as B with the blocks 18, 3, 1, 3, 0, 1: an empty block after `3, 1, 3` needs a
much longer block in front than any word of 52 cells has room for. In 200 million further trips `3, 1, 3, 0, 1` appeared
in state B only behind a first block of 26 or more, while shorter contexts of an empty block were seen behind 8 or 10. So the exact
set probably needs an unbounded memory of the first block, and a proof needs a somewhat larger, simpler set that is
closed. Two candidates fail: "an empty block has at least 3 before it" (a trip can turn `3, 0` into `2, 0`) and the
60-state set.

Searches for a closed description of the inside of a trip also failed. With the tape between the edge and the head
reduced to a finite class and the rest exact (pushdown reachability), run-length classes with caps from 6 to 28 cells and
1 to 9 remembered pieces reach a false halt or do not close within 12 million transitions; classes learned from
counterexamples (on either side of the head, also with the 60-state set as the target) were still growing at 1,400
classes; and a search that merges classes and learns from each false halt closed neither with few classes nor with
40,000. (These programs were exploratory and are not kept.)

### Trips as moves on block lists

Write an edge word as its state and its list of blocks `[N, c1, c2, ...]`. A trip is then a move on the list, mostly a
very short one (`py/block_moves.py` checks all lists of up to 5 blocks of size at most 6 behind a first block of 3 to 8):

    state   cell   next edge word
    B       0      C, same list
    B       1      E, same list
    C       1      B, first block one larger
    E       0      C, [2, N-2, c1, c2, ...]
    E       1      the excursion ends, or the list comes back changed, always one or more blocks shorter
    C       0      the same, and here the result also depends on N

In the trip from E into a cell 1 the first block plays no part: it grows by an amount that depends on the blocks behind
it, and what happens to those does not depend on N. With a block `d >= 4` after the blocks shown (the first block is left out):

    0, d         ->  d-1          N+2        5, 2, d      ->  3, d-1       N+6        2, 2, 2, d   ->  1, 3, d-1    N+4
    3, d         ->  d-2          N+6        5, 5, d      ->  7, d-2       N+6        6, 2, 1, d   ->  d-1          N+12
    2, 0, d      ->  1, d-2       N+4        5, 7, 5, d   ->  7, 7, d-2    N+6        1, 1, 3, d   ->  d-2          N+9

The only halts in this range start from C into a cell 0 with `4, 0, 0, 0, d` behind the first block, so with three empty
blocks in a row. Longer lists can halt in another way, see "A left tape that halts" below.

**What a closed set has to say.** Because `E` into 0 puts a new block `N-2` in front, a list is safe only if N is large
enough for the blocks behind it, and that need passes from block to block. In direct runs an empty block came only
behind a first block of at least 8, `3, 0` behind at least 10, and `2, 0` never. Descriptions of the
need that were tried (exploratory programs, not kept; each set was tested exactly, all of its tapes at once, with the
right tape reduced to a learned automaton and the left tape kept as an exact stack):

* the nearest 3 to 6 blocks, also with a run of equal blocks written once: every one has a concrete exception. Blocks 7
  and pairs `1, c` let information through over any distance;
* the largest closed set with a bounded need, built up by a fixed-point iteration: with the need capped at 12 or
  less nothing is left; with 13 to 17 the values for short lists settle and every tape reached in a direct run
  (2.6 million) stays inside, but the automaton grows past 250 states and still has exceptions;
* the reached tapes themselves: running trips backwards decides whether a given list is reached with a given N (it
  agreed with a direct run). The smallest automata that keep all reached tapes and drop all exceptions
  found so far had 13 states at first and 60 to 130 after nearly 300 exact checks, with one or two new exceptions each time.

None closed, and none can: with an arbitrary left tape a halt is reached.

### A left tape that halts

The cells of the left tape are read once each, so a chain of trips with chosen cells is the same thing as a left tape.
`py/halting_left.txt` holds the 10,784 cells of a chain that ends in a halt; `py/halting_left.py` starts the machine in
state A on a 0 with these cells to its left and blank tape elsewhere, and simulates it. It halts after 6,884,155 steps,
and A never stands on blank tape at the right end in between, so this is one excursion.

How the chain was built (each trip was simulated; `w` stands for the last blocks of a list, `7^k` for k blocks of 7):

* A block c can be put in front of a reached list once its first block can be c + 2 (the trip from E into a 0). Lists
  have a *need*, the least first block they were found with. With a need of at most 3 any block may follow.
* Behind a long run of 7 only two moves were seen to act:

      5, 7^k, 5, c, w  ->  7^(k+1), c-2, w          5, 7^k, 2, d, w  ->  7^k, 3, d-1, w

  Each further 7 in front lowers the need (for example 23, 17, 10, 8, 3), so after a few more blocks of 7 the list can be
  used freely. In this way lists that need a very large first block, or are not reached at all, on their own turn up
  behind enough blocks of 7.
* The first move gives `7^k, 2, 0, 3` with need 3 from k = 8 on, then `7^k, 5, 2, 0, 3` from k = 23 on, and then
  `7^k, 0, 0, 3` from k = 26 on: two empty blocks together. Adding a 5 in front of a list makes the number of 7s needed
  about three times as large.
* From `5, 7^k, 5, 0, 0, 3` the first move has no block to take 2 from. Two marks end up side by side (`... 1 1 ...`),
  which no list of blocks has. With two more blocks of 5 in front, the next trip that reaches this place halts. The last
  list has 716 blocks of 7.

So no halt needs three empty blocks in a row, as the short lists suggested, and random or exhaustive tests with short
lists could not see this halt. It also explains why every description of the reached lists kept growing: how many blocks
of 7 a list needs in front of it has no small bound. Whether a tape
like this can stand in front of the machine's own counter is the next question.

### Which left tapes the run builds

*(`py/left_words.py`, about ten seconds: every step named here is replayed on the plain machine. The general pattern is
read off from these cases and is not proved in Lean.)*

At the start of each epoch the tape is `P 1^x A>` with a huge counter x and a short word P in front. The next word depends
only on P and on the remainder `r = (x - 2) mod 3`, and the next counter is

    x'  =  10 q + 4 + c(P, r)        with  x = 3 q + r + 2

So the left tapes of the run are the words P that some sequence of remainders builds, each with a counter behind it. Write
P as a stack of levels (n, m), each standing for `1^n 0 (10)^m`. Then

* r = 0 takes one unit from the top level, or removes the level when it has none;
* r = 1 lets the counter swallow the top level, and the level below changes by at most one move;
* r = 2 turns a top level (n, m) with n >= 3 into (n-3, m+7). A top level (2, m) or (0, m) is rebuilt as (2m-6, 6) or
  (2m+5, 6), and the level below makes the move of r = 2 or loses one unit. Levels (2, m) in a row pass this on
  downwards, and at the bottom a new level (4, 6) appears. (If the level below was itself rebuilt, it is 2m-10 in place of
  2m-6. Small m behave differently.)

**No short word halts.** With every sequence of remainders allowed, 5,689 words can be reached through words of at most 40
cells, and none halts with any of the three remainders.

**The halting tape fits in front of the counter.** Without its 9 cells next to the head, `halting_left.txt` is a word of
10,773 cells, with 2,519 levels. With 50, 100 or 301 units behind it and r = 2 the machine halts.

**Every word seems to be reachable, this one included.** `before()` gives, for any stack, a stack one epoch earlier. Going
back again and again, a level collects units and gains three 1s for every 7, so it meets (n, 6) for every third n, odd and
even in turn. These are the shapes in which a level can have been rebuilt just now, and then the level below makes its step
back. A bottom level (n, 6) with n even comes from (1, (n-6)/2), which shrinks it by a factor of about 3/14 each time, down
to (4, 6), which comes from nothing. So every level disappears in the end. Replayed in full: all 156 words of one level with
n, m <= 12 (at most 37 epochs), a word of two levels (789 epochs) and one of three (22,453 epochs). The number of epochs
grows by a factor of about 30 with each level, so for the halting word only single steps were tested: 20 steps back from
it, and 1,000 steps back from random stacks of up to 13 levels, all right.

**What this means for a proof.** Since 10 and 3 have no common factor, the remainders of the next L epochs run through all
3^L sequences, once each, as x runs through the residues mod 3^L. So every sequence of remainders has a starting counter
(the program finds one of 377 digits for the word of two levels and follows it there). If the pattern above holds in
general, then

* the machine halts from `1^x A>` on otherwise blank tape for some x, although that x is far too large to write down;
* **no set of left tapes, however it is described, can carry a proof if it allows any large counter behind each word.**
  Knowing the counter modulo a fixed number M does not help either: x can be moved by multiples of M until the later
  remainders are the ones wanted, and remainder 1 repeated leads from any word back to the empty one.

What keeps the run from blank tape away from the halting word is then only the actual value of its counter, as in a
Collatz-like problem. In random runs the words stay short, and nothing suggests that the run ever halts.

## Certificate searches that fail

A regular (finite-automaton) certificate would be a set of pairs (language of the tape left of the head, language
right of it) closed under the twelve rules, containing `w A>` for the tapes of the run, without `A> 111`.

* Windows around the head (`bbtools.ctl` up to K = 8, `tools/c/ngramcps.c` up to width 7 with histories): no.
* "Any tape beyond the last k cells on the left, the right tape exact" (a pushdown reachability computation, k up to
  10), and direct FAR with a last-k-cells automaton on either side (`py/far.py`, k up to 8): a halt is reachable
  in the abstraction for every k.
* Left tape as run-length blocks (alternating and solid blocks with capped counts, the far part arbitrary, reset
  to "any tape" at each `w A>`), right tape exact: block length 2 and 4, caps 2 to 6, up to 8 blocks: a halt is
  reachable in the abstraction or the set does not close within 3 million transitions.
* Automata read off the data: the classes of left tapes by which (state, right tape) can go with them, for all
  words up to 26 cells. The number of classes keeps growing with the length (58 classes among tapes of at most 16
  cells), mostly through relations of the kind "a run of n 1s on the left goes with a right tape `(01)^j 0001..`
  only if n + 2j is large enough". The exact set of reachable configurations therefore does not look regular; a
  certificate has to be a regular superset, and the ones built from those classes (up to 30 states) fail the FAR
  check.

A concrete instance of what a certificate has to know (from all words up to 26 cells): with the right tape exactly
`01 01 0001` state B meets a pair `10` or `11` on its left, never `01` or `00`, while with `01 0001` it meets `01`
or `10`. Which pair it meets was decided earlier in the same excursion, by cells that in general lie behind an
alternating stretch of unbounded length. An abstraction that forgets them lets B meet `01` there, which leads to
`D> 0001`, then to a `0 1 1` buried on the right tape, and to `A> 111`.
(The programs of the last three items were exploratory and are not kept in the repository; `py/far.py` and
`c/excursion_tree.c` are.)

## What is open, and next steps

The rules of `lean/Rules.lean` cover every epoch end that has occurred, but not every one the rewriting can produce:
an active run of 2 whose left neighbour is a run of 2 (`2 u^p 2`) recurses further left, its result depends on p
(for p >= 3 roughly `y u^s 2 u^p 2 u^B -> (y-3) u^(s+7) (2p-6) u^6 (2B-8)`). With adversarial residues the
second-level counter can grow without bound (a breadth-first closure of the prefixes with all three residues allowed
does not terminate), so a proof cannot just enumerate prefixes. Two ways forward:

* **A set of words** seems to be ruled out, unless it says more about the counter than its value modulo a fixed number: with a
  suitable counter every word, the halting one included, seems to be reachable ("Which left tapes the run builds").
* **Only the reachable prefixes.** Show that the residues needed to grow the prefix never occur; this is a
  Collatz-like question about a mod 3 for a number multiplied by about 10/3 each epoch. After the above it is the only
  one of the two left.

Heuristically the machine never halts.

## Pages

- [`pages/holdouts/1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---/explainer.html`](../../pages/holdouts/1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---/explainer.html)
- [`pages/holdouts/1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---/proof-status.html`](../../pages/holdouts/1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---/lean/check.sh
python3 holdouts/1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---/py/epochs.py 12 check   # accelerated run vs C
python3 holdouts/1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---/py/rules.py > /tmp/Rules.lean   # regenerate the rules
M=holdouts/1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---
python3 $M/py/macro.py check 14                 # the twelve rules against the plain machine
gcc -O2 -o /tmp/excursion_tree $M/c/excursion_tree.c
/tmp/excursion_tree 1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA--- 48    # 3 s; 60 takes 3 minutes
python3 $M/py/far.py 6                          # no last-k-cells FAR certificate
g++ -O2 -std=c++17 -o /tmp/edge_words $M/c/edge_words.cpp && /tmp/edge_words 52 22 /tmp/edge_set.txt   # half a minute, 1 GB
cmp /tmp/edge_set.txt $M/c/edge_set.txt
python3 $M/py/block_moves.py                    # trips as moves on block lists, a few seconds
python3 $M/py/halting_left.py                   # the left tape that halts, a second
python3 $M/py/left_words.py                     # which left tapes can be reached, ten seconds
g++ -O2 -std=c++17 -o /tmp/edge_set $M/c/edge_set.cpp && /tmp/edge_set $M/c/edge_set.txt all 58    # half a minute
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0LD_0RC1RA_1RD1RE_1LA0LE_0RA0RF_1RC---`](../1RB0LD_0RC1RA_1RD1RE_1LA0LE_0RA0RF_1RC---/README.md): rename A→C, B→D, C→A, D→B, E→E, F→F; it is this table started in state C
- [`1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD`](../1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD/README.md): rename A→B, B→C, C→D, D→F, E→E, F→A; it is this table started in state F
- [`1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---`](../1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---/README.md): rename A→D, B→A, C→B, D→C, E→E, F→F and exchange left and right; it is this table started in state B, in a mirror

<!-- end of related machines -->
