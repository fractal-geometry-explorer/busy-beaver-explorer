# Many-slot Collatz machines by search

The draft *A proposed L-hardness proof for Collatz prediction* (19 December 2026,
`collatz_logspace.pdf` in the project files) simulates controlled adjacent swaps on a
growing number of labels ("slots") inside the trajectory of one number. It proves that
the needed constants (the advice: steering residues, Lemma 2 bits, switch residues,
merge block, readout residue) exist, using probabilistic arguments at astronomically
large scales (chunks of length L = w^O(1), spacing D = R^30, a merge block of R^35 bits).

This directory replaces those existence arguments by **search at small practical
scales** and checks every result on real numbers. It is an exploration of how the
advice can be found for many slots; it does not check the draft's proof.

## Result

Random programs of controlled adjacent swaps (`bench.py`), measured with 12-step chunks and the earlier steering weights (the retuning below changes them by about 1%):

| slots | spacing S | swaps compiled | steps (= advice bits) per swap | first version | inputs checked | compile time |
|---|---|---|---|---|---|---|
| 8 | 8 | 16 | 195 | 284 | 8 | 0.3 s |
| 16 | 8 | 16 | 446 | 599 | 8 | 1.4 s |
| 32 | 10 | 16 | 1,194 | 1,431 | 8 | 7 s |
| 64 | 12 | 12 | 3,046 | 3,557 | 8 | 31 s |
| 128 | 16 | 8 | 8,889 | 9,645 | 4 | 114 s |
| 256 | 24 | 3 | 23,956 | 25,916 | 2 | 229 s |

"Inputs checked" are random settings of the control bits with a random starting slot:
for each, the seed x is packed and the real map T is run on it, and at every instruction
boundary the actual value must agree with the record of the slot holding the token
(`check_run`, modulo 2^(remaining steps)). A tampering test confirms the check notices a
wrong control bit.

For comparison, the fixed-encoding search of the draft's Appendix B (every slot returns
to 1 + 3^i H after each move) found no 16-slot move in 38 billion candidates; the best
handled 13 of 16 slots.

**ORD end to end** (`ord_demo.py`): the draft's Section 6 program (token walk over labels
(v, d, f), flag toggle at b) compiled once per n, then for every ORD instance the seed x
is packed from the instance's control bits and F(x) = T^bitlength(x)(x) mod 2 is computed
directly. Current compiler (defaults of `ord_demo.py`):

| n | slots | spacing | adjacent swaps | instructions | seed bits | first version | instances checked | F(x) correct |
|---|---|---|---|---|---|---|---|---|
| 2 | 8 | 8 | 6 | 4 | 943 | 25,092 | 8 (all) | 8 |
| 3 | 12 | 8 | 122 | 18 | **16,292** | 263,261 | 54 (all) | 54 |
| 4 | 16 | 8 | 436 | 48 | **66,816** | 1,081,380 | 384 (all) | 384 |
| 5 | 20 | 8 | 1,180 | 100 | **199,498** | | 32 of 3,000, random | 32 |
| 6 | 24 | 10 | 2,580 | 180 | **488,918** | | 8 of 25,920, random | 8 |
| 7 | 28 | 10 | 4,998 | 294 | **1,040,063** | | 4 of 246,960, random | 4 |

By default the walk is **not undone**. The draft undoes every vertex and direction
operation so that the token ends at one of two fixed labels, (0,0,0) or (0,0,1). Instead,
one readout chunk (`Compiler.readout_split`) makes every flag-1 slot odd and every
flag-0 slot even, so F(x) is the flag wherever the token ends. With 4n slots that needs
about 2^(4n) candidate residues, so the search applies T^k to all candidates at once with
numpy, in two table halves. This halves the program.

Without the undo the program can also be **trimmed** (default; `--no-trim` turns it off):

- The token starts at (a,0,0) instead of (0,0,0) followed by transpositions of vertices
  0 and a. The start label then depends on the input, so the encoder multiplies H0 by
  one of n hardwired powers 3^(a_start); multiplying two numbers is still in TC0.
- The walk runs n-1 rounds instead of n. Round r leaves the token at the r-th successor
  of a, so n-1 rounds already pass every strict successor.

`--undo` gives the draft's version:

| n | slots | spacing | instructions | seed bits with undo | instances checked | F(x) correct |
|---|---|---|---|---|---|---|
| 2 | 8 | 8 | 14 | 8,740 | 8 (all) | 8 |
| 3 | 12 | 8 | 49 | 46,344 | 54 (all) | 54 |
| 4 | 16 | 8 | 118 | 178,389 | 24 of 384, random | 24 |
| 5 | 20 | 10 | 233 | 523,872 | 8 of 3,000, random | 8 |
| 6 | 24 | 10 | 406 | 1,226,377 | 4 of 25,920, random | 4 |

How the seed for n = 3 shrank, each step checked on all 54 instances:

| change | seed bits |
|---|---|
| first version: merge after every adjacent swap, best simple slot order, S = 10 | 263,261 |
| slot order by simulated annealing against the cost model | 165,728 |
| spacing 8 | 139,362 |
| one merge per transposition (`--mode walk`) | 76,934 |
| one merge per run of transpositions sharing a control bit (`--mode group`) | 74,119 |
| merge-aware steering, 4-step launch | 50,540 |
| overlap each instruction's merge with the next instruction (`--depth 2`) | 46,344 |
| read the flag directly instead of undoing the walk | 29,084 |
| start at (a,0,0) and walk n-1 rounds | 16,969 |
| heavier weight on the next switch's slots, 14-step chunks | 16,292 |

What each change does:

- **Annealed slot order** (`--layout anneal`). Searches the initial order of the slots
  against the cost model below. Almost all of the gain comes from shorter walks (fewer
  adjacent swaps per transposition), not from moving busy swaps up the stack.
- **One merge per transposition.** Every adjacent swap in the walk that makes up one
  transposition is controlled by the same input bit, so there are only two settings for
  the whole walk. Spectators carry their two records through all its switches and merge
  once at the end. Before each switch only the two slots it touches must have merged;
  they sit next to the previous switch, so that local merge is short. Consecutive
  transpositions with the same control (ORD's f = 0 and f = 1 copies of an edge) can share
  one instruction too, which saves little because the annealed order puts them far apart.
- **Merge-aware steering.** A spectator above the switch carries an integer displacement,
  which shrinks by k - log2(3)·u bits over a chunk where its lower copy has u odd steps;
  one below carries a denominator 3^e, which each odd step reduces by one. The steering
  cost now rewards few odd steps for the first kind and many for the second
  (`merge_w`, shared out when many slots are unmerged), with extra weight on the slots
  the next switch needs (`focus_w`). The forced launch after the switch is 4 steps
  instead of S, which halves the collisions during forced steps.
- **Pipelined merges** (`depth`). The compiler keeps one record list per combination of
  the pending control bits (`Compiler.sets`, keyed by bit values). With depth 2 the next
  instruction starts while the previous one is still merging; a bit retires once the
  lists that differ only in it agree. When an instruction keeps colliding, its retries
  finish the earlier merge first. Depth 3 and 4 gave no further gain at n = 3: the local
  merges then dominate.
- **Local redo of forced steps** (`forced_tries`). Lemma 2, the switch and the launch leave
  no choice, so when they would make two slots collide the compiler undoes them, steers
  one more chunk and tries again, instead of restarting the whole instruction. This
  halved the retries at n = 4 and made n = 6 work at spacing 10.
- **Retuned steering.** The local merges are the slot just above the switching pair
  shedding an integer displacement of about 1.6·(1.5 S) bits, at roughly the random rate of
  0.2 bits per step. Raising `focus_w` from 200 to 800 (and `merge_w` 30 → 15), with
  14-step chunks instead of 12, lets those slots take fewer odd steps: 4% at n = 3 and 4,
  8% at n = 5 and 9% at n = 6 and 7, averaged over seeds at n = 3 and 4. At 3,200 neighbours start to coalesce; on random
  single swaps (`bench.py`) it makes no difference, and n = 2 got slightly longer (824 → 943 bits).

Where the steps went before that retuning (n = 4, trimmed, 436 switches, 70,302 steps): local merges 71%,
Lemma 2 9%, switch and launch 7%, final merges 7%, approach 6%. With pipelining, the
far merges are paid as local merges of the slots the next instruction touches, about 115
steps per switch. The spacing hardly matters any more (n = 3: 17,079 bits at S = 6,
17,231 at 7, 16,969 at 8), so the next gains would have to come from merging faster or
from fewer switches.

Things tried that did not help: pulling the slot the next switch needs closer to the
switching pair, and spacings below 8 (more retries, longer seeds). A neighbour margin of 5 instead of 6
(4% at n = 4) and pipelining depth 3 (3% at n = 4 and 5) both help when they work, but
each failed on some n = 5 seeds, so neither is the default.

## How the search works

The representation follows Section 2 of the draft: a record b + 3^a H with b = n / 3^e
kept exactly, a chunk H = r + 2^k 3^-s H'. The shift s is chosen to keep the smallest
exponent at 0, which keeps every offset a few thousand bits long however long the
program is. One controlled swap of slots i, i+1:

1. **Approach.** Steer until the two active exponents are within about 6 of each other.
2. **Lemma 2.** Forced single bits bring the pair to equal exponents with offsets b, b+1
   (about 20 steps), including the draft's (1,1) detour.
3. **Switch.** The 7-step block 74, 75, 76 → 17, 16, 17 with r1 = r0 + 3^-a kept exactly
   in Z[1/3]. Every spectator gets one copy per setting.
4. **Launch.** The record holding b + 1 is made even at every step, which sends (d, -1)
   to (d+1, -1): the pair opens one unit per step, symmetrically. (The lower output offset
   is assigned to the upper slot so that this symmetric version of the draft's launch
   applies.) Four forced steps, then steering takes over.
5. **Merge.** Steer until every spectator's two copies coincide exactly, and the layout
   is restored. (In walk and group mode this happens once per instruction, and with
   depth 2 it overlaps the next instruction.)

Steering picks, for a 12-step chunk, the residue r < 4096 minimising a cost over the
records' new exponents (tracking error to the layout, a barrier keeping neighbouring
slots at least `margin` apart, and, in the optional band mode, a pull between copies).
The odd counts for all 4096 candidates come from one table lookup per record. A
candidate that would make two different slots coincide is refused, and an instruction
that runs into an unavoidable collision is rolled back and searched again after a few
random chunks (`retries`).

## What sets the cost

Almost all of the cost is the merge. After the switch, a spectator's copies differ by
3^(a_i - a), where a is the active exponent. A spectator *above* the active pair has an
integer displacement of 1.585·(a_i - a) bits, which shrinks by about 0.2 bits per step
(E log2(3^x/2) = -0.21): about 8 steps per exponent unit. A spectator *below* has a
denominator 3^(a - a_i), cleared by one odd step each: about 2 steps per unit. So

    merge steps ≈ S · max(8 · (slots above), 2 · (slots below)),

which matched the measured merges of the first version, usually to within 10–20% (16 random swaps at 32
slots, and the three swaps at 256 slots). Averaged over positions this is about 4.2 · w · S.

The spacing S has to grow too. Steering gets one bit of control per step, shared by all
records, while every gap random-walks; holding 2w gaps inside a band needs a band width
of order √w. S = 8–12 holds up to 64 slots, 16 at 128 and 24 at 256. So a swap costs
about 6 w^1.5 steps, and the seed for a program of P swaps has about 6 P w^1.5 bits, far
below the draft's bounds. Merge-aware steering lowers the constant by 8–30% (more at
small widths); sharing merges across the swaps of a transposition changes the count P
that matters from adjacent swaps to instructions.

## Ideas not tried yet

- **Lookahead steering** (beam search over chunks) to allow a smaller S, and fewer
  collisions during the forced steps, which now cause most retries.
- **A different ORD program.** Most transpositions are disabled on any given instance but
  still cost a merge. A program with fewer controlled transpositions per round (fewer
  potential edges, or a sparser encoding of the line) would shrink the seed directly.
- **Faster compilation.** Everything is pure Python with big integers; n = 6 takes tens of
  minutes, mostly in exact chunk application and retries.

## Files

| file | what |
|---|---|
| `wide.py` | records, chunks, steering, Lemma 2, switch, launch, merge, packing, the six-step prefix, `check_run` |
| `bench.py` | compile a random program and check it: `python3 bench.py --slots 64 --swaps 8 --spacing 12` |
| `ord_demo.py` | compile ORD for n vertices and evaluate F on every instance: `python3 ord_demo.py --n 3` |
| `test_wide.py` | quick checks (about 5 s): `python3 test_wide.py` |
