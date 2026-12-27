# 1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA

bbchallenge id 4905. One of the six-state holdouts whose halting from blank tape is open. **Lean proves the whole
round map and the halts-iff** (`lean/Map.lean`, 7 December 2026): the machine halts from blank tape if and only if
the orbit of the phase map from A [7] stops, which happens exactly when a first block of 1 appears (or in a
few small shapes the map steps raw, which the orbit has not met). The proved map
ran 6,934,011 rounds on the GMP engine (2,183,637-bit numbers, more than 10^657,000 machine steps) without a halt.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RE |
| B | 1LC | 1RE |
| C | --- | 1LD |
| D | 1LE | 0LB |
| E | 0RF | 0LD |
| F | 1RD | 1RA |

## What it does: halve blocks from the left with a carry, pour the halves to the right

Look at the tape each time the head comes back to the left end (state E, on the blank cell left of the tape). From
step 50 on it has the form

    E> 0  1 a^x0 110 a^x1 110 ... 110 a^xk          a = 01

so the tape is a **list of numbers [x0, x1, ..., xk]**; blocks can be empty (the earlier notes wrote `110110` as a
separator D: it is an empty block). One *round* takes a left-end tape to the next one. From blank tape the lists are

    [0,0,2] [2,2] [7] [13] [22] [10,0,22] [7,32] [2,57] [30,0,62] [17,92] [7,157] [2,81,0,160] [84,0,162] ...

A round has two parts.

* **Sweep.** The head runs right once. Block by block it turns pairs `0101` into `b = 0111` (so a block of x a's
  becomes about x/2 b's) as long as a *carry* survives: the first block passes the carry on when it is odd, every
  later block when it is even. A block that stops the carry is still halved, and all blocks after it are left as
  they are (their separators become a single `1`).
* **Drains.** Then, from the right end, one trip per b, last b first: the trip turns the b back into a's and
  returns, adding one a to the block just right of the b's and two to the last block (`drainS`, `drainSD` in
  `lean/Rules.lean`, for every list of blocks). When a group of b's is used up, the two short blocks left at its
  place merge with their neighbours, and the group to its left is drained in the same way.

### The round map in closed form (large blocks)

Write the result of the sweep as groups of b's with counts m0, m1, ..., one per halved block:

| block | passes the carry on | b's | otherwise | b's |
|---|---|---|---|---|
| first, x0, with other blocks after it | x0 odd | (x0-5)/2 | x0 even: sweep ends, next block +5, the others +1 | x0/2 - 2 |
| a later block x, not the last | x even | x/2 - 3 | x odd: sweep ends, next block +5, the others +1 | (x-5)/2 |
| the last block x, reached with the carry | | | x even: leaves `a` | x/2 - 1 |
| | | | x odd: leaves `a^2 1011 a` (a new empty block) | (x-5)/2 |
| a single block [x] | | | x odd: leaves `a` | (x-1)/2 |
| | | | x even: leaves `a^2 1011 a` | x/2 - 2 |

Then with R the list of blocks right of the last group (R = [1] or [2, 1] when the carry reached the last block), for
the groups from last to first: R[0] += m, R[last] += 2m; then, for a group that is not the first, R[0] += 4,
R[last] += 2 and a new block 2 is put in front of R; for the first group R[last] += 2. The next left-end list is R
with every block but the last one less, the last one more (and an empty block before the last in the `1011` cases).
This is `closed` in `py/roundmap.py`; it holds whenever no b-count above is negative. Worked out for short lists:

    [x]            x odd    ->  [(3x+5)/2]                      x even  ->  [x/2-1, 0, x]
    [x0, x1]       x0 even  ->  [3x0/2 + x1 + 2]
    [x0, x1, .., xk]  x0 even, k >= 2  ->  [x0/2 + x1 + 2, x2, .., xk + x0]
    [x0, x1]       x0 odd, x1 even  ->  [(x0-3)/2, x0 + 3x1/2 + 2]
    [x0, x1]       x0 odd, x1 odd   ->  [(x0-3)/2, (x1+5)/2, 0, x0 + x1 - 4]

So a single block is a Collatz-like number: it is multiplied by 3/2 while odd, and when even it splits off its half
as a new first block, which is then halved again and again (an odd first block x0 always goes to (x0-3)/2) while the
halves are poured into the blocks on the right. The total number of a's grows by about a factor 1.24 per round
(0.31 bits), the step count by its square: the tape length goes like the square root of the step count.

### Small blocks, and the exact map

Blocks smaller than 6 change the sweep locally (a block of 0, 2 or 4 a's met with the carry has no room for a group
of b's and borrows from the group before it), and such blocks occur all the time (the empty block before the last
one, the blocks 2 and 3 left by used-up groups). Instead of a table of all small cases, `py/roundmap.py` computes
the round **exactly for every list** this way: for a fixed parity, the round is affine in each block above 16, so
`nxt` cuts every large block down to 16 or 17, runs the cut-down tape and its neighbours (one block larger by 2,
by 4) on the plain machine, checks that the two differences agree, and extends linearly. This is exact as far as
that affinity holds; it is checked, not proved: 6,000 random lists of up to 6 blocks with values up to 70 against
the plain machine (`py/orbit.py test`), and all 1,669 multi-block left-end tapes of the independent accelerated run to
10^400 steps (`py/run.py`, which does not print single-block tapes).

## The round map in Lean

`lean/Map.lean` (hand-written, 7 December 2026) splits a round into phases and proves every phase for every size.
Words: a = 01, b = 0111, M = 0110101 (the sweep marker); P1 = a^2 1 a^3, P2 = a^3 1 a^4 1 a^3, P3 = a^3 1 a^3 1 a^3
(the patches the carry leaves between groups of b's). The states of the map:

| state | tape | |
|---|---|---|
| `A bl` | `E> 0 1 a^x0 110 a^x1 ... 110 a^xk` | the left end, start of a round |
| `S segs rest` | `segs M D> a^y0 110 a^y1 ...` | the carry sweeps right |
| `B segs rest` | `segs M 011 B> a^y0 110 ...` | after an empty block |
| `F segs T rest` | `segs a^t 1 ... 1 a^t' 0 F> a^y0 110 ...` | the carry stopped; the rest is merged into blocks |
| `R segs Rb` | `segs a^r 1 ... 1 a^r' D>` (blank right) | the drains |
| `T Lb Rr` | `a^l 1 ... 1 a^l' E> 1 1 a^s0 110 ...` | the return to the left end |

`segs` lists the groups (a patch P_p and b^g) left of the blocks. Each step of `next` is one symbolic rule
(`lean/MapRules.lean`, 29 rules generated by `py/maprules.py`: the round start by parity of x0, the carry through an
even block, a block 0, 2 or 3, an odd block that stops it, the borrow across a block-less patch, the B-mode after an
empty block, the stopped sweep, the return over each block); the drains of a whole group b^g at once
(`lean/MapTrip.lean`: one drain trip removes the nearest b and adds 1 to the farthest block and 2 to the nearest,
proved by induction over the blocks for any number of them, then iterated g times, `drains`); or the halt of a first
block 1 (`halt1S`, `halt1D` in `lean/Rules.lean`). Shapes no rule covers (a block 1 in the sweep, a first block 0, a
drain whose blocks are too small) go to a raw configuration that the map steps one machine step at a time, so
`halts_iff` needs no invariant of the orbit:

    theorem halts_iff : HaltsFromBlank ↔ ∃ n, orbit next (State.A [7]) n = none

The blank run reaches A [7] at step 120 (kernel, list simulator). `#print axioms halts_iff`: propext,
Classical.choice, Quot.sound. `lean/check.sh` checks everything in about 30 s.

The same map, case for case, is `tools/sweep/maps/m_1RB1RE_1LC1RE_ZZZ1LD_1LE0LB_0RF0LD_1RD1RA.py` (flat tuples;
`Stuck` where Lean goes raw). It agrees with the GMP engine (`tools/sweep/gmp/difftest.py`, 0 mismatches on 20,000
orbit states and 3,500 evaluations), its first 185 states were found in order in the plain machine run from blank
tape, and its round starts equal those of the earlier phase model for 20,000 rounds. On the GMP engine it ran
49,716,608 map steps, 6,934,011 rounds, to numbers of 2,183,637 bits: no halt and no raw step.

## A wide tape takes long to write (Lean, 27 Dec 2026)

`lean/Width.lean`: a 1 in cell i of either side takes at least i steps from blank tape (`TM.PowSieve.time_ge`). At a
round start `A bl` with a nonempty last block the last cell of the tape is a 1, `lenR bl + 1` cells right of the head
(`A_last`); `itr` follows `next` and `reach` says each state it reaches is the configuration of a step of the run
from blank tape. `runs_of_reachW`: if the map reaches such a round start (within 100 steps after `k`), the machine
runs that many steps without halting. `no_halt_native` (in `check.sh`): 10^5 map steps, 10^1300 steps.
**`no_halt_long`** (`lean/Long.lean`, `native_decide`, `lean/check_long.sh`, compiled code, about 15 minutes):
2.5·10^7 map steps reach a round start whose last 1 is more than 10^330000 cells out, so the machine does not
halt in its first 10^330000 steps (the proved bound was 10^7). The blocks grow by about 3/2 a round, so the width
grows exponentially with the number of map steps (10^13207 cells after 10^6 map steps, 10^132173 after 10^7).

## Many map steps at once (Lean, 27 Dec 2026)

A step of `next` only looks at the last binary digit of a block and at whether blocks are small. So all blocks can be kept as m·n + b with one common number n,
whose binary digits are read from the end (`trS`, `lean/Walk.lean`). `tools/lean/TM/CommonWalk.lean` makes many such steps at once: the last half of the digits
decides the first half of the steps, and so on down. **`no_halt_walk`** (`lean/WalkRun.lean`, `native_decide`, 14 minutes, `lean/check_walk.sh`): the map reaches a round
start whose last 1 is more than 10^50,000,000 cells out, so the machine does not halt in its first 10^50,000,000 steps.

## Does it halt?

The only halt is C reading 0. On the lists above it happens in exactly two ways (all 2,899 lists of up to three
small blocks and 20,000 random lists of 2 to 6 blocks below 10 were run on the plain machine, `py/direct.py`):

* the first block is **x0 = 1** and there is another block: the machine stops after 21 steps (29 when the next block
  is empty), whatever the rest of the tape (`halt1S`, `halt1D` in `lean/Rules.lean`, kernel);
* the tape is the single empty block [0] (7 steps). It has not occurred in the orbit.

By the map, x0 = 1 comes from [5, ...] (odd first blocks go to (x0-3)/2) or from the single block [4] (which goes to
[1, 0, 4]). A run of odd first blocks halves x0 + 3, so **the machine halts iff some run of odd rounds starts with
x0 + 3 a power of two, or a single block [4] occurs**. The Lean map makes this exact: the orbit of `next` stops
only at A [1, z, ...] with z ≥ 1 or A [1, 0, w, ...] with w ≥ 1, or inside a raw stretch, which the orbit has not
entered (a few small lists, e.g. [3, 0, x] and [0, x, 0], lead to a tape outside the family; `py/roundmap.py`'s
`nxt` raises an error there and the Lean map steps them raw).

From blank tape the map has been iterated for **1,000,000 rounds without a halt** (`py/orbit.py`): at the end the
tape holds a number of a's with 314,797 bits, so the machine has run more than 10^94,000 steps (a round takes more
steps than the tape is long). The earlier accelerated run, which simulates the machine itself, covers the first 2,110
rounds (10^400 steps).

**Heuristic.** This is a Collatz-like (cryptid-like) question: halting needs a specific number to be exactly a power
of two. If x0 at the start of a run of odd rounds behaves like a random number of n bits, the chance is about 2^-n,
and n grows steadily. Past the rounds already followed every such x0 has tens of thousands of bits: the machine
almost certainly does not halt, but a proof would need to control a 2-adic property of an exponentially growing
orbit, which is out of reach in the same way as for the known cryptids.

## Few single blocks lead to a halt (27 December 2026)

Start the phase map at a single block A [a], the tape `E> 0 1 (01)^a`. The real run is there with a = 7 at step 120.

**Lean (`few`, `lean/Few.lean`, kernel).** For every R: of **all** a ≥ 0, fewer than **16^(R + 1)** stop within R + 1 phases. To stop means to halt
or to meet a shape that the map steps raw, so the bound covers the halts. A phase is one step of `next`; a round is about 7 phases (measured).
From every other a the machine makes at least R steps (`runs`). There is no condition on the size of a. For example, of the a below 2^1,000,000
fewer than one in 10^108,000 stops within 160,000 phases. That is about 22,000 rounds, in which the largest block gains about 7,000 bits (measured rate).

**Why few stop.** Take a < a' whose runs go through the same kinds of phases. At every phase the two tapes have the same shape, and each number of
the first run is smaller than the same number of the second (`Ord`), except for a few constants. These are left where a group of b's was used up.
At the left end only three can occur, all inside the list and never side by side (`K`, `La`): an empty block just before the last block, which is
then even, a 2 with at least three blocks after it, and a 3 with at least two. The proof checks for all 13 forms of a phase that this
is kept (`ord_step`). So no phase stops because of a constant. It stops only when a number that differs in the two runs has a small
value, such as x0 = 1, and that value is part of the kind of the phase (`kind`, 15 kinds). So the two runs cannot both stop, and at most one start belongs
to each history. The counting is `count_all` in `tools/lean/TM/History.lean`.

**Counts** (`py/few.py`). Starts a in [2^j, 2^(j+1)) for j = 2, ..., 14, each followed until it is 2^30 times larger. Halts: 1, 3, 7, 15, 15, 18, 15,
23, 16, 26, 17, 26, 14. Raw shapes: 1, 1, 2, 3, 5, 3, 7, 9, 9, 5, 9, 13, 9. So of the 16,384 starts in the last range, 23 stop. The script also
checks that no two stopping starts have the same history (a < 2^16, up to 40 phases), and the order and the constants on 300 random pairs over 600
phases.

This counts starts. It does not say which kind a = 7 is, so the machine stays open.

## For later

Stopped at: the halts-iff in Lean (`lean/Map.lean`), so the question is now exactly one about the orbit of an
explicit map on lists of numbers. Next: the number theory of x0 + 3 at the starts of odd runs (a 2-adic question
about an exponentially growing orbit, as for the cryptids), or a longer run of the proved map with `longrun`
(`tools/sweep/gmp/gmpjob.py`).

## No halt in 10<sup>200</sup> steps, in Lean (27 December 2026)

`rsim_long` (`lean/RSimLong.lean`, `native_decide`): no halt in the first 10<sup>200</sup> steps from blank tape, by the
checked accelerated simulator `tools/lean/TM/RSim.lean`, in which every move and every jump over repeated stretches is
proved. It uses no rule of this folder. The bound in Lean was 10<sup>7</sup> before. The machine stays open.

```sh
holdouts/1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/lean/check_big.sh      # about 2 minutes
```

## Files

- `lean/Map.lean`: the phase map (`State`, `next`), every state lands where `next` says (`landsA` ... `landsT`,
  `step_rel`), the blank start (`blank_A7`) and `halts_iff`. `lean/MapDefs.lean`: the words and block lists.
  `lean/MapTrip.lean`: the drain trip for any number of blocks (`trip`) and a whole group (`drains`, `drainN`).
  `lean/MapRules.lean` (generated by `py/maprules.py`): the 29 symbolic phase rules.
- `lean/Few.lean`: few single blocks halt (`few`, `runs`); counts in `py/few.py`.
- `lean/Rules.lean` (generated by `py/rules.py`): `drain1`, `drain2D` (drain trips with one and two blocks, exact step
  counts), `drainS`, `drainSD` (any list of middle blocks, `bbtools.seqtm`, `lean/Seq.lean`), `halt1S`, `halt1D` and
  their `_stop` lemmas (first block 1: the machine stops).
- `py/roundmap.py`: the round map on lists: `closed` (closed form, large blocks) and `nxt` (every list).
- `py/direct.py`: one round on the plain machine, from a list of blocks.
- `py/orbit.py`: iterates the map from blank tape (`orbit.py 1000000`, about 9 minutes), compares it with the tapes of `run.py`
  (`orbit.py 3000 rounds.txt`) and with the plain machine on random lists (`orbit.py test 6000`).
- `py/run.py`: the run from blank tape with the accelerator `py/genacc.py` (exact run-length simulation
  `py/rlsim.py`, plus linear cycles extrapolated once seen three times: here the drain trips); prints the tape at
  the left-end visits with more than one block.
- `py/rounds.py`: reads that output and checks the rule for odd first blocks; `py/try.py`: runs a built tape.

## Status

Open. Lean (`lean/Map.lean`, kernel): halts iff the orbit of the phase map from A [7] stops. Lean
(`lean/Blank.lean`): the halting configurations (`step_none_iff`), no halt in 10,000 steps by the kernel, in 10,000,000 by `native_decide`. Lean (`lean/Rules.lean`, kernel): drain trips, halting from x0 = 1.
C (`tools/c/triage.c`): no halt in 1,000,000,000 steps. Python: no halt in 10^400 steps of the machine
(`py/run.py`), in 1,000,000 rounds of the computed round map (`py/orbit.py`, more than 10^94,000 steps), and in
6,934,011 rounds of the proved map on the GMP engine.

## Pages

- [`pages/holdouts/1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/explainer.html`](../../pages/holdouts/1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/explainer.html)
- [`pages/holdouts/1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/proof-status.html`](../../pages/holdouts/1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/lean/check.sh
holdouts/1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/lean/check_long.sh    # 10^330000 steps, about 15 minutes
holdouts/1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/lean/check_walk.sh    # 10^50,000,000 steps, 14 minutes
python3 holdouts/1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/py/few.py            # stopping starts against the bound of lean/Few.lean
python3 holdouts/1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/py/run.py 1e100 > /tmp/rounds.txt
python3 holdouts/1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/py/rounds.py /tmp/rounds.txt
python3 holdouts/1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/py/orbit.py test 6000
python3 holdouts/1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/py/orbit.py 3000 /tmp/rounds.txt
python3 holdouts/1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/py/orbit.py 100000
python3 holdouts/1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/py/maprules.py > holdouts/1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/lean/MapRules.lean
python3 tools/sweep/gmp/difftest.py m_1RB1RE_1LC1RE_ZZZ1LD_1LE0LB_0RF0LD_1RD1RA
```
