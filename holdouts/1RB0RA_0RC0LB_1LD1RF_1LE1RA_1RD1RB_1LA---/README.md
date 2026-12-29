# 1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---

bbchallenge id 97509. One of the six-state holdouts of bbchallenge, settled here on 25 December 2026: it halts from blank tape. Analyzed by hand (group G02). The pages are built from [`status.json`](status.json).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RA |
| B | 0RC | 0LB |
| C | 1LD | 1RF |
| D | 1LE | 1RA |
| E | 1RD | 1RB |
| F | 1LA | --- |

**A second proof, in Coq, by someone else (28 December 2026).** [busycoq pull request 173](https://github.com/ccz181078/busycoq/pull/173), by Alex Gu, open, proves that this machine halts, starting from the word-run rules in
google-deepmind/cryptids. `verify/WordRunW46.v` (commit `273c920`) compiles here with Coq 8.20.1 in under 2 minutes, and its table is ours. It rests only on Coq's machine integers, so it does not
need the trust in Lean's compiler that our own Lean proof does. `coqchk` was stopped after 200 seconds without a verdict. This repository's own Coq proof is busycoq pull request 171 (open).

## What it does

Read in words `a = 11010`, `b = 10000`, `c = 10`, the tape at the start of every round is a short gadget at the
left end, then a list of blocks `b^n1 c 00 b^n2 c 00 ... b^nk`, and the head in C at the right end. For example at
step 10,278,686,777:

    1 c 1 a 00 b 1 a 00 b^6 1 a 00 b^7 c 00 b^4 c 00 b^12 c 00 b^26 c 00 b^49 c 00 b^287 c 00 b^387 c 00 b^780 c 00 b^1554 c 00 b^9306 c 00 b^12415 1 a 00 c 00 c C>

- **Inside a round (a bouncer).** The head bounces between the right end and the block it is working on. Each pair of
  sweeps turns the last `b` of the block into an `a` and adds an `a` to a tail at the right end (5 cells per two
  sweeps: the square-root side). Proved for all counts (`sweep`, `lean/Rules.lean`):
  `b^(n+1) 1 a^(m+1) 1 c 1 a^(k+1) 0000 c C>  ->  b^n 1 a^(m+2) 1 c 1 a^(k+2) 0000 c C>` in 50k + 50m + 287 steps.
- **End of a round.** When every block is a's, the head goes to the left end, steps the gadget (about 2 new cells:
  the logarithmic side), and a pass turns all a's back into b's; the tail becomes a new block.
- **Round rule (observed).** The new block is, up to a few cells, the sum of all the old blocks, so the total doubles
  each round: 3, 21, 61, 152, 341, 720, 1491, 3038, 6138, 12339, 24743, 49564, 99212 (to 6.5·10^11 steps). Worked
  example: the round from step 2,568,368,685 has blocks 11, 4, 12, 26, 49, 287, 387, 780, 1554, 9305 (sum 12,415)
  and the next round's new block is exactly 12,415. In some rounds (at 2·10^6 and 2.6·10^9 steps) the new block
  absorbs the previous largest instead of standing next to it. A round takes about 4 times as long as the last.

`py/rounds.py` prints the rounds from the shared cycle accelerator (`bbtools.cycles`, blocks of 5 cells).

## The epoch map (25 December 2026)

This is the table of `1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---` started in its state C (in a mirror). The map
from one epoch to the next is now known for that table (observed, exact on every tape tried): the tail is a counter with
Fibonacci levels, fed by the oldest stack entries. See "The epoch map" in
[that folder's README](../1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---/README.md) and `py/stackmap.py` there.
The machine halts if an oversized stack entry (7 times the sum of all earlier ones) is read while the counter is low.
This run then **halts when it reads block number 2.87·10^250**, after about 10^(2.6·10^250) steps. Both the rules of the map
and the halt are proved (below); the block number is from a program. See "Oversized entries" in that folder's README and `py/oversized.py`.

## The ordinary rounds are proved (25 December 2026)

Lean, kernel (`lean/TripRules.lean`, `lean/Rounds.lean`, `lean/SameTable.lean`): v = 0, 1, 3, 6, 11, 19, .. (v(m+2) = v(m+1) +
v(m) + 2). A round starts at X(m, j, [n1, .., nk, N]) =

    chain(m) (00010)^v(m) 00011101 B> 0000101 (10100)^j 1000 (10100)^n1 1000 .. 1000 (10100)^N 1

with chain(0) = 1101, chain(1) = 11011101, chain(m+2) = chain(m) (00010)^v(m) 00011101. With s = n1 + .. + nk, the
machine goes from X to the next X as follows, for all m and k, j and all blocks at least 1, N at least 3 (`Next`,
`Good.run`):

| counter | next level | next counter | next blocks |
|---|---|---|---|
| j = v(m) + e + 2 | m + 1 | e + 1 | n1, .., nk, N + 1, N + s + e + 1 |
| j = v(m) - q - 2 | m - 2 | v(m) + j + 2 | n1, .., nk, 2N + s + q + 1 |
| j = v(m) - 1 | m - 1 | 2v(m) - v(m-2) | n1, .., nk, 2N + s + 1, 2N + 2s + 2v(m) - v(m-2) |
| j = v(m) | m - 1 | v(m+1) + 1 + n1 | n2, .., nk, N + v(m+1) + 2 |
| j = v(m) + 1, n1 <= v(m+1) - 2 | m - 1 | v(m+1) + 1 | n1 + 1, n2, .., nk, N + 1, 3N + 3s - 2 n1 + v(m+1) |

The third line is the second and the first in one. The one round start left out is the hard one, j = v(m) + 1 with
n1 > v(m+1) - 2. So the machine halts only after a hard round (`halts_hard`), and the same holds for the other two
machines on this table (`SameTable.lean`). `Reach.lean` (`native_decide`, in `check_big.sh`) proves that the three runs
from blank tape reach their round starts: X(1, 11, [4,12,26,49,287,387,779]) at step 40,585,669 for this machine,
X(1, 9, [4,12,26,49,96,565]) at step 9,636,175 for `1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---` and
X(1, 7, [4,6,12,28,53,309,417,832,4977]) at step 735,198,450 for `1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---`.

How the proof goes: everything is put together from trips of the head over the right tape and back (`Trip W W'`: the
trip turns W into W', whatever is on the left). One left word costs one trip; the pass over the finished levels is an
induction over the level (`pass`), the conversions of the stack are inductions over the list of blocks (`conv`,
`trip_V`).

Following the rule on numbers (`py/roundmap.py far`, Python): the first hard round of this machine's run comes after
1,423,529 rounds. The other two runs have none in 20,000,000 rounds, by which time the last block has about 6.2 million
digits.

## The hard rounds and the halt are proved, except for three sizes (25 December 2026)

Lean, kernel (`lean/HardRules.lean`, `lean/Hard.lean`, `lean/AllRounds.lean`). A hard round starts at
X(m, v(m) + 1, [a, n2, .., nk, N]) with a > v(m+1) - 2. Write w = v(m+1), b = v(m+3), s = n2 + .. + nk, A = N + a + s and let
D be the sum of all blocks written between a + 1 and the last two. For all m and k, all blocks at least 1 and N at least 3:

| first block a | next level | next counter | next blocks |
|---|---|---|---|
| w - 1 | m | v(m) + 2 | a + 1, n2, .., nk, N + 1, L, L + D + a + v(m) + 2 with L = 2A + 1 + D |
| w | m | v(m) + 2 | a + 1 + n2, n3, .., nk, N + 1, A + w + v(m) + 4 (the first block merges with the next) |
| w + 2 to b - 3 | m | v(m) + 2 | a + 1, n2, .., nk, N + 1, A + 1, 6N + 6s + 4a + v(m) + 4 |
| b - 2 | m + 1 | 1 | a + 1, n2, .., nk, N + 1, A + 1, L, L + D + a + 1 |
| b - 1 | m + 1 | 1 | a + 1 + n2, n3, .., nk, N + 1, A + 1, B + a + 3 (merged again) |
| b + 1 to 2b - 2 | m + 1 | 1 | a + 1, n2, .., nk, N + 1, A + 1, B + 1, last (about 28 times the sum) |
| 2b and more, m >= 1 | | | **the machine halts** (`hard_halts`) |

The exact values of L, B and the last block are in `HardNext` (`AllRounds.lean`) and in `hard` of `py/roundmap.py`. For the
two merging rows, n2 is the next block (N + 1 if there is none) and B is the B of the fourth row. Not covered:
a = w + 1, b and 2b - 1 (`Exact`), where the outcome depends on the size of the next block (for a = w + 1 and b a large
next block halts the machine, a small one leads to another kind of round), and a >= 2b at level 0. The merging rows are
`hard_merge` and `hard_merge_top` in `lean/Merge.lean`: the words of the first block move over one at a time, each with one
trip of the head over the stack.

So a halting proof is now a matter of numbers alone (`halts_of_rounds`): if rounds, ordinary or hard, lead from the start
to a block a >= 2b (`Fatal`), the machine halts. `Reach.lean` states this from blank tape for each of the three machines
(`halt0`, `halt1`, `halt2`). In the other direction, a run that halts comes to such a block or to one of the exact sizes
(`rounds_of_halts`).

For the arithmetic, the round map is also stated on its own, with no reference to the machine, in `lean/RoundMap.lean`
(it imports nothing): `Nums`, `Next`, `HardNext`, `Rounds`, `Fatal`, and `nstep`, a function that computes the next round
start (`step_round`: it follows the proved rules). `halt0_iter` in `Reach.lean` says: if `iter k start0 = some t` and
`fatal t` for some k, then this machine halts from blank tape (`halt1_iter`, `halt2_iter` for the other two).

How the proof goes: in a hard round the counter runs down a block that is too large for it, so the pass over the levels is
repeated, each time with one more finished block on the right. If the block is still not used up after three repeats, the
head comes back to it in state F and reads a 1.

Checks and numbers (Python): `py/roundmap.py hard` compares the table with direct simulation on 60 random hard rounds, halts
included. On 20,000 random hard rounds the table also agrees with `next_state` in `epoch_map.py`, the form of the map used by
`oversized.py`, the merging sizes, the three open sizes and the halt included. In its first 20,000,000 rounds this run has two hard rounds (after 1,423,529 and 9,074,627 rounds), both of the
second kind.

## Two of the exact sizes are proved, in part (25 December 2026)

Lean, kernel (`lean/ExactRules.lean`, `lean/Exact.lean`). Same notation as above, with c = v(m+2), A = N + a + n2 + t and
t = n3 + .. + nk (the blocks after the second one):

| first block a | next block n2 | next level | next counter | next blocks |
|---|---|---|---|---|
| w + 1 | 1 to c - 2 | m | v(m) + 2 | a, n2 + 1, n3, .., nk, N + 1, A + 1, 6N + 6t + 4n2 + 4a + v(m) + 4 (`exact_low`) |
| w + 1 | c + 2 to v(m+4) - 3 | m + 1 | 1 | a, n2 + 1, n3, .., nk, N + 1, A + 1, 2N + 2n2 + 2t + a + 2, 12N + 10n2 + 12t + 7a + 9 (`exact_nest`) |
| w + 1, m >= 1 | v(m+4) - 1 and more | | | **the machine halts** (`exact_halts`) |
| b, m >= 1 | b and more | | | **the machine halts** (`exact_b_halts`) |

In these rounds the first block is converted and comes back unchanged, and the marker goes on into the second block. In the two
halts the head finds the second block from the end used up while the marker is still in the next one, and reads a 1 in state F
(new local move `g_nextT`). The two rounds are `HardNext.wlow` and `HardNext.wnest` in `lean/RoundMap.lean`, the two halts are
`ExactHalt`, and `halts_of_rounds'` (`lean/AllRounds.lean`) proves a halt from rounds that come to a `Fatal` or an `ExactHalt`
start. Still not covered: a = 2b - 1; a = w + 1 with n2 = c - 1, c, c + 1 or v(m+4) - 2, or with no next block; a = b with a
smaller next block; and the two halts at level 0. The table agrees with direct simulation on 40 random rounds at levels 1 to 3
(each of the four rows).

## It halts (25 December 2026)

**Lean theorem `blank_halts0` (`lean/arith/halt/Halt0.lean`): this machine halts from blank tape.** `blank_halts1`
(`lean/arith/halt/Halt1.lean`) is the same for `1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---`, the same table started in another state. It stops
at about block 2.87·10^250 (the other one at about block 1.42·10^3890); these numbers come from `py/oversized.py` in the folder of
`1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---` and are not part of the theorems. The block that stops the machine is a number with about 1.3·10^250
digits (6.4·10^3889 digits for the other one).

What the theorems rest on: the three standard axioms and `native_decide` (Lean's compiler) for closed computations: the run
from blank tape to the first round start (`Reach.lean`), and `check .. = true`, the follow-up of the rounds (3 seconds here,
about 3 minutes and 5 GB of memory for the other machine). Everything general is checked by the kernel.

`lean/arith` is a Lake project (Lean and mathlib v4.37.0). `lean/arith/check.sh` checks all of it. The proof in short:

- **What has to be shown** (`halts_of_rounds` in `lean/`): a run of rounds from the start to a first block a >= 2v(m+3).
- **Blocks to come** (`Defs`, `Fast`, `Pstep`, `Size`). The first rounds are run with exact integers. Then the rounds are followed
  only by the oldest blocks: each round consumes at one end of the queue and pushes at the other. Between two critical events the
  pushed blocks are alternately 3 and 1 times the sum so far, so a segment of up to 10^3890 blocks is stored as f·2^e·B with a
  bounded relative error.
- **Reading a block** (`Read`, `Reader`). A block is an interval. The reader compares it with v(m), as an interval of
  logarithms, and stops if the comparison is not clear-cut, so it also refuses the three exact sizes the round map leaves out.
- **Long stretches** (`Stretch`, `Jump`, `Even`). While the blocks are far below the level, six pairs of blocks bring the counter back
  to the same state. When the blocks have caught up with the level, the state depends on log_phi(block) mod 6: a table of 34 cells
  (`rows`, checked by `tableOk`). That no block of the stretch falls on a border of a cell is a Baker-Davenport argument with a
  convergent of the ratio of logarithms (`bdOk`).
- **Logarithms** (`Log`): log2 of phi, 3, 7 and of B by repeated squaring of integers, with proved error bounds.
- **Put together** (`Whole`): `check_sound`: if `check P E1 E2 k0 left s = true` then rounds lead from s to a `Fatal` one.

### The third machine

`blank_halts2` (`lean/arith/halt/Halt2.lean`): **`1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---`, the same table started in state D, halts from blank tape.** Its
halting block is written only after 272,334,777 blocks have been read, so the table for long stretches does not help before that, and its
number in the queue has 122,971,397 digits. The proof (`check2_sound` in `Final.lean`):

- **Exact run** (`Exact`): the queue as pieces (a number, or a climb given by its start), 272 million blocks in a few seconds.
- **Laws** (`Reading`): reading a list of blocks from a tied state determines the number of blocks pushed and by how many powers of 2
  the total grows. So the numbers of blocks are exact although the blocks are not looked at.
- **The first 775 long blocks** (`First`, `Third`): the first 600 and the last 16 exactly, those between by their sizes. In between no
  block of 7 times the total is pushed; the 14 pushed in the exact parts are listed.
- **Eight exact moves** (`Moves`) with numbers of 408 million bits write the oversized block.
- **Blocks nobody looks at** (`Middle`, `Bound`, `Chain`): for any blocks with the ratios that occur, the machine halts or uses them
  up, one or two at a time, and the level is bounded by the sizes. The exact size 2v(m+3) - 1 is the only one without a rule. Only a block
  of 7 times the total can have it, and `Events` checks the 14 of them.
- **The end** (`Window`, `Last`, `Join`): at some block of the last climb the blocks have caught up with the level. From there the last
  100 pairs are read from every possible state, modulo 6 levels. The parity of level + counter + v(level + 1) + sum of the queue is kept, and all
  states with the right parity halt at the oversized block.
- **log 2 / log phi to 408,503,000 bits** (`Atanh`, `LogTwo`): six atanh series by binary splitting, with proved error bounds.

The check takes about 9 minutes on 4 cores and 10 GB of memory.

## Status

**Halts from blank tape** (Lean theorem, `native_decide` for closed computations; see "It halts" above). F is entered after C
reads a 1, about once per 50 steps; in the first 2·10^8 steps (4,004,892 visits) it always had `0101` to its left and a 0 under
the head. The 1 comes when an oversized block meets a low counter.

- Lean, kernel: the halting configurations, 10^4 steps from blank (`lean/Blank.lean`); the block cycle for all
  counts (`lean/Rules.lean`). `native_decide`: 10^7 steps.
- Computed: no halt in 10^9 steps (`tools/c/triage.c`), in 10^12 steps with the cycle accelerator (each jump a
  symbolically proved one-cycle rule); `bbtools.ctl` closes for K = 2..6 but allows F to read 1, no closed set at
  K = 7; n-gram CPS (widths 3..7, -H, -U) fails.

## Round map for the whole block list (observed)

`py/ctxmulti.py` in the folder of `1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---` samples the run at the left-end turn (state
B reading 0 with only 0s to the left), cuts the tape into runs of repeated words, and computes the next turn from small
instances (every long run short, then lengthened one at a time; new counts affine in the old; two check instances).
It predicts all 17 next turns of the direct run to 3e9 steps. Iterated beyond it: 40 more turns without a halt, about
50 blocks, largest count 69 bits; stopped by a time limit, not by the machine. An extrapolation, not a proof.

    python3 holdouts/1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---/py/ctxmulti.py 1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA--- L B 0 check 3e9
    python3 holdouts/1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---/py/ctxmulti.py 1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA--- L B 0 orbit 40

## Long orbit run (16 November 2026)

`py/ctxorbit.py` restarts the class-round orbit of `ctxmulti.py` (same engine, T = 40 cells) with no time limit and a
checkpoint after every round. After the 17 rounds of the direct run (all predicted), it followed **54 rounds** past the
end of the direct run (the earlier run stopped at 40) without a halt and without an uncovered round; about 5 hours of
one core, the last rounds taking 1 to 13 minutes each (the cost grows with the number of blocks, every long block
needing its own instance). At round 54 the tape has 195 tokens, 64 long blocks `(10100)^n`, the largest with 90 bits.

What the rounds look like: the blocks to the right of the left-end gadget never change once written, and each round
appends one block, which for consecutive pairs of rounds has the same bit length (21, 21, 24, 24, 27, 27, ...: the
total about doubles per round). Only the gadget at the left end changes, alternating between two shapes; its counts
grow slowly (`101 (10100)^12 101 (10100)^33 101 (10100)^22` at round 54), like a counter that gains a little every
other round. So a halt, if any, would have to come from the gadget. A run-length engine with run crossing
(tried as a faster `ctxev`) gave no gain here: most steps are spent in a local zig-zag that converts one copy of a
word per five or so steps, not in long sweeps. Extrapolated (trusted computation, not a proof).

    python3 holdouts/1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---/py/ctxorbit.py f04.pkl 1000     # resumes from f04.pkl

## Pages

- [`pages/holdouts/1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---/explainer.html`](../../pages/holdouts/1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---/explainer.html)
- [`pages/holdouts/1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---/proof-status.html`](../../pages/holdouts/1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---/lean/check.sh
holdouts/1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---/lean/arith/check.sh     # the halt; fetches mathlib
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---`](../1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---/README.md): rename A→D, B→E, C→A, D→B, E→C, F→F and exchange left and right; it is this table started in state C, in a mirror
- [`1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---`](../1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---/README.md): rename A→C, B→D, C→E, D→A, E→B, F→F and exchange left and right; it is this table started in state D, in a mirror

<!-- end of related machines -->
