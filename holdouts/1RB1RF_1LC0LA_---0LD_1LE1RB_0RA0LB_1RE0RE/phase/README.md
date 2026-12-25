# The phase map of `1RB1RF_1LC0LA_---0LD_1LE1RB_0RA0LB_1RE0RE`, and why it probably halts

Status: open. The map below was read off the published token rules and tested, not proved; the estimate that the
machine halts is statistical.

## The tape as a list of numbers

DeepMind's rules (`../outside/dm_map.lean`) write each half of the tape as tokens 0..4 (that many 0s, then a 1). Whenever the head
is at the right end with `01010101` in front of it, the rest of the tape, read away from the head, is a word in
`A = 102`, `B = 10`, `x = 1`. The time between two such moments is one *phase*. A typical tape is

    A_k1 B5 x  A_k2 B5 x  A_k3 B5 x  ...  A_kn (short tail)

so the state is a list of numbers `(k1, k2, ..., kn)`, for example `(576, 102, 97, 7)`, then `(666, 107, 187, 15)`.

## One phase

Inside a phase the head runs nested counters. When an inner counter unwinds, it takes one from the counter outside it, and
from the current block either one `A` while growing by 2 (**mode D**) or two `A`s while growing by 3 (**mode H**).
Summed up, with separators `B_b` between the blocks:

* First block `k1 = 3j + r`: it gains `4j` (r = 0, mode D) or `4j + 1` (r = 1, 2; mode H with carry `e = r - 1`).
* Every other block, mode D: takes `c = k` from the block before it and gains `2k`.
  Mode H: write `k + e = 2c + e'`; it takes `c`, gains `3c`, and passes the carry `e'` on.
* Separator `b` odd: the mode stays, the next block gains `(b - 5)/2` more. `b` even: the mode switches
  (D to H with `e = 0`, next gain `+ (b - 6)/2`; H to D, `e'` is added to the block's own gain, next gain `+ (b - 4)/2`).
* New `k_i` = gain of block i minus what block i+1 takes. All separators become `B5`.

So with all `b = 5`: `k1' = (4/3) k1 - k2`, `k_i' = 2 k_i - k_(i+1)` when 3 divides k1, and `k1' = (4/3) k1 - k2/2`,
`k_i' = (3 k_i - k_(i+1))/2` otherwise, up to rounding. The growth by about 4/3 per phase noted in the machine's
README is the first entry.

* **A block runs out** (first i with `k_i' < 0`, i > 1). Let `p` be the gain of block i. The phase stops there: block i vanishes, block
  i+1 loses `p + 3` (D) or `2(p + 3) - e` (H), the separator in front of it becomes `4(p + 3) + 6 + (b - 5)` (D, b odd) or
  `6(p + 3) + 7 + (b - 5)` (H, b odd), with `b - 4` and `b - 6` in place of `b - 5` when b is even, and all later blocks stay as they are.
* **The first block runs out**: block 2, less the same amount, becomes the first block `k = 3j + r`, with gain `4j` plus
  `2(p + 3)` (block 2 in D) or `3(p + 3)` (in H), and continues the phase: from D, r = 0, 1, 2 give mode H (e = 0), H (e = 1),
  D with `+ 3`; from H they give D with `+ 1`, H (e = 0) with `+ 2`, H (e = 1) with `+ 2`.
* Near ties (`k_i'` from -4 to -1) and very small blocks are not covered; there the token simulator is used.

`law.py` is this law. New small blocks are born at the far end of the list at an even pace, and older ones run out.

## How it can halt

The only halt is mode B of the token rules meeting token 2. From a list of blocks this takes two or three phases: a phase in which three neighbouring
blocks run out together (for example 0, 1, 4, 8: each more than twice the one before) leaves a stray token 2 in the tail,
and a later phase runs into it. In all 18 halts of the random model below, a stray 2 came first. So:

* no regular-language argument on "blocks of A, B, x" can work: tapes such as `A2 B5 x B5 x A1 B5 x A4 B5 x A6 B5 x B2` do halt
  (5 of 66,000 random lists with separators `B5` within 300,000 token steps);
* in the real run the danger is only at the young end of the list, where the numbers are small.

**Random model.** Replace the first block after every phase by a random large number and keep only the last 6 to 12
blocks (`tail walk`). The end of the list then sees random modes and carries. Result: **18 halts in 45,400,000 phases**, about one per 2.5 million
phases. The real residues are determined, not random, so this is a heuristic, but nothing seen so far sets the real run apart: near misses such as
(1 or less, 2, 6, 0) at the end of the list occur in it too. If the real run behaves the same way, it halts after a few million
phases, that is after about 10^(0.24 p) steps for p phases, near 10^600,000.

## The exact run

`engine.cpp` follows the real run exactly: blocks above a size limit are advanced 25 phases at a time as integer
combinations `(sum of (-1)^j a_j k_(i+j) + d)/2^h` with a 52-bit multiply-add kernel (`k52.h`, needs AVX-512 IFMA),
smaller ones phase by phase, and the tail through the token rules (`tokens.h`). Every halving and division by 3 is checked to be exact, and
each big number is compared with its own recurrence modulo 2^61 - 1.

Checked: identical states to `macro.py` (which agrees with the published rules applied one at a time) at phases 1,000, 2,000 and 3,000;
two versions with different tile lengths and kernels agree at phases 30,000 and 60,000. At phase 401,075 of the real run, `check_end.py` ran five more phases by the token rules alone and got the engine's list, number by number
(6,367 blocks, first number 161,257 bits).

**2,500,622 phases without a halt** (the first number has 1,010,530 bits, so the tape has about 2^1,010,000 cells). The warning sign, a stray 2 in the tail, appeared once,
after phase 797,047, and was absorbed two phases later. A run this long has a chance of about 40 to 50% of passing without a halt, so the estimate stands. The run is the
long job `1RB1RF_1LC0LA_---0LD_1LE1RB_0RA0LB_1RE0RE-phase-engine-v3` (about 28 phases a second at the end, 4 cores; the cost per phase grows with the square of the phase number). The accelerated runs before this reached 10^1,047 steps.

## Files

| file | use |
|---|---|
| `law.py`, `forward.py` | one phase on a list of blocks |
| `test_law.py` | the law against the token simulator on random lists (`g++ -O2 -w -o tail tail.cpp` first) |
| `fit_first_block.py` | the table for the first block running out: one outcome per residue |
| `macro.py`, `test_macro.py` | accelerated token rules, any size; test against `oracle.c` (`gcc -O2 -o oracle oracle.c`) |
| `oracle.c` | the published token rules, one at a time |
| `tail.cpp`, `ask.py` | the same acceleration in 64 bits; `tail walk SEED SECONDS BLOCKS` is the random model |
| `engine.cpp`, `k52.h`, `tokens.h`, `start300.txt` | the exact run: `g++ -O3 -march=native -pthread -w -o engine engine.cpp; ./engine start300.txt 100000` (17 s) |
| `check_end.py` | the last phases before a halt (or any few phases) by the token rules instead of the phase rule, about 2 s a phase at phase 400,000 |
| `test_k52.cpp` | the kernel against schoolbook arithmetic, 60,000 cases |
| `make_states.py`, `compare_state.py` | reference states: `python3 make_states.py st 3000; ./engine start300.txt 3000 dump \| python3 compare_state.py st3000.txt` |
