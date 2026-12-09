# What the counter does when its reserve runs out

Work item 17 of the 6 December leads list: compute symbolically what the log-growth counter of
1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_---0LB does when the reserve `(011)^k` is used up.

**Short answer.** The counter's arithmetic is now known exactly, and it is small. Read in 3-cell blocks `011` = 0 and
`111` = 1, the word left of the block of ones is a binary number, and each block is a two-state transducer for
the leftward sweeps (proved in Lean for the whole present era, `../lean/Counter.lean`, `../lean/Era.lean`). The
reserve is nothing special: it is the 512 high zero bits of a 540-bit counter that started at 0 at turn 543.
"Running out" is the first time a signal leaves the top of the counter. If that signal is A, the era changes; if
it is D or F, the machine halts. Which one happens is a deterministic function g(R) of the reserve size alone. It
is computed exactly here for every R from 0 to 213: 101 of the 214 halt. The real value g(512) needs about
10^21 operations with the best method found, so it is still out of reach.

## The counter

Each turn's leftward sweep enters the word in state A, D or F (a *signal*). A block answers on its own and sends
the head back right in state E:

| block | A | D | F |
|---|---|---|---|
| `011` (bit 0) | swallowed | passes F | becomes `111`, passes A |
| `111` (bit 1) | passes D | passes A | becomes `011`, passes F |

The right end feeds the word one F every other turn (the turns that start with `N` odd); the turns between leave
it alone. So per tick (two turns), as arithmetic on the bits (lowest bit next to the block of ones):

1. Add 1 at bit 0 with an ordinary binary carry; say it sets bit j to 1.
2. Count the run of ones just above bit j: L ones, then a 0 at bit j + L + 1.
3. If L is even, stop. If L is odd, add 1 at bit j + L + 2 and repeat from step 1 there.

A signal that leaves the top of the word onto blank tape decides the era: A starts a new era (`LeftEnd.lean`),
D or F halts the machine (`top_D`, `top_F`).

The present era starts at turn 543 (step 1,081,420) with the top
`aabbabbaabbbbaaaaaaaaaaaaaab` (28 blocks, from the left) above 512 blocks `a` and nothing else: the counter is
0 (`era_start`). The bit model reproduces the direct simulation exactly (20,000 turns from turn 1,000, and the
word at turn 1,000 is the counter after 229 ticks from 0).

It also reproduces all 48 finished cut-reserve runs of `../counter/` to the turn, and settles the 5 that
`fastturn` had stopped early (`cutcheck.py`): k = 64, r = 6 and 7 end at turns 504,099,537 (era change) and
535,427,074 (halt); k = 66, r = 4, 6, 7 are era changes at turns 503,572,481, 1,217,338,779 and 1,076,039,963.
So the cut samples are 20 halts in 53.

**Why 1.236 per bit.** Between two F's a bit is constant, and F's flip it. With each signal type spread evenly
over the two values, the densities (f, a, d) of F, A and D map to (f/2 + d/2, f/2 + d/2, a/2) one bit up. The
largest eigenvalue is (1 + √5)/4, so the signal rate drops by a factor √5 − 1 = 1.2361 per bit. The fit of the
exact engine gave 1.2335, and the stream measurements below give 1.235.

## The run-out as a stream problem

Let s_k be the stream of signals that leaves the lowest k bits of a counter that starts at 0 and gets one F per
tick. Bit k is a two-state transducer on s_k, so s_{k+1} = τ(s_k) with τ started at bit value 0.

The map on k-bit counters is a bijection (checked for k ≤ 16), so the orbit of 0 is a cycle. The low k bits
come back to 0 every 2^m(k) ticks, and s_k is periodic: one period u_k repeated. One period of s_k carries an
even or odd number of F's. If even, bit k is back to 0 after one period and u_{k+1} = τ(u_k). If odd, it takes
two and u_{k+1} = τ(u_k u_k), and m(k+1) = m(k) + 1. That gives u_k exactly by iterating τ on words
(`uk.c`): m(k) ≈ k/2 and |u_k| ≈ 1.165^k (2·10^9 symbols at k = 140).

The era's outcome needs only the start of s_R (the stream into the 28-bit top P), about 100 to 1,500 symbols
(column `symbols into P`). `gR.c` builds u_k up to k = 135 and, for R > 135, runs u_135 periodically through
R − 135 more zero bits. The cost is about 600 · 1.236^(R−135) symbols, so R up to about 215 takes minutes.
`gdirect.c` (plain tick-by-tick runs) agrees for every R from 0 to 48.

### g(R) for R = 0 to 213

H = the era ends in a halt, e = an era change (A leaves the top). R from left to right, 0 to 213:

    eHeeeeHeHHeeeHeeHeHHeHHHHHHeHHHHHeeHeeHeHeHHeeeeHeeeeeeHeeeHeeHeHeHHeHeeHHHHHeeeHHeHeeHeHeeeHeeHHHHHeeHeHHHeHHeeHHHHeHeHeeeHeHHHeeHHHHeHeeHHHeeeeeeeeeHeeHeeHeHHeeHHeeeHHeeeHeHeeHHeeeHHHHeeeHeeHeHHeeHeeHeHHeHHeHeeeH

101 halts in 214 (47%); 31 of 68 for R ≤ 67, 32 of 78 for R ≥ 136. No pattern is visible. Full rows,
with the periods and stream lengths, are in `gR_results.txt`.

These are hypothetical eras, the same top over other reserve sizes. They say nothing about R = 512 except as a
base rate: about one era in two ends in a halt, not one in three as the cut-reserve samples suggested.

### Why R = 512 is out of reach

The first symbols of s_512 need about 600 · 1.236^(512 − j) symbols of s_j. Below some level j the stream's
period is shorter than that and can be reused; above it, it cannot. The two meet at j ≈ 315, where both are
about 10^21 symbols. The u_k do not compress: a straight-line grammar of u_k, hash-consed and transduced level by
level, grows in step with |u_k| (its memo is about a fifth of |u_k| at k = 80). That is the chaos Racheline describes on the
bbchallenge wiki, now located in one concrete place: the iterated two-state transducer τ applied to F^∞.

### The odometer view gives no shortcut (7 December)

Because the low k bits return to 0 every 2^m(k) ticks, the counter state after N ticks is a function h(N) of the
2-adic number N: the low K bits depend only on N mod 2^l whenever m(K) <= l. The hope was that h is computed by a
finite transducer reading N's binary digits from the low end. Then the first signal to leave the top could be
found digit by digit. The test is the Myhill-Nerode count: after reading the low l digits r, how many different
functions N' -> h(r + 2^l N') remain once the K fixed bits are removed?

The answer is exactly |u_K|, the length of one period of the stream, for every l from 0 to 18 (K = 32, 909
classes out of 262,144 residues). An upper bound holds for every l: the bits above K at tick r + 2^l N' are the
transducers applied to the first p(r) + N'·|u_K| symbols of s_K, so the residual depends only on p(r), the number
of symbols the low K bits have emitted by tick r. The lower bound is measured (`odometer_nerode.py`): residues
with different p(r) give different residuals within 256 periods and 64 bits.

| digits l | 4 | 8 | 12 | 16 | 18 |
|---|---|---|---|---|---|
| fixed bits K | 5 | 14 | 22 | 29 | 32 |
| classes = \|u_K\| | 8 | 31 | 117 | 426 | 909 |

So the smallest automaton that reads N from the low end has one state per symbol of the stream, about 1.36 more
per digit, and never stops growing. It is not finite, and it is not smaller than the stream itself. Reading N from
the high end is worse: every prefix is its own class (2^d classes after d digits, checked for K = 30, 32 and 35).
The odometer view is therefore the stream method in other words. Any shortcut has to compress the words u_k, and
that is the step the straight-line grammar test already found to fail. g(512) stays at about 10^21 operations.

### Three more shortcuts that fail (9 December)

Work item 1 of the 9 December list asked for a faster way to g(512): compose and minimise the iterated transducer,
or use the group structure. Neither gives one. g(512) stays at about 10^21 symbol operations, and with a
bit-parallel engine on 4 cores (about 4·10^10 symbols a second) that is centuries, so it was not run.

1. **The counter is an automaton group, with no sign of contraction.** As maps on bit strings (lowest bit first) the
   three signals are F = s(A, F), A = (1, D), D = (F, A), with s the swap of the bit and 1 the identity
   (`autgroup.py`). A tick is F, the stream u_k is the section of F^(2^m(k)) at 0^k, and a short reduced form of
   u_k in this group would be the shortcut. The group has some relations (A and D commute, `same((1,2),(2,1))`),
   but the minimised automaton of F^n has almost as many states as the unreduced one, and their number grows
   like n^1.7:

   | n | 16 | 64 | 256 | 1,024 |
   |---|---|---|---|---|
   | states, reachable | 138 | 1,060 | 12,020 | 152,803 |
   | states, minimised | 129 | 1,008 | 11,537 | 147,884 |

   In a contracting group the sections of F^n would fall into a finite nucleus a few levels down and powers
   would cost O(log n). Here 97% of the sections of F^1024 are different elements.

2. **Composing and minimising τ^n does not shrink it.** The question for a block of n bits is "what leaves the
   top first". Over all 2^n configurations and all input streams, the Myhill-Nerode classes for this question
   are about 0.58 · 2^n (`block_nerode.py`: 38,232 classes of 65,536 at n = 16 for A against D or F, 40,963 for
   the exact signal), so the minimal transducer for the top 540 − j bits has about 2^(540−j) states. Pulling the
   halting condition back from the top as a minimised automaton and running the periodic u_j through it is
   therefore no cheaper than running the bits.

3. **The prefixes of s_k do not repeat across levels.** If s_a and s_b began with the same long word, g would
   repeat in R for a while. Over every pair a < b ≤ 120 the longest common prefix is 18 symbols (`prefix_lcp.c`),
   what random words of three letters give.

The period lengths also follow a clean rule: |u_(k+1)| / |u_k| is φ = 1.618 when u_k has an odd number of F's
(two copies through a level that keeps about 1/1.236 of its input) and φ/2 = 0.809 when it is even, so
log |u_k| is a random walk with drift 0.156 and spread 0.34 per level (k ≤ 135). A lucky dip could move the
meeting level of the method above, but bringing the cost down to a feasible 10^14 needs a dip of about five
standard deviations near level 390, and the walk cannot be read
without computing u_k. The question stays where the section above left it: g(512) needs a new structural fact
about τ^R applied to F^∞.

## What this changes

- The machine within an era is a closed, small system: a 540-bit counter with one rule, proved in Lean
  (`present_era_reach`, `present_era_halts`). No Turing machine is left in the question for this era.
- The halt at the end of the present era is a yes/no fact about τ^512 and the top P, at about 10^49 ticks, about
  10^99 steps. It is decidable in principle and out of reach in practice (about 10^21 symbol operations).
- If this era ends without a halt, the next one has a fresh reserve of about 10^49 zero bits under a new top (the
  final 540-bit word), and the same question comes back with odds again near one half.

## Files

| file | what it does |
|---|---|
| `gR.c` | g(R) by the periodic-stream method. `gcc -O2 -o gR gR.c && ./gR 135 213 2600000000` (needs about 6 GB; about 50 minutes, most of it for R > 200) |
| `gdirect.c` | g(R) by plain ticks, for checking (R up to about 60) |
| `uk.c` | the periods u_k and m(k) |
| `bsim.c`, `cutcheck.py` | the bit model on the cut-reserve start tapes, compared with `../counter/cut_results.json` |
| `odometer_tick.c`, `odometer_nerode.py` | the tick map from 0, and the Myhill-Nerode count of h read from the low digits of N |
| `gR_results.txt` | g(R), R = 0 to 213 |
| `autgroup.py`, `block_nerode.py`, `prefix_lcp.c` | the three failed shortcuts of 9 December: group automata of F^n, Nerode classes of an n-bit block, common prefixes of the s_k |

Lean: `../lean/Counter.lean` (block rules, word transducer, both turns, ticks; kernel only) and `../lean/Era.lean`
(the era start from blank tape by compiled evaluation, `native_decide`, and the two era theorems).
