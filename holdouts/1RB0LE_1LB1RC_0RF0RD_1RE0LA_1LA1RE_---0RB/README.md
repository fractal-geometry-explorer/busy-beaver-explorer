# 1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB

bbchallenge id 145825. Group G01. **Block stack machine**: the tape is a stack of blocks of 1s; P(n) → P((3n+7)/2) for odd n, and a halving
recursion with pushes and pops for even n that ends in a halt, a provable endless loop, or a new P. Open;
probably non-halting. The model is proved in Lean, and so is its reduction to one recursive function: the
machine goes from P(n) to P(G(n)) with G(x) = x + G(1 + G(x/2 − 2)) for even x, and halts iff the evaluation meets
G(4) (an argument with x + 4 a power of 2) before G(6) (x + 4 = 5·2^a, a proved endless loop). No halt or loop in
1,500 rounds by Lean (native_decide), 6,448 rounds by the C hunter (n then has 4,632,977 bits).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LE |
| B | 1LB | 1RC |
| C | 0RF | 0RD |
| D | 1RE | 0LA |
| E | 1LA | 1RE |
| F | --- | 0RB |

## What it does

Two kinds of configuration (k ≥ 0 stack blocks S1 … Sk, all blocks of 1s separated by `00`):

    P(n)          = 0^inf E> 0 0 1^n 0 1 0^inf                                (head at the left end)
    E(S, p, q, r) = 0^inf 1^S1 00 … 1^Sk 00 1^p 00 1^q 0 1^r E> 0^inf          (head at the right end)

P(n) goes to E([], 2, n−2, 2) in 5n − 6 steps. Then each sweep of the head (right to left and back) does:

| case | next | steps |
|---|---|---|
| q ≥ 4 | (p+2, q−2, r+1) | 8q + 4r − 9 |
| q = 3 | (p+2, 1, r+1) | 4r + 15 |
| q = 2, r = 1 | (p+2, 3, 1) | 31 |
| q = 2, r = 2 | **halt** | 21 (with the halting transition) |
| q = 2, r ≥ 3 | push p+2; (1, r−2, 1) | 8r |
| q = 1, stack S'·x | (S', x, p+r+4, 1) (pop) | 8r + 22 |
| q = 1, empty stack | P(p+r+4) | 3p + 11r + 35 |

From (p, 2, 3) the machine pushes p+2, works on (1, 1, 1), pops back to (p+2, 6, 1) and is at (p+6, 2, 3)
again: once (q, r) = (2, 3) occurs it never halts. So each round from P(n) ends in a halt, in this endless loop,
or in a new P. For odd n the round is P(n) → P((3n+7)/2); for even n the q block runs down to 2 with r = n/2 and
the recursion starts. From blank tape: P(1) at step 9, P(5) at 51, then n = 11, 20, 67, 104, 277, 419, 632,
2070, 5378, 11434, 24303, 36458, 77479 (step 8,252,212,075), …

Executable model: `py/model.py` (`run_P`); the same model as a Lean function: `sweep` in `lean/Orbit.lean`.

## The rounds as one recursion

Every state inside a round, after the first sweep, has r = 1 at the start of a level: the push leaves (1, r−2, 1)
and the pop leaves (x, v, 1). Write G(x) for what the level that starts at E(S, p, x, 1) adds to p before it merges
(the merge gives a block of p + G(x)). Reading off the table:

    G(x) = (3x + 7) / 2              x odd
    G(2) = 10,  G(4) = halt,  G(6) = endless loop
    G(x) = x + G(1 + G(x/2 − 2))     x even, x ≥ 8   (push p + x, solve x/2 − 2, pop, solve what came back)

and a round is P(n) → P(G(n)) for every n ≥ 5 (for odd n this is the old (3n+7)/2). From P(5): 11, 20, 67, 104, …
as before. With z = x + 4 the descent x → x/2 − 2 is z → z/2, so an even argument with x + 4 = u·2^a (u odd)
descends a levels to the odd bottom u − 4: the evaluation **halts iff some argument has x + 4 = 2^a**, and **never
halts once some argument has x + 4 = 5·2^a**, whichever comes first. All of this is proved in `lean/Reduce.lean`
(`level`, `level_halt`, `level_loop`, `round_val`, `round_halt`, `round_loop`, `halts_of_orbitG`,
`not_halts_of_orbitG`), from the sweeps of `Model.lean` and the loop of `lean/Loop.lean`.

Evaluating G instead of the sweeps is much faster: round 651, which the sweep model had not finished after 3·10^8
operations, is 8,976 calls of G. Most rounds are a handful of calls; a few are deep: round 697 makes 5.7 million calls
(3,673 nested levels) and takes n from 22,199 to 394,624 bits, round 3,418 makes 5.1 million.

**Two-way hunt** (`c/ghunt.c`, GMP, run as the longrun job `1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB-ghunt`):
no halt and no loop in the first 5,793 rounds (n then has 917,352 bits). Round 5,794 is the deepest so far: 56 million calls, 11,713 nested levels, and it takes n from 917,352 to 4,592,750 bits. The
run was paused after 6,448 rounds (n has 4,632,977 bits), with no halt and no loop. Random
starts halt in a round about as often as the sweep model said (2% at 10 digits); the arguments that reach G(4) come
down a long chain of shrinking sub-problems, which is why the rate falls only slowly with the size of n.

**Halting condition.** The machine halts iff some round of the orbit reaches (q, r) = (2, 2) before any
(2, 3).

**Heuristic.** For random P(n) with d digits the next round halts with frequency 4.4% (d = 6), 2.7% (8),
2.0% (10), 1.0% (12), 0.55% (15), 0.25% (20) (and loops forever with frequency 1.5%, …, 0.03%): roughly
∝ d^−2.3. The run's n has thousands of digits after 650 rounds (round 157 alone took n from 814 to 7,705 bits),
so a later halt looks very unlikely. No probability model is worked out.

## What is proved

| level | result | where |
|---|---|---|
| kernel | halting configurations; no halt in 10⁴ steps (10⁷ by native_decide) | `lean/Blank.lean` |
| kernel | 12 local rules (generated) | `lean/Rules.lean` from `py/rules.py` |
| kernel | crossing lemmas `cross_l` (E moves the hole left, 3 steps per 1) and `cross_r` (B moves right, 5 per 1), by induction; every row of the table above for all S, p, q, r (`round`, `rounds`, `sweep_q3`, `sweep_q2r1`, `sweep_halt`, `sweep_push`, `sweep_pop`, `sweep_pop_nil`, `to_P`, `from_P`) | `lean/Model.lean`, `lean/Orbit.lean` |
| kernel | `sweep` (one model step, j rounds at once) is sound for every input; `orbit fuel k 5` is sound; blank → P(5) in 51 steps | `sweep_sound`, `orbit_sound`, `init_P5` |
| kernel | 80 P-rounds without a halt, > 10¹⁰⁰ steps | `orbit_kernel`, `kernel_bound` |
| native | 650 P-rounds without a halt, > 10⁹⁷⁰⁰ steps (n has 16,129 bits) | `orbit_native`, `native_bound` |
| kernel | **no halt in 10^4160 steps** by the kernel alone: 527,022 sweeps (`ks` is `sweep` written for the kernel) (about 2.5 minutes, 2 GB) | `long_run`, `lean/LongKernel.lean` |
| trusted | the model reproduces all 14 P-events of the real run up to 10¹⁰ steps, steps exact | `py/model.py blank 1e10`, `c/pevents.c` |
| kernel | (q, r) = (2, 3) loops forever: `E S (p+1) 2 3` → `E S (p+7) 2 3` in 128 steps | `loop_cycle`, `loop_never`, `lean/Loop.lean` |
| kernel | the reduction: P(n) → P(G(n)), a G(4) in the evaluation is a halt, a G(6) an endless loop; from blank tape, `orbitG f k 5 = .halt` proves a halt and `= .loop` proves non-halting | `round_val`, `round_halt`, `round_loop`, `halts_of_orbitG`, `not_halts_of_orbitG`, `lean/Reduce.lean` |
| native | 1,500 rounds without a halt or a loop; the run reaches P(g) with g ≥ 2^397,875 | `orbitG_native`, `running_native`, `lean/Reduce.lean` |
| trusted | 6,448 rounds without a halt or a loop (n has 4,632,977 bits) | `c/ghunt.c` (longrun job `…-ghunt`) |
| heuristic | halting frequency per round falls like d^−2.3 | `py/model.py frac 4000` |
| open | does it halt? | |

`symtm` cannot cross the blocks of 1s by itself (crossing `1^k E> 0` reads the cell left of each copy:
`1 1 E> 0 → 1 E> 0 1`), hence the two hand-written crossing inductions.

## Reproduce

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB/lean/check.sh          # ~6 min (5 of them the 1,500-round native_decide)
python3 holdouts/1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB/py/rules.py > holdouts/1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB/lean/Rules.lean
python3 holdouts/1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB/py/model.py blank 1e10
gcc -O2 -o pevents holdouts/1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB/c/pevents.c && ./pevents 10000000000    # ~4 min
python3 holdouts/1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB/py/model.py far 650                                # ~2 min
python3 holdouts/1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB/py/model.py frac 4000                              # slow for large d
python3 holdouts/1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB/py/greduce.py check 400                           # G agrees with the model, ~30 s
python3 holdouts/1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB/py/greduce.py far 1500                            # ~6 min
python3 holdouts/1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB/py/hdepth.py table 20000                         # h(u), ~20 s (10^6: ~25 min)
python3 holdouts/1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB/py/hdepth.py orbit 400                           # near misses of the orbit, 4 s
gcc -O3 -o gdip holdouts/1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB/c/gdip.c -lgmp && LR_CKPT=. ./gdip 5793     # dips per round, ~10 min
gcc -O2 -o ghunt holdouts/1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB/c/ghunt.c -lgmp && LR_CKPT=. ./ghunt 5793  # the hunt (rounds.txt, state.bin)
```

## Further work

- A probability model for G: each even argument spawns a sub-problem of half its size and a follow-up whose size
  is a random multiple of it; the halt needs one branch of this tree to come down to an argument 2^a − 4. The
  fraction of random starts that halt falls roughly like (digits)^−2.3, not like 2^−bits, which a branching
  random walk on log x would explain.
- A faster evaluator for deep rounds: the cost is in additions of numbers with millions of bits, and the control
  flow only reads the low bits (2-adic valuations) and whether an odd part is 1 or 5.

- **No residue invariant (checked, negative).** A set of classes mod N that holds every argument x + 4 of the
  run and no power of 2 does not exist for any of the 10,858 moduli N ≤ 65,535 dividing lcm(1..100)·2^30: the
  first 690 rounds already reach an argument in a 2^b class for each of them (`py/gresidue.py`). The sharper form
  with a condition on the odd part fails too. Each x + 4 = u·2^a runs the same tower of sub-calls for its u,
  whatever a is, so it halts exactly when a ≥ h(u). Here h(9) = h(17) = h(21) = 1, h(7) = 2, h(3) = 4, and 907 of
  the odd u < 4,000 halt at some depth. For every odd N < 20,000 dividing that lcm, the run reaches some
  (u mod N, a) that matches a halting pair. The arguments are spread evenly mod 2^k and mod small odd m. What
  keeps the run from halting is size: its odd parts are hundreds of bits long and never come down to the small u
  that halt. A proof will need a size or ordering argument, not a congruence.

## The halting depth h(u) (7 December 2026)

Write an argument as x + 4 = u·2^a with u odd. Its evaluation climbs the tower of u: level j calls G once more on
1 + (the value at level j − 1), and the tower does not depend on a. So x halts exactly when a reaches the first level
h(u) whose call halts. **Lean** (`lean/Depth.lean`, kernel): a halt at depth a is a halt at every depth above it
(`G_halt_up`, `halt_depth_up`), the same for the endless loop (`G_loop_up`, `loop_depth_up`), and one level of the
tower is the call below it followed by one more call (`G_tower`). So h(u) is well defined. Small entries are checked
by evaluation (`h9`, `h17`, `h21`, `h7`, `h3`, `h11`: h(11) = 16).

**The table** (`py/hdepth.py table`, memoized by odd part; all odd u < 10^6, up to level 40, in
`/mnt/project-files/g-hdepth/h_table_u_lt_1e6.txt.gz`): 150,435 of the 499,998 odd u halt at some level ≤ 40, 53,981
reach the proved loop 5·2^a first, 3,253 have a tower that needs itself (an endless recursion, so never a halt),
and the rest show no stop up to level 40. Among the halting ones h ranges over 1 … 40, falling slowly (20,657 at
h = 1, 5,444 at h = 10, 187 at h = 40).

**No formula.** h(u) = 1 needs u ≡ 1 (mod 4) (for u ≡ 3 the level-1 sub-argument (3u + 5)/2 is odd) and then exactly
(3u + 5)/2 = u'·2^a' with h(u') ≤ a': the halting set is a backward tree of affine preimages, like a Collatz tree.
Knowing u mod 3^k tells nothing about h (the same score as shuffled labels for k ≤ 9). Knowing u mod 2^k helps a
little and only slowly (the most common h in each class is right 30% of the time at k = 14, against 15% shuffled).

**The size law.** The chance that a random odd u of b bits halts within a levels falls exponentially in b, about 5.5%
per bit (factor 0.94–0.95), not like a power: P(h ≤ 1) = 0.105 at 10 bits, 0.038 at 20, 0.017 at 32, 0.0072 at 48,
0.0029 at 64, 0.0004 at 96, 0.0002 at 128 (`py/hdepth.py sample`, 20,000–50,000 u each).

**The orbit against h.** Every call of the real orbit is a non-halt, so a < h(u) for each of them; the question is
the margin. Odd parts of at most 40 bits occur only in rounds 3 to 31 (108 of them). Four came within one level of a
halt: (u, a) = (3, 3) in round 3 (h = 4), (8173, 2) in round 15 (h = 3), (163638077, 1) in round 24 (h = 2) and
(18459511, 2) in round 31 (h = 3); (5719, 1) in round 11 was one level from the loop. After round 31 the smallest odd
part of any call is 47 bits, and the gap only grows: in each round the smallest odd part met stays within 189 bits of
n itself (median 3, 99th percentile 55, over the 5,793 rounds up to n of 917,352 bits; `c/gdip.c`). The deepest
round so far, 5,794 (56 million calls, 11,713 nested levels, n from 917,352 to 4,592,750 bits), dips only 33 bits
(longrun job `…-gdip-5794`): deep rounds go deep in nesting, not down in size. A halt needs an
odd part of 1, a dip of all of n's bits. With the 5.5% per bit law, a dip of 189 bits already has odds near 10^-5,
so a dip of 10^6 bits is out of reach of any heuristic chance; the measured dips (about a factor 10 rarer per 38
bits) agree with that rate. This is the size comparison the residue route lacked, as a measurement; proving a bound
on the dip is the open step.

## Pages

- [`pages/holdouts/1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB/explainer.html`](../../pages/holdouts/1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB/explainer.html)
- [`pages/holdouts/1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB/proof-status.html`](../../pages/holdouts/1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB/proof-status.html)
