# 1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF

bbchallenge id 118184. One of the six-state holdouts whose halting from blank tape is open (group G10). Family: **halving list of blocks, halts at a power of two (probably halts)**.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LA |
| B | 1RC | 0RF |
| C | 1RD | --- |
| D | 0LE | 1RB |
| E | --- | 0LA |
| F | 1LD | 1RF |

## What it does

The visited tape is always a few (3 to 9) blocks of 1s separated by single 0s. Sweeps move material between neighbouring blocks: blocks merge, and chains of near-doubling lengths appear (97, 198, 397, 795), then dissolve. Both ends grow slowly (4,515 cells in 10^9 steps), in single cells on the left and bursts of 2 to 7 on the right. It looks like an iterated map on a short list of numbers with doubling: the bbchallenge wiki lists it as a potential Cryptid (chaotic).

```
the tape at the right end (1^k a = 1^(k+1) 0):
step  61,625,383  F 1^102 a 1^97 a 1^198 a 1^397 a 1^795 a 1^122 a 1^9
step 123,727,894  F 1^1014 a 1^1009 a 1^149 a 1^41 a 1^5
step 184,076,659  F 1^433 a 1^1266 a 1^832 a 1^34
step 245,968,753  F 1^313 a 1^308 a 1^620 a 1^653 a 1^809 a 1^125 a 1^10
```

## The rule (25 December 2026, Lean: [`lean/BlockMap.lean`](lean/BlockMap.lean), kernel only)

Look when the head is in D on a 0 between two lists of blocks; write a block of n ones as n − 1. A state is `(L, R)`, nearest block first; the
machine reaches `([2], [])` after 3 steps. One move takes the first left number a, with q = ⌊a/2⌋, and adds q to the next number on each side
(adding k to an empty list makes the number k − 1). Then

| case | next state |
|---|---|
| a odd | left list +1, and a 0 in front of the right list |
| a even, right list empty | left list +3 |
| a even, right list `0` | left list +6, right list empty |
| a even, right list `1 :: R` | left list +4, right list R with +1 |
| a even, right list `(d+2) :: R` | left list +4, then d and all of R move to the left list one by one; right list `0` |
| a even, right list `0 :: e :: R` | halt |

For large numbers this is one list with a pointer: halve the number at the pointer, give half to its left neighbour, and then step left (odd) or jump to
the right end (even).

* `halts_iff_map`: the machine halts from blank tape iff the orbit of this map stops.
* `halts_iff_mersenne`: it halts iff the orbit reaches `([2^(k+1) − 1], R)` with R not empty: **one block of length 2^(k+1) alone on the left**.

* `no_halt_long` (`lean/Long.lean`, native): **no halt in the first 4·10^25 steps.** `lean/Cost.lean` (kernel)
  gives every move its exact step count (`mcost`, `cost_rel`): moving two 1s of a left block of a + 3 ones takes 2a + 11
  steps, so halving a block of 2q + e + 1 ones takes 2q² + (2e + 9)q (`halveC`), and pouring the right half R back to
  the left takes 1 + Σ(e + 4) over its blocks (`pourC`). `go` follows the orbit from blank tape and adds up the counts;
  `runs_of_go` turns the total into a run of the machine. 2·10^9 moves, evaluated with compiled code
  (`lean/check_long.sh`, about 8 minutes, not part of `check.sh`), take 41,583,223,558,633,825,637,555,658 steps.

The rules in smaller moves are DeepMind's (see [`OUTSIDE.md`](OUTSIDE.md)).

## How likely is a halt?

Heuristic, from `hunt/odds.cpp` and runs of the map to 10^9 moves. n moves make about n cells of tape and take about 0.005 n³ steps (at n = 10^9). About 1 move in 60 leaves a new single
block on the left; its length has no preferred residue. Counting 2^−m for a number of m+1 binary digits, the expected halts per factor 10 of moves are
0.201, 0.179, 0.154, 0.384, 0.119, 0.106 from n = 10^3 to 10^9 (the 0.384 holds one lone block of 5 cells, worth 0.25 by itself): about 0.95 divided by the number of digits of n.
Random starts halt at 60 to 85% of that rate (3,112 of 20,000 against 3,739; 514 against 634; 48 of 3,000 against 81), so nothing protects the
powers of two. The sum grows without bound, like the logarithm of the number of digits, so the machine probably halts, but maybe very late.

**Run.** [`hunt/hunt.cpp`](hunt/hunt.cpp): 3·10^9 moves (about 10^26 steps) without a halt, same state as a slow program with the plain rules. The older
run of 1.94·10^22 steps ends near 1.5·10^8 moves. The same program then ran as a long job
to 10,000,000,000,035 moves (finished 26 December 2026; about 5·10^36 steps by the 0.005 n³ estimate) without a halt. The pointer met a lone left block 233,080,563,755 times. At the end
the list is `[419484250139, 3081343737145, 2661859487005, 2145448839097, 1951596043556, 145945400761, 985820967 | 0, 83264]` (lengths minus 1, nearest the head
last on the left and first on the right). The state after 3·10^9 moves was compared with the slow program, the end state was not. The next factor 10 (about 6 days on one core) has a chance of 5 to 7%.

**Faster program (27 December 2026).** [`hunt/listhunt.h`](hunt/listhunt.h) takes a whole word of moves per table lookup: the last binary digits of the three
rightmost numbers fix which moves come next, and the word acts on the numbers as one linear map. It runs 1.2 to 1.8 times as fast as the first
program (about 1.5 times on average, 2·10^8 moves per second or more). It gives the same state as the first program after 2,000,000,010 moves and, from the end state above, after
10,005,000,000,016 moves, and the same result as single moves (`PLAIN=1`) on 400 random starts, 54 of which halt. The run goes on from the end state
above to 10^14 moves as the long job `1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF-table-hunt`, 5 days or so on one core.

## Few starting lists halt (27 December 2026)

A state of the map is a pair of lists (L, R), and the run starts at ([2], []). One can vary **any one number of the left list**, keep all others fixed, and ask how many values
lead to a halt.

**Lean (`few`, `lean/Few.lean`, kernel).** For all lists A, B and R, where A does not begin with 0, and every n: of **all** x, fewer than **5^(n + 1)** halt from
(A ++ (x + 1) :: B, R) within n + 1 moves. The machine does the same (`halts`, `runs`). For example, of the x below 2^1,000,000 fewer than one in 10^21,000 halts within
400,000 moves. The real run has A = [], x = 1, B = [] and R = [].

**Why few halt.** Take two starts whose moves have the same kinds (four kinds). Then the lists always have the same lengths, every number of the first is at most the number of
the second, and the left lists differ (`Ord`), because halving the first number hands the difference on to its left neighbour. A halt needs the left list [0], so not both can halt.
At most one start belongs to each history.

A number of the right list cannot be used in this way: ([1], b :: R) halts for all b and R (`right_free`).

**Counts** (`py/few.py late`). Of the 4,096 starts ([x + 1], []) with x < 2^12, 9, 75, 300 and 791 halt within 10, 100, 1,000 and 10,000 moves.

This speaks about the early part of a run with one long block. It fits the estimate above that the machine probably halts, maybe very late. It counts starts and does not say whether
x = 1 is one of the rare ones. The machine stays open.

## Halting

Two halting transitions, C1 and E0. Lean (`lean/LeftEdge.lean`, a closed tape language of windows of 6 cells from `bbtools.ctl`, closure by `native_decide`): every halt from blank tape has exactly `1 1 1 1 1` and then blank tape to the left of the head (`halt_left`), i.e. it happens within six cells of the left end. The block map is above.

## Status

**Open.** Lean: `lean/LeftEdge.lean` with `lean/EdgeCert.lean` (a closed tape language of windows of 6 cells from `bbtools.ctl`; closure and halting check by `native_decide`, the automaton lemmas by the kernel): every halt from blank tape has exactly `1 1 1 1 1` and then blank tape to the left of the head (`halt_left`). Plus the generated `lean/Blank.lean`. `lean/Cost.lean` and `lean/Long.lean`: no halt in the first 4·10^25 steps (exact step counts of 2·10^9 moves of the block map; `lean/check_long.sh`, about 8 minutes).
Deciders tried without success: `bbtools.ctl` with windows K = 2..6 (no closed language without halts), `ngramcps`
with widths 2..6, plain and with `-H 2`, `-H 3`, `-U`.

## For later

- Follow the long job to 10^14 moves. If it halts, compute the exact step count and certify the run.
- `cert_closed` (3,984 abstract configurations) runs out of memory under `decide +kernel` here; a smaller
  language or a kernel-friendlier check would make the left-end result kernel-only.

## Pages

- [`pages/holdouts/1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF/explainer.html`](../../pages/holdouts/1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF/explainer.html)
- [`pages/holdouts/1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF/proof-status.html`](../../pages/holdouts/1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF/proof-status.html)
