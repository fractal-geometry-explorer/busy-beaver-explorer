# 1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB

bbchallenge id 52677. A BB(6) holdout, group G10 (one side of the tape grows like the square root of the step count, the other more slowly).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LA |
| B | 1LC | 0RE |
| C | --- | 0LD |
| D | 1LA | 0LF |
| E | 1RA | 1RE |
| F | 1LA | 0LB |

Family: **unary blocks split in halves, Collatz-like**. Decision: **open**, now reduced in Lean to an explicit map on
two lists of block lengths. Sibling: `1RB1LA_1LC0RE_---0LD_1RE0LF_1RA1RE_1LA0LB` (one transition differs; the same analysis, one row of the map differs).

Family: **unary blocks split in halves, Collatz-like**. Decision: **open**, now reduced in Lean to an explicit map on
two lists of block lengths. Sibling: `1RB1LA_1LC0RE_---0LD_1RE0LF_1RA1RE_1LA0LB` (one transition differs; the same analysis, one row of the map differs).

## What it does

At the moments the head is in state B on a `0` with a block of 1s directly on its left, the tape is always

    ... 0 1^g2 0 1^g1 0 1^k  B> 0  1^b 000 1^b1 000 ...

blocks of 1s separated by one `0` on the left of the head and by `000` on the right. Write `v gs bs` for it, with
the lists `gs = [k, g1, g2, ...]` (nearest first) and `bs = [b, b1, ...]` (b may be 0). The map G from one such
moment to the next (g, b = 0 when absent; `inc j` adds j to the first entry of a list, `inc j [] = [j]`):

| block next to the head | from | to |
|---|---|---|
| none | `v [] bs` | **halt** (B writes 1, C reads 0) |
| k = 1 | `v (1 :: g :: gs) (b :: bs)` | `v ((g + b + 3) :: inc 2 gs) bs` |
| k = 2 | `v (2 :: g :: gs) (b :: bs)` | `v ((b + 2) :: (g + 2) :: inc 1 gs) bs` |
| k = 3 | `v (3 :: gs) bs` | `v gs (0 :: inc 1 bs)` |
| k ≥ 4 | `v (k :: gs) (b :: bs)` | `v ((b + 3) :: (k − 2) :: inc 1 gs) bs` |

Blank tape is at `v [1] []` (`1 B> 0`) after its first step.

**The transfer loop.** With k ≥ 4 and b = 0, the block that moves to the left of the head is `111`, and the row
k = 3 erases it at once: after two rows the block k has lost two 1s and each of its neighbours has gained one, and
the first block on the right is empty again. So a long block next to an empty one is dismantled, half of it going
left and half right, down to 2 ones (k even) or 3 (k odd):

```
1^2 0 1^5 0 1^3 0 1^4 0 1^10 0 1^16 0 111 B> 0             step 1,463: the block 111 is erased
1^2 0 1^5 0 1^3 0 1^4 0 1^10 0 1^16 B> 0 000 1             step 1,467: 16 ones against an empty block
1^2 0 1^5 0 1^3 0 1^4 0 1^11 0 1^14 B> 0 000 1^2           step 1,514: two rules later
1^2 0 1^5 0 1^3 0 1^4 0 1^12 0 1^12 B> 0 000 1^3           step 1,557
...
1^2 0 1^5 0 1^3 0 1^4 0 1^17 0 11 B> 0 000 1^8             step 1,712: 16 = 2 + 2*7, 7 ones went to each side
```

`GA` is G with this loop done in one application.

## Halting

Blocks left of the head are never empty (every row puts blocks ≥ 2 there), so the machine halts in one way only:
the left list is used up, and since only the row k = 3 shortens it without putting something back, every block
left of the head must then be `111`. The typical way: the left list is down to one long block of x ones with an
empty block on the right; the loop turns x = 2j + 5 into a lone block of j + 1, i.e. it halves x + 3, as long as
the numbers stay odd. **If x = 3·(2^m − 1)** (3, 9, 21, 45, 93, ...) the chain ends on a lone `111` and the machine
halts (`bottom_halts`); otherwise an even number turns up and the head goes back to the right.

Counting: the left list is down to a single block about once in 180 applications of GA, with a block of the size
of the tape; a random number of that size is 3·(2^m − 1) with probability about 1/size, which adds up to an
expected number of halts of the order of 0.01 each time the tape doubles, for ever (a heuristic). No residue
invariant is known that excludes a halt.

## What is proved (Lean, kernel unless said otherwise)

- `lean/Rules.lean`: A crosses a block to the left and E to the right, for every length.
- `lean/Map.lean` (by hand):
  - `G_sem`: for every configuration x = `v gs bs`, if `G x = some y` the machine goes from x to y in at least one
    step, and if `G x = none` it halts from x (`v_one`, `v_two`, `v_three`, `v_big`: one theorem per row, for all
    block lengths);
  - **`halts_iff : HaltsFromBlank ↔ ∃ n, orbitFrom (.v [1] []) n = none`**: the machine halts from blank tape if
    and only if the orbit of `v [1] []` under G reaches a configuration with no (or an empty) block left of the head
    (`G_none_iff`). Nothing is assumed;
  - `loop`: the transfer loop for every k, by induction; `GA_sem` and **`halts_iff_fast`**: the same equivalence
    for the accelerated map GA;
  - `bottom_halts`: a lone block of 3·(2^(m+1) − 1) ones with an empty block on its right halts, 2m + 2
    applications of GA later.
- `lean/Few.lean`: few starts with one block halt (`few`, `runs`).
- `lean/Orbit.lean`: the orbit under GA does not halt in its first 20,000 applications (kernel) and its first 10^7
  applications (`native_decide`); by the step counts of `c/vsa.c` the latter is 1.9·10^18 steps of the machine.
- `lean/Blank.lean` (generated): the halting configurations; no halt in 10^4 steps (kernel), 10^7 (`native_decide`).

- `lean/Far.lean` (27 December 2026): step counts for the map. A block of K ones next to the head costs at least 2K steps
  (`v_big_at`), so taking it down in j rounds costs at least j·K (`loop_at`), for every K; `go_at` adds this up along the orbit.
- `lean/FarRun.lean`: **no halt in the first 10^27 steps** (`runs_1e27`): 10^10 applications of GA with this count, by compiled code
  (`native_decide`, about 9 minutes, `lean/check_far.sh`). The proved bound before this was 10^7 steps of the machine.

## Computed (trusted, not proved)

- `c/vsa.c` follows GA with exact step counts (128-bit): **no halt in the first 10^9 applications of GA
  (10^16 applications of G), which is 1,508,121,318,047,435,715,005,702 steps of the machine**; the tape then holds 988,764,137 ones.
  Steps grow like the cube of the number of 1s.
- `py/vmap.py check 20000`: the first 20,000 configurations of the orbit under G agree with a direct run of the
  machine cell by cell, at the steps the map says, and the orbit under GA is a subsequence of them.

## Few starts with one block halt (27 December 2026)

Start the map at a single block of x ones, `v [x] []`. Blank tape is such a start, with x = 1.

**Lean (`few`, `lean/Few.lean`, kernel).** For every R: of **all** x ≥ 0, fewer than **8^(R + 1)** halt within R + 1 applications of GA, with no
condition on the size of x. From every other x the machine makes at least R steps (`runs`). For example, of the x below 2^1,000,000 fewer
than one in 10^30,000 halts within 300,000 applications.

**Why few halt.** Take x < x' whose runs use the same rows of GA. At every moment the two tapes have the same number of blocks on each side,
no block of the first run is longer than the same block of the second, and at least one block left of the head is shorter (`Ord`).
The machine halts only when the left list is used up. A block leaves that list only when it has 1, 2 or 3 ones, and the
row says which, so such a block is equal in both runs and the shorter one is still there. A longer block that is taken apart passes
its difference on to the block it leaves behind or to its left neighbour. So the two runs cannot both halt, and at most one start belongs
to each history. There are 7 kinds of rows (`kind`).
The counting is `count_all` in `tools/lean/TM/History.lean`.

**Counts** (`py/few.py late`). Of the 4,096 starts x < 2^12, 7, 30, 115 and 309 halt within 10, 100, 1,000 and 10,000 applications of GA.
Of 20,000 random x of 1,000 bits none halts within 1,000. The script also checks that no two halting starts have the same history (x < 2^16,
up to 40 applications), and the order on 500 random pairs.

The number of ones on the tape grows by at most a few per application, so it takes about x applications to double it. The bound therefore
speaks about the early part of a run. It says nothing on the real start x = 1, whose tape has long outgrown it, and the machine stays open.

## Open

Whether the orbit ever uses up the left list. It is a Collatz-like question about the binary digits of the lone
blocks: neither a proof that it never happens nor a halt has been found.

## Reproduce

```sh
python3 holdouts/1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB/py/few.py late   # halting starts against the bound of lean/Few.lean
. /etc/profile.d/lean.sh && holdouts/1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB/lean/check.sh
holdouts/1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB/lean/check_far.sh     # the run of 10^27 steps, about 9 minutes
cd holdouts/1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB
python3 py/vmap.py check 20000         # the maps against the machine
python3 py/vmap.py run 40              # the orbit under G, with step counts (fast: under GA)
gcc -O2 -o vsa c/vsa.c && ./vsa 1e9 0   # 6 s; 1e12 takes about 100 minutes
```

## Pages

- [`pages/holdouts/1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB/explainer.html`](../../pages/holdouts/1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB/explainer.html)
- [`pages/holdouts/1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB/proof-status.html`](../../pages/holdouts/1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB/lean/check.sh
```

## Accelerated run

Trusted computation: `tools/c/rleaccel.cpp` (compiled port of `tools/py/bbtools/rleaccel.py`, checked against it by
`tools/tests/test_rleaccel_cpp.py`), blocks of 1, runs from blank tape without a halt to 1.14·10^25 machine steps (exact; tape:
1,966,426,611 cells). It ran about 30 minutes, resumed from a checkpoint after interruptions, so its macro count
(33,170,000,000) differs from an uninterrupted run's. Command: `g++ -O2 -o rleaccel tools/c/rleaccel.cpp && timeout 1800 ./rleaccel 1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB 1 1000000000000000 run.ck 300`.

## Write-only test at the left end (27 November 2026)

The end-signature screen of 27 November listed this machine's left end as a candidate for a finite end controller
beside a write-only bulk, the structure of DeepMind's proof of 1RB0LD_1LC0RE_---1LD_1LE1LA_1RA0LF_1LC1RE. The direct
test (10^9 steps; a trip leaves a 24-cell window at the end and goes more than 1,000 cells further): **passes, with one return state**.
Computed, not proved: all 1,769 deep trips from the left end come back in state A (48 end words in a 24-cell window, none new after the first quarter of the run). The left end is a finite machine that runs by itself, and it carries no information: what decides the halt is the block lengths of the map G, which no end word and no return state holds. Details and the other 11 candidates: [`recent-proofs/followup/write-only-test.md`](../recent-proofs/followup/write-only-test.md).

## Deep run: 10^12 applications of GA (7 December 2026)

Trusted computation, not proved: [`tools/deep-hunts/unary-blocks/blk.c`](../../tools/deep-hunts/unary-blocks/) runs the
step code of `c/vsa.c` unchanged (identical output at 10^7, 10^8 and 10^9 applications) with machine-word
block lengths and 128-bit step counts. **No halt in the first 10^12 applications of GA, which is
1,154,104,755,011,710,237,880,440,899,028,762 (1.15·10^33) steps of the machine**; the tape then holds 991,538,688,323 ones.

Near misses: the run logged 2,047,556,790 lone-block events with their deficit (how far the number was from the halting
form; 0 is a halt). For the 2,047,556,207 events with numbers of 16 bits or more, a random-number model expects 0.26
halts, and the near misses match that model (d=1: 1 seen, 0.8 expected; d=2: 1 seen, 1.0 expected; d=3: 3 seen, 2.1 expected; d=4: 3 seen, 4.1 expected; d=5: 6 seen, 8.3 expected; d=6: 18 seen, 16.5 expected), so not seeing a halt is unremarkable and nothing in the data
points to a structure that excludes one. (Smaller numbers come only in the first stretch of the run, which is fixed,
not random.) The model now
gives about 0.009 expected halts per doubling of the tape. Closest call among numbers of 16 bits or more:
application 22,477,566, lone block 10,485,757 (x + 3 = 10,485,760 = 5·2^21, one bit short). Reproduce: `gcc -O2 -o blk tools/deep-hunts/unary-blocks/blk.c && ./blk run ...` (see that folder's README).

## 100-times hunt, first stage: 1.02·10^13 applications of GA (9 December 2026)

Trusted computation, not proved: the same program (`tools/deep-hunts/unary-blocks/blk.c`, unchanged), resumed from the
7 December checkpoint as longrun job `1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB-blockhalving-100x`, which keeps running toward 10^14.
**No halt in the first 10,167,820,000,000 applications of GA, which is 1,124,389,743,285,571,180,621,651,813,689,034,107 (1.12·10^36) steps of the machine**;
the tape then holds 10,086,457,675,127 ones. The machine-step count now grows like the cube of the number of applications
(each halving costs about the square of the block length).

Near misses: 19,234,045,609 lone-block events logged. For those with numbers of 16 bits or more a random-number model
expects 0.28 halts in all, and the near misses still match it (d=1: 1 seen, 0.85 expected; d=2: 1 and 1.1; d=3: 3 and 2.3; d=4: 4 and 4.5; d=5: 6 and 9.1; d=6: 25 and 18.2; d=7: 40 and 36.4). Closest call among numbers of 16
bits or more: still application 22,477,566, lone block 10,485,757 (x + 3 = 5·2^21). Expected halts per doubling of the tape: about 0.009; odds for the rest of the hunt:
about 3% for the remaining factor of 10 to 10^14 applications. Numbers: `tools/deep-hunts/unary-blocks/summary-1e13.json`, `python3 tools/deep-hunts/unary-blocks/analyse.py` on it.

## 100-times hunt, second stage: 5.01·10^13 applications of GA (12 December 2026)

Same program and longrun job as the first stage. **No halt in the first 50,067,960,000,000 applications of GA,
which is 127,833,166,274,407,928,736,584,868,436,860,160,929 (1.28·10^38) steps of the machine**; the tape then holds 49,691,570,089,473 ones.
Over 90,007,369,974 lone-block events a random-number model expects 0.30 halts among numbers of 16 bits or more,
and the near misses still match it (d=1: 1 seen, 0.90 expected; d=2: 1 and 1.2; d=3: 3 and 2.4; d=4: 4 and 4.8; d=5: 6 and 9.6; d=6: 25 and 19.2; d=7: 42 and 38.5). Closest call: still application 22,477,566, lone block 10,485,757 (x + 3 = 5·2^21).
Odds for the rest of the hunt: about 1% for the remaining factor of 2 to 10^14 applications. Numbers:
`tools/deep-hunts/unary-blocks/summary-5e13.json`.

## 100-times hunt, final stage: 10^14 applications of GA (15 December 2026)

The longrun job reached its target at 19:58 UTC on 15 December. **No halt in the first 100,000,000,000,000 applications
of GA, which is 997,807,109,062,238,902,961,259,715,332,846,537,457 (9.98·10^38) steps of the machine**; the tape then
holds 99,264,037,327,483 ones. Over 175,976,472,431 lone-block events a random-number model expects 0.31 halts among
numbers of 16 bits or more, and the near misses still match it (d=1: 1 seen, 0.92 expected; d=2: 1 and 1.2; d=3: 3 and
2.5; d=4: 4 and 4.9; d=5: 6 and 9.8; d=6: 26 and 19.7; d=7: 44 and 39.4). Closest call: still application 22,477,566,
lone block 10,485,757 (x + 3 = 5·2^21). The 100-times hunt is finished; a further factor of 10 would have about a 3%
chance of a halt. Numbers: `tools/deep-hunts/unary-blocks/summary-1e14.json`.

**Correction (20 December 2026).** The step count above first appeared as 317,242,375,220,361,976,034,510,500,469,310,114,545 (3.17·10^38): the program keeps the
step count in 128 bits plus an overflow counter (`steps_hi` in the summary), and the write-up dropped the two
overflows. The correct count, steps_hi·2^128 + machine_steps, is 997,807,109,062,238,902,961,259,715,332,846,537,457 (9.98·10^38) steps; the number of
applications and everything else is unchanged.
