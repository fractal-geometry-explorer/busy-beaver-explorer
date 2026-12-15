# Deep run of the halving map of 1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_---0LC (9 December 2026)

`holdouts/1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_---0LC/lean/Halving.lean` proves (kernel, `Halving.halts_iff`) that the
machine halts from blank tape iff the iterates of the halving map `nxt` from `hv [] 0 0 [1]` reach a frame where it is
undefined. `hvrun.c` is a C port of `py/halving.py`'s `fast` (all halving rounds of one block in one step), with the
same wall-chain statistics, longrun checkpoints and a near-miss histogram.

- Lists are machine-word stacks, the block nearest the head last; the sweep's list `A` shares the left stack and `T`
  the right one, as in the Lean frames.
- It stops and checkpoints at a halt (`nxt` undefined) and at a hand-over to the block map (`fb`), which never
  happened.
- `./hvrun plain N` prints the same lines as `python3 py/halving.py run N`: checked identical at N = 10^6 and 2·10^7.

## Near misses

A **wall chain** starts at an odd step with no block on the left (`hv [] w 1 R`); with u = w + 2 the chain halves u
while it is even and the map stops at u = 4, so a chain halts iff u is a power of two. The deficit of a chain start
is the bit length of the odd part of u, minus 1 (0 iff u is a power of two). `summary.json` holds the histogram
[bit length of u, deficit, count] and the closest call among starts of 16 bits or more.

## Result (job `1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_---0LC-halving-map-hunt`, still running toward 10^14)

At 993,600,000,000 map steps (about 5,000 times the 2·10^8 steps of the Python run, 70 minutes on one core):
**no stop, no hand-over**. The blocks hold 607,577,777,038 cells, in at most 31 blocks on a side. 5,108,968,957 wall
chains, the largest start 6.08·10^11, at most 31 halvings in one chain, **none from a power of two**.

For the 5,108,967,645 chain starts of 16 bits or more, a model where u is a uniform random number of its bit length
expects 0.54 powers of two; the near misses follow that model (deficit 2: 1 seen, 1.1 expected; 3: 1 and 2.2;
4: 2 and 4.3; 5: 8 and 8.6; 6: 23 and 17.2; 7: 40 and 34.5). The closest call is still the early one, u = 57,344 =
binary 1110000000000000 at map step 359,510. The heuristic `expected_by_chance` sum (Σ 1/(u ln 2) over chain starts)
went from 1.446 at 2·10^9 steps to 1.609 at 10^12, about 0.026 per e-fold of the tape, almost all of it from the
first few small chains.

## Reproduce

```sh
gcc -O2 -o hvrun tools/deep-hunts/halving-map/hvrun.c -lm
python3 holdouts/1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_---0LC/py/halving.py run 2e7 > p.txt; ./hvrun plain 2e7 | diff - p.txt
./hvrun plain 9.936e11        # about 70 minutes; the last line is the result above
./hvrun run 1e14              # checkpointed (state in ./ck or $LR_CKPT)
```

## Update, 9 December 2026 19:45 UTC

1.13·10^13 map steps (`summary.json` now holds this checkpoint): no stop, no hand-over; 53,417,203,078 wall chains,
largest start 6.92·10^12, at most 34 halvings, none from a power of two (0.59 expected among starts of 16 bits or more).
Near misses by deficit, seen against expected: 2: 1/1.2, 3: 1/2.4, 4: 2/4.7, 5: 8/9.5, 6: 28/19.0, 7: 43/38.0.

## Update, 12 December 2026 06:18 UTC

6.11·10^13 map steps (`summary.json` now holds this checkpoint): no stop, no hand-over; 272,394,132,745 wall chains,
largest start 3.73·10^13, at most 40 halvings, none from a power of two (0.63 expected among starts of 16 bits or
more; `expected_by_chance` 1.699). Near misses by deficit (bit length of the odd part of u, minus 1),
seen against expected: 1: 1/0.63, 2: 1/1.3, 3: 1/2.5, 4: 2/5.0, 5: 8/10.1, 6: 28/20.1, 7: 46/40.2. The closest call
is u = 3·2^40 at map step 12,047,395,136,012.

## Final, 14 December 2026 12:17 UTC

10^14 map steps, the 100-times target (`summary.json` now holds the final checkpoint): no stop, no hand-over;
439,053,959,140 wall chains, largest start 6.10·10^13, at most 40 halvings, none from a power of two (0.64 expected
among starts of 16 bits or more; `expected_by_chance` 1.709). Near misses by deficit, seen against expected: 1: 1/0.64,
2: 1/1.3, 3: 1/2.6, 4: 2/5.1, 5: 8/10.2, 6: 29/20.4, 7: 48/40.9. The closest call is still u = 3·2^40 at map step
12,047,395,136,012.
