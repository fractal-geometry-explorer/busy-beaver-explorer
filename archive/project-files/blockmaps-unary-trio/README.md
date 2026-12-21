# blk: deep runs of the three "unary blocks used up together" maps (lead 31, 7 Dec 2026)

One low-priority longrun job runs the Lean-proved halts-iff maps of
1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB (GA, m0), 1RB1LA_1LC0RE_---0LD_1RE0LF_1RA1RE_1LA0LB (GA, m1) and
1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA (G, m2), time-sliced on one core under nice 19.

The step code is the repo's c/vsa.c and c/gs.c, unchanged in arithmetic; `./blk plain M N` prints the same
progress lines as those programs (checked identical at 1e7 and 1e8 for all three, and at 1e9 / 2e9). The numbers
here fit machine words (block lengths below 2^64, step counts in 128 bits plus a carry word), so GMP is not needed.

Near-miss log (histogram [bit length][deficit], deficit 0 = halt):
- m0, m1: when the left list is a lone block x against an empty block, the loop halves x+3 while x is odd and halts
  iff x+3 = 3*2^m. deficit = bitlen(odd part of x+3) - 2 (1 when the odd part is 1). Chain stages are not counted again.
- m2: when a pass reaches the right end with last block b, it halts iff b = 2^k - 1. deficit = bitlen(b) - trailing ones.
`summary.json` in the checkpoint holds the histograms and the closest call among numbers with at least 16 bits.
