# Deep runs of the three "unary blocks" halts-iff maps (lead 31, 7 December 2026)

Three BB(6) holdouts of group G10 are reduced in Lean (kernel-checked `halts_iff`) to explicit maps on lists of
block lengths:

| run | machine | map | halts iff |
|---|---|---|---|
| m0 | 1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB | GA (`c/vsa.c`, SIB 0) | the left list is used up; for a lone block x: x = 3·(2^m − 1) |
| m1 | 1RB1LA_1LC0RE_---0LD_1RE0LF_1RA1RE_1LA0LB | GA (`c/vsa.c`, SIB 1) | the same |
| m2 | 1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA | G (`c/gs.c`) | a pass reaches the right end with last block 2^k − 1 |

`blk.c` runs the step code of those two programs unchanged in its arithmetic, with growable lists, machine-word
block lengths (they stay below 2^40 here) and a 128-bit step counter plus a carry word. `./blk plain M N` prints the same
progress lines as `vsa`/`gs`; they were checked identical at 10^7, 10^8 and 10^9 applications for all three
(2·10^9 for m2). `./blk run T0 T1 T2` time-slices the three runs on one core with checkpoints (`m*.bin`,
`summary.json`, written atomically every 240 s, the longrun contract); a resume after SIGTERM gives the same
`summary.json` as an uninterrupted run. `./blk check` loads the checkpoint (in `$LR_CKPT`, or `./ck`) and prints
where each run stands.

## Result

No halt: 10^12 applications of GA for m0 and m1, 2·10^12 applications of G for m2. Step counts, tape sizes and the
near-miss histograms are in `summary.json`; the holdouts' READMEs and status.json files carry the numbers.

## Near misses

Each run logs a deficit (0 would be a halt) at every event where the halt is decided:

- m0, m1: when the left list is a lone block x against an empty block, the loop halves x + 3 while x is odd and
  halts iff x + 3 = 3·2^m. Deficit = bit length of the odd part of x + 3, minus 2 (1 when the odd part is 1).
  The later stages of one chain are not counted again.
- m2: when a pass reaches the right end with last block b, it halts iff b = 2^k − 1. Deficit = bit length of b
  minus its trailing ones.

`summary.json` holds the histogram [bit length, deficit, count] and the closest call among numbers of 16 bits or
more. `analyse.py summary.json` compares the histograms with a model in which the number at each event is a uniform
random number of its bit length L (P(halt) = 2^(1−L) per event; the deficit probabilities are in the script). For
numbers of 16 bits or more the observed near misses match the model, so the runs show no sign of a structure that
excludes a halt; the model gives about 0.009 (m0, m1) and 0.025 (m2) expected halts per doubling of the tape.

## Reproduce

```sh
gcc -O2 -o blk tools/deep-hunts/unary-blocks/blk.c
./blk plain 0 1e9          # m0 to 10^9 applications, same output as c/vsa.c
./blk run 1e12 1e12 2e12   # the full job, several hours on one core; resumable (checkpoint in ./ck)
python3 tools/deep-hunts/unary-blocks/analyse.py ck/summary.json
```

## 100-times hunt (9 December 2026)

Three longrun jobs (`<machine>-blockhalving-100x`, one core each) resume this job's final checkpoint, each raising one
machine's target (10^14, 10^14, 2·10^14) and leaving the other two at their 7 December targets. `summary-1e13.json`
holds the three runs at the first stage (m0 1.02·10^13, m1 1.01·10^13, m2 1.31·10^13 applications): no halt, and the
near misses still match the random model (`analyse.py summary-1e13.json`). m2's closest call is new: last block
2^40 + 2^39 − 1 at application 4,395,849,846,891, a deficit of 2, the smallest possible without a halt.

## Second stage (12 December 2026)

`summary-5e13.json` holds the three runs at the 06:18 UTC checkpoint of 12 December: m0 5.01·10^13, m1 5.02·10^13,
m2 6.21·10^13 applications. No halt; the random model expects 0.30, 0.30 and 0.88 halts among numbers of 16 bits or
more, and the near misses still match it (`analyse.py summary-5e13.json`). No new closest call in any of the three.

## Final stage (15 December 2026)

`summary-1e14.json` holds m0 and m1 at their 10^14 targets (jobs finished 19:58 and 19:28 UTC on 15 December) and m2 at
1.24·10^14 applications (19:58 UTC checkpoint; its job continues toward 2·10^14). No halt; the random model expects 0.31,
0.31 and 0.90 halts among numbers of 16 bits or more, and the near misses still match it (`analyse.py summary-1e14.json`).
No new closest call in any of the three.

## m2 finished (20 December 2026)

`summary-2e14.json` is the final checkpoint of m2's job (done 07:50 UTC on 20 December): 2·10^14 applications, no halt,
0.92 halts expected among numbers of 16 bits or more, near misses unchanged since 1.24·10^14 (`analyse.py summary-2e14.json`;
its m0 and m1 entries are the untouched 10^12 starting states). With this all three 100-times hunts are done.

Machine steps are `steps_hi`·2^128 + `machine_steps`: the 128-bit counter overflows past 3.4·10^38. The 15 December
write-up quoted `machine_steps` alone; the true counts at that stage were 9.98·10^38 (m0, m1) and 4.34·10^38 (m2), and
m2 ends at 1.81·10^39.

