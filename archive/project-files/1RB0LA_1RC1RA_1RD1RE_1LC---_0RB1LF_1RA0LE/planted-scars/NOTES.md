# 16. Planted scars: the race is not structural (14 December 2026, brainstorm-50-dec14 item 19)

Thread "Prove closure for the irregular tokens". Goal: turn the life-cycle table (`../lifecycle/NOTES.md`, README
"The charge life cycle") into a closure proof of the parity law. Outcome: **no proof, and evidence that none of
this kind exists.** Scars planted at real defect events reach Danger about 1% of the time, and the planted
configurations then halt on the real Turing machine. So "no charge reaches a scar before it closes" is not a
consequence of the local token structure: it holds in the run so far because real scars are rare.

## Files
- ngsk.py: n-gram closure over charge skeletons (sides as near->far item tuples: generic runs G1/G+, explicit charged
  tokens and lone 1s, blank end; n-grams of W+1 items). Runs `8 2`, `4 2`, `8 3` (seeds: 2,000 real macro points):
  no Danger, odd gap or halt in 4 to 11 rounds, but the R n-grams keep growing (1.8k to 24k) and Python is too slow
  to reach a fixpoint. Not expected to close: G+ lets a charge walk through a generic stretch to a scar in any number
  of steps, which is exactly what the planted runs below show can happen.
- inj.py: plant a scar (1, z) in place of a random generic chain of a real configuration (300 samples, 2e6 macro
  steps): 14 reach Danger.
- inj2.py (log inj2.log): plant at every real S-at-defect event in 2e8 macro steps (Python): 317 events, 7 Danger.
- plant.c: the token machine in C (the arithmetic rules of README "The charge life cycle", TM step costs included;
  reproduces the scar births at TM steps 137,524 / 72,148,456 / 5,052,416,949 of the 2e10 run) with planting:
  at each S at a defect (k >= 2, 0) followed by a chain (k2 >= 3, z2 finite) copy the configuration, set k2 = 2,
  follow until the scar closes or Danger. `./plant 1.3e11 2e8 d3.txt` -> plant_1.3e11_f2e8.log (about 25 min).
- dump2tape.py / planted_tapes.txt: planted configurations (the P lines of the dump) as tapes; tmfrom.c runs the
  real machine from a tape in state C at the head.

## Results
1. The real token run to 1.3e11 macro steps = **2,014,990,151,678 TM steps**: no Danger, no halt. Real scar births
   only at TM steps 137,524 (gap 10), 72,148,456 (gap 2) and 5,052,416,949 (gap 2); **none from 5.1e9 to 2.0e12**.
   (Token rules, not a tape simulation; the rules were checked against the tape to 3e8 steps.)
2. 1,043 real defect events (defect followed by a chain k2 >= 3 with a finite gap). Planting k2 = 2 makes the
   defect annihilate there and leave a scar (1, z2), as a real birth does. Outcomes: 1,014 scars closed,
   **11 reached Danger**, 18 still open after 2e8 macro steps. Danger rate per planted birth about 1%
   (2 of 1,011 when the neighbourhood carries no other charge: defect k odd, c = 1 mod 4, z2 = 2 mod 4;
   9 of 32 otherwise, mostly with an even defect chain k, i.e. a third charge next to the birth).
3. **10 of the 11 planted configurations halt on the real Turing machine** (tmfrom, 20e9 step limit), after
   2,444 to 1,191,114,144 steps. The 11th (event at macro step 1,665,267) planted a k2 = 2 chain with gap 0
   (`1 1 1` shape, not Danger proper) and does not halt in 2e10 steps.
   Each planted configuration is the real configuration at that macro point with one alternation `1 (0 1)^(k2-1)`
   right of the head shortened to `1 0 1` (k2 - 2 copies of `0 1` deleted). Planted TM steps 137,272 to
   186,284,397,328; real configurations up to 3e8 steps are the tape-checked ones.
4. Danger is reached quickly when a third charge sits next to the birth (13 to 5,181 macro steps), and late when
   a charge has to travel to a long-lived scar (41,623 to 33,971,805 macro steps).

## What this means
- A closed set (CTL, n-gram, skeleton closure) proves non-halting only if it contains every reachable
  configuration and no halting one. Here, real reachable configurations and halting ones differ by deleting a few
  `0 1` pairs in one alternation, at the moment a defect passes. Any proof must carry where every charge is relative
  to every scar, i.e. essentially the whole history of the left end, not a local or regular summary.
- The parity law holds because scar births are rare and getting rarer (3 by 5.1e9 steps, none in the next factor
  400) and each carries a hazard of about 1% (planted estimate; the real births had gaps 10, 2, 2 and all closed).
  Target `receding` (near misses thin out), route still "proof" in principle, but no proof is in sight.
- If scar births kept coming at a log t rate with a constant 1% hazard the machine would halt with probability 1 at
  an astronomically late time; if births stop (the gap since 5.1e9 suggests they thin out faster), it never halts.
  Neither is decided here.

## Next (not started)
- Real scar births are correlated with charge clusters (two of the three came 14 and 22 macro steps after a defect with an even chain k,
  the third 5,182 macro steps after one). Measure the hazard on births that look like real ones (planted at real even-chain
  annihilations: 12 events, 0 Danger, too few).
- Longer token run (C, 1e12+ macro steps, longrun tool) to see whether scar births continue at all.
