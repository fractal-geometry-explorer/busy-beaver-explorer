# Lead 36: closed defect sets for the converting-region pair (5 December 2026)

- 1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB = twin of 1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD (base-4 countdown).
  Short counter tapes halt (Lean Perturbed.lean in its folder): no shape-only closed set. Question = the countdown (lead 19 family).
- 1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA = same table as 1RB---_0RC1RA_...; counter reading at B-right moments.
  Shape screen: A.txt (2400 random 20-token words, 2e7), B.txt (1200 4-token, 1e8), C.txt (800 real tapes scrambled, 5e7),
  D.txt (600 with 2.4/3.3/2.6 anywhere: 10 halts). No halt in A-C.
- Generic: rwlcps (LEN 2-14, K 3-12) UNKNOWN/LIMIT; bbtools.ctl K 8/12/16 no closure in 100 rounds; token k-gram
  sampled closure (kgram.py, passrun.c): K=3 leaks to a halt, K=5/7 still growing after 400x400 passes (kg*.log).
- Next (machine 89727): pass as token transducer with symbolic runs; left parts and carry arrivals; hand CTL via tools/lean/TM/CTL.lean.

## Hand-built closed language attempt (5 Dec, later)
`rctl.py MACHINE FL,FR,K Z O T [S0]`: CTL search (same semantics as tools/lean/TM/CTL.lean: each side a DFA read
from its far end toward the head, abstract configs (state, qL, qR)), states = (first F items exact, last K items,
partial item); items = (zero-run, one-run) capped at Z, O; repeats of period 1-2 folded with exact counts below T.
Optional start at step S0 of the real run (Lean would need Inv of that config + a native_decide run to it).
- No far-end memory (F=0), K=6..14, from blank: halting path in round 0; replay shows every leak is a spurious tape in
  the early transient (folded counts below 8, zero runs of 3+, one-runs of 17+).
- From step 1e6, K=8, Z=6, O=24, T=6: no halt in 9 rounds, but 33M configs and 500k left states, still growing.
- Far-end memory (F_L=3..10, F_R=2, K=3): no halt, but configs explode past 4M in round 5 (the exact left prefix
  takes 50-8,000 forms, suffixes 1,000+). Pair-RLE items: worse (explodes in round 1).
Reading: these abstractions never found a halt, but none closes at a size Lean could check. A closed set seems to need
the counter's structure explicitly (digits as symbols with the carry rule), not n-gram memory.

## Left-end moves (7 Dec)
`leftexp.py SEED N STEPS` (uses passloop.c, pass_rules.tokens): real left parts + short random counter bodies, so
carries reach the left part every few passes. 50 trials (2e7 / 5e7 steps): no halt, but 356 distinct left parts
and 403 moves, with ~40 group types (3.2, 5.3, 3.10, 6.4, 7.3, 2.8, ...) and left parts up to 45 tokens long.
The left part is not a finite set of forms: it is its own growing structure (e.g. 1.3 5.2 b 3.2 b 3.2 b 3.2 ...).
A closed set needs a second-level description of that structure first.

## Unit model and the overflow excursion (7 Dec, later)
Scripts here: units.py (unit model), uclose.py (abstract k-gram closure of the unit model), snap.c / front.c
(snapshots, front tracking), tokex2.py, frlines.py, frcheck2.py, frev.py.
- Unit model: fused groups read as unit, run -1, unit (3.5=[c,-1,w], 3.6=[h1,-1,a], 3.7=[c,-1,a], 2.6=[w,-1,a],
  2.7=[h0,-1,a]); h1+carry -> h0 (carry on), h0+carry -> h1 (stop); "c W-1 w"+carry -> "w W0 b" (carry on).
  22,601 of 22,618 passes to 3e9. Caveat: the decomposition is ambiguous ([c,-1,h0] and [h1,-1,a] both render 3.6),
  which is the "b W0 h1" exception at 14,634,759. A closed language should be stated on groups, not units.
- uclose.py K=3 (runs capped at 2, nondeterministic decrement): only error class is that same b W0 h1 aliasing.
- Every pass sweeps left until the carry stops, converting W=01011111 into Z (period 8, 00100101 in that phase)
  and the digits into markers; the return sweep restores them. Normal passes: not visible at B-right moments.
- Overflow (carry reaches 1.4 at 874,896,317): the whole tape is converted to Z on the way left (constant speed,
  1336 cells / 5000 steps). Then the counter restarts at the left with its end at the Z front: for 234M steps the
  head never reaches the right end (tape stays 47,247 cells) and the next B-right moment is 1,109,372,282.
- During the excursion the moments "B just right of the converted region" are B-right moments of a counter with
  end "w 1.0" whose last run grows by 1 every pass: frcheck2.py, 5,817 of 5,855 such passes follow the same pass
  rules. The 38 others are 7 marker absorptions (an old digit met by the front), each a fixed 4-5 pass sequence:
    X n w 1.0 -> w 5.2 -> w 6.5 -> 7.3 w -> 2.8 W1 w -> b W2 w   (5 times)
    X n w 1.0 -> X n+1 6.2 -> 7.5 -> 8.3 w -> 2.9 W1 w -> b W2 w (2 times)
    d 15 w 1.0 -> 6.2 3.2 -> 6.2 4.5 -> 5.3 w -> a W1 w          (first one)
  Each absorption adds one digit and one wall, so the rebuilt counter has blocks "w X Wm Y Wk".
So the machine is a counter of counters: an overflow re-runs the counter across the old tape, and each old digit
becomes a new digit. A closed language needs: normal tapes, the Z-converted suffix with markers, and the front.

## 8 Dec: k-gram K=5 continued (kgram2.py, kg5b.log)
300 more rounds of 400 machine passes from the saved set: 7,449 -> 12,724 windows, still ~15 new per round with no
sign of saturation, no halt. Token k-gram languages do not close; a closed set needs the counter-of-counters
structure (pass rules + excursion) written explicitly, and Lean proofs of the rules for all run lengths.
