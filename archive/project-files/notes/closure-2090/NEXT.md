# 1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB: where the level-model work stands (7 Dec 2026)

Patch queued: merge-train/incoming/epochmap-2090.patch (5 commits on main 64803e13): margins.py, topgap.py,
subrun.py (exact cut rule), refillcalc.py (exact in 9/13 epochs), levelmodel.py (recursive model).

Decoded semantics (from unit traces, e.g. `python3 /tmp/utr2.py 7566000 8870000 9`):
- A frame is `[0|1] (11)^j 0 0 1 (10)^a 0 0 (10)^b`; the leaf is the rightmost frame; fuel to its right.
- Leaf round on a gap: j+1, a-1, b+3, 6 zeros used. On a block: b+1, 2 ones used.
- Gap end with 6 zeros left -> the leaf goes on into the block (eats); 8 or 10 -> the block becomes a child unit.
- Leaf with a = 0 dies: its (11)^j becomes a gap of j-1 pairs of zeros, its (10)^b a block of b pairs of ones
  (separated by `11001`), and the parent frame takes a half step (a-1, b+1) and becomes the leaf, running on the new
  gap. (Seen: leaf (357,0,572) dies; parent (39,4,111) -> (40,3,113) runs in gap of 356 pairs.)

Next: fparse.py parses frames at jump checkpoints (fstest.py prints them). Build a frame-stack simulator with these
operations (exact constants from transitions between jump checkpoints), compare with msim at epoch starts, then
replace levelmodel.py's guessed post-eat rule with it.

## 7 Dec, later
- fp.py: `python3 fp.py STEPS FROM` (run from the machine's py/ dir, with fparse.py on the path) prints the frame stack
  (j, a, b) before and after every jump. A fresh unit is (1, a, 0); a blank or gap jump of k rounds gives
  (j+k, a-k, b+3k), a ones jump (j+k, a-k, b+k). Parents show b = 0 because their child sits where their right run is.
- Plan: a frame-stack simulator driven by these jumps plus the between-jump operations (death, half step, spawn,
  gap end aligned/misaligned), checked event by event against fp.py output, starting at step 19000.

## 7 Dec, 03:10 UTC
- The level model's pending leaves ARE the frames of the stack: level 1 = the frame under the top countdown, level 2
  the one under it, ... Exact map (checked on 10 epochs): pending (o, a, b, s) <-> frame (j, a_f, b_f) with
  a = a_f - 4, b = b_f + 4 if o = 6, and a = a_f - 1, b = b_f + 2 if o = 4; s = j + a_f - 1.
  (o alternates with the separator after the frame: 01011001 -> 6, 111001 -> 4.)
- initmodel.py: start the model from the parsed frames (epframes.py, 2e18 steps) and predict the next epoch:
  A' always right; next level-1 frame exact in 4 of 8, off by 1 in a in 2, wrong in 2; level 2 wrong. Cause: fparse
  only finds the top two frames, so levels 3+ start empty. Next: parse all frames (separators between frames vary:
  `1`, `010`, `111001`, `01011001`, motif copies), feed every level, then fix the post-eat rule.

## 7 Dec, 03:20 UTC: the top of the tape at A = 88009253 (eptail.py 3e17 88009253 140)
    ... (10)^675 00 (10)^510 111001 (10)^3775 0 (11)^7856 001 (10)^9166 00 (10)^23562 111001 (10)^45379 011001
    (10)^72603 0 (11)^11862 001 (10)^270524 00 (10)^35580 1 (11)^812156 001 (10)^308649 00 (10)^2436465 01011001
    (10)^5000025 0 (11)^3344185 001 (10)^17493082 00 (10)^10032552 01011001 (10)^88009253 001
Reading: frames `[0|1] (11)^j 0 0 1 (10)^a [0 0 (10)^b]`; some have no right run (b absent: their child follows
right after a single 0), e.g. (1, 45379), (1, 72603), (1, 5000025). fparse.py's regex misses those, so it only
finds two levels. Next: a proper left-to-right frame grammar (marker bit, j, a, optional b), giving the full stack;
then map stack depth to the level model's levels (frames with b present = pending leaves; frames without = parents
counting their child's deaths) and rerun initmodel.py with all levels.

## 7 Dec, 03:15 UTC: full stacks
- fgram.py parses the whole left tape into frames (sep, j, a, b or None). epstack.py prints the stack at every epoch
  start, e.g. A = 264027761:
  ... [1](172,675,510) [1](1,3775,-) [0](7856,9166,23562) [1](1,45379,-) [0](1,72603,-) [0](11862,270524,35580)
  [1](812156,308649,2436465) [010](2782792,5543117,8348370) [1](11843340,50668453,35530014) [1](1,264027761,0)
  Frames with b = None are parents without a right run (child follows at once). From A = 88009253 to 264027761 the
  parent (1, 5000025, -) and its child (3344185, ...) were replaced by (2782792, 5543117, 8348370), a unit of size
  8325909 = canonical leaf 8325908 + 1 (a level-2 leaf left owing rounds), and (11843340, 50668453, 35530014).
- stk.py prints the stack top at every jump in a stretch. Small frames of the motif (values < 10, written out as
  literals) still parse ambiguously; the large frames parse cleanly.
- Next: transitions between jump points at stack level (deaths = stack shrinks, spawns = grows), exact constants,
  then a stack simulator compared with these stacks at epoch starts.

## 7 Dec, 03:25 UTC
- deaths.py: when the top large frame dies, the frame below continues; to 1e12 steps only 20 such cases among large
  frames, e.g. (39,4,111) under a dead (357,0,572) -> (43,0,122) after its own 4 rounds (j+4, a-4, b+11 = 3*4 - 1:
  the half step and the glue round at the gap start shift b by small constants). Most deaths happen among the small
  motif frames, which the parser does not read reliably yet. Next: make the motif frames parse (values < 4 are
  written out as literals: parse on the cell string near the head), then tabulate deaths/spawns with exact constants.

## 7 Dec, 09:00 UTC
- initmodel2.py: starting the model from all large complete frames (as levels 1..4) does not help: level 1 stays
  right or off by one, levels 2-3 come out wrong. The old frames below are copies left behind, not pending leaves,
  so "level = depth on the tape" is wrong below level 1. The real stack semantics (which frame is whose parent,
  deaths, half steps, spawns, with the motif frames) have to be decoded from the run first.

## 7 Dec, 09:15 UTC: frame lifetimes by tape position (life.py 0 2e9 -> /tmp/life.pkl)
Frames tracked by the start cell of their (11)^j run (fixed for life). One epoch cycle, A = 75 -> 225:
    t13 23882  E  100:(1,8,-) 132:(1,9,-) 156:(1,13,-) 188:(76,0,225)        <- top countdown done, parent (1,13)
    t14 105735 A  ...156:(2,11,-)                                             <- after the erase: parent steps
    t15 105927 A  ...156:(3,9,0) 192:(6,0,15)                                  <- parent with a child of the sub-run
    t16 106855 A  ...156:(4,7,0) 196:(1,4,-) 210:(15,0,-)
    t19 111515 E  ...156:(4,7,0) 196:(3,0,0) 214:(6,0,11)
    t20 114014 E  100:(1,8,-) 132:(1,9,-) 156:(4,7,-) 200:(1,8,-) 232:(1,9,-) 256:(1,43,-) 348:(226,0,675)
So each epoch: the parent (1,c) counts down while the sub-run in the gap runs under it, is frozen (here at 7 left),
and a NEW copy of the motif (1,8,-)(1,9,-)(1,c') is written above it, with the new parent c' (13 -> 43 -> ...),
then the next top countdown. This is the "copy of the motif" of README's Next steps. Frames are never revisited
once frozen. Next: the rule for c' and for where the parent freezes, from life.pkl over many epochs (run life.py to
1e15 for more), then the stack simulator = (parent c, sub-run in gap by the cut rule, motif copy).

## 7 Dec, 09:30 UTC: the live chain
- life.py to 1e15 (4 s) + per-epoch summary: up to A = 13413 the frame under the top countdown is a motif parent
  (1, c, -) that counts down and freezes (13 -> 7 left, 43 -> 37, 236 -> 230, 4064 -> 4058); from A = 40241 on it is
  a complete frame (the level-1 pending), which finishes: (j, a, b) -> (j + a, 0, b + 3a + 2).
- The model's levels = the LIVE CHAIN: complete frames read downward from the top until the first parent frame
  (b = None). Deeper complete frames are frozen copies. (Checked: level 2 = the frame below a1, level 3 empty when a
  parent follows, as in the run.)
- o per level from the separator of the frame above: ends in '1' -> o = 4, ends in '0' -> o = 6 (initmodel4.py).
- initmodel4.py: started from the live chain, the model predicts the next live chain: level 1 exact or off by one in
  a in all 8 epochs, level 2 exact in 4 of 5, level 3+ partly ((3766,41,11295) exact at A = 3259601). Remaining:
  the +-1 in a (pending round accounting near the gap start), and the deeper levels (and the motif parents).

## 7 Dec, 09:20 UTC: off-by-one hunt
- o for level 1 from the top's separator is always right ('010' -> 6, '1' -> 4; checked 10 epochs).
- A = 9778805: the level-1 error comes from d1 (the eat amount one level down), not from level 1 itself. Run vs model
  in that refill: run level 3 starts with a pending (25964, 75311) [frame (25105,25965,75309), third in the chain]
  in fuel 616714, while the model's death gap for the level-2 frame (221982,86377,665943) is 2(j+a) - 6 = 616712.
  Other death gaps fit 2(j+a) - 6 (level 1 at A = 120725: 68472; level 2 at 362177: 34038; at 3259601: 205572 +
  o). So either the frame parse of (221982,86377,665943) is off by one or the death gap depends on something else
  (the frame's own separator?). Next: collect (frame, death-gap) pairs over all epochs with the live chain, fit the
  rule, then re-run initmodel4.py with the full chain.

## 2026-12-07 (later): level model EXACT
- Fixes found by tracing every jump (traceall.py, 20 s to 1.34e17): death gap = 2s+2 (not 2s-4); fresh unit starts
  6 zeros in; pending starts o in; eaten (z=6) leaf finishes on parent's block and dies immediately (its death gap
  filled at L+1), level L left empty; fresh fill at L drops pendings deeper than L; top: same eat rule, no level shift.
- From A=1783 with EMPTY levels the model reproduces all 3,988 gap jumps (k>=0) to start of epoch 264027761.
- Block of an eat = 2B+3 ones, B = parent's last right run (b+3a); eaten leaf's own death: B = b''+owed-4; top B=3A.
- Prediction (levelmodel.py 200, ~15 min, output levelmodel-230.txt): no halt / no block runs out to A~1e97, but
  top deficits at epochs 40 (A=18120324940865515881845), 42, 97-99, 103-105, 107, 111, 150, 179, 194.
  Largest eaten block share 0.80 (epoch 42, level 2).
- Patch: merge-train/incoming/levelmodel-2090.patch (2 commits on main b9fd5029). Old branch kept as
  backup-r0xpw5-before-rebuild locally.
- Next: rule for a block running out (README: happened once at step 7.3e6, leaf goes on into tape beyond) so the
  model can't stop on it; track worst share further; then prove the model rules from glue rules + jumps.

## 2026-12-08 check-in
- 230 epochs done (A~4.6e106 at ep 220): no halt, 15 deficit epochs, worst share 0.79997 (ep 42, level 2).
- Eats with share > 0.51 in first 120 epochs: only two, both level 2, in deficit epochs (ep 42: 0.800, ep 97: 0.768).
  All others <= 0.509 (a recurring family at 0.509). So the danger is level-2 eats just after a top eat.
  Next: derive owed/B at level 2 after a top eat as a function of the top leaf's numbers; bound it < 1.

## 2026-12-08 (2): where the 0.80 comes from
- Top eats (epochs 1,40,42,97-99,103-105,107): top share owed/3A <= 0.31. The high-share eats are at level 2 in the
  SAME epoch as a top eat: the eaten top leaf (o,a1,b1,s1) dies, its death gap 2s1+2 is filled at level 2 with block
  B = b1 + a1 - 4 (~0.87A at ep 42), and the level-2 leaf there eats owing ~0.70A -> share 0.80 (ep 42), 0.77 (ep 97).
- To bound: the level-2 leaf's owed vs b1 + a1 after a top eat. Needs the level-2 pending at that moment in terms of
  the top numbers. State: open; the model and its exact check are queued (levelmodel-2090.patch).
