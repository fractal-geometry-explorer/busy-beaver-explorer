# Counting engine (thread "Work out the long-P2 counter engine", brainstorm-20-dec08 item 3), 8 Dec

Patch: merge-train/incoming/122751-counting-engine.patch (lean/Engine.lean `counting`, settle/sig/lp2full C tools,
results, README section "The counting engine").

## Facts
- Counting phase = chain | 1 | engine e0e1e2 (010->110->000->100, C on e0) | right counter (T digits 010=0,110=1,100=2;
  X=1010 x2; end '1' -> 010 1). Each cycle: 3 Q2 calls into '1'+chain (= 3 Q0 calls into chain), 1 C-call right.
- Right protocol: C-call returns A or D (ignored by callers). Lean RCall/RQ.
- 2354 overflow tapes = py/preov.py on far2 gen 48 state.pkl (copy at /tmp/w/state.pkl gone after restart; regenerate).
- settle: 2313/2354 reach counting shape (C grammar = unit grammar) median 12k steps; all 731 P2 (286 long) before.
- 41 unsettled: 38 = 'P 1' leftover (nearest-first 1011 [1] 0001..): r_p1 in Lean; 1 extra 1 in a d2 stretch; 2 WF-only.
- At 286 long P2: chainShape, room 1.000000, carry depth <= 33 regions, min calls to left end 1,472,895.
- Engine B detection: busiest C cell; settle's own B can be off by 2 if grammar not strict (fixed: lparse from state D0 only).

## Transient (what is left)
- li=1000 (8.04e591): overflow call returns F at the engine (LCF8169), then RAD1 (A-call right), then normal cycles;
  long P2 inside a later right call (RBA6) at +6.
- li=1038 (3.39e613): front of misaligned right cells ('011' words) at +13 (26k), +33 (30k), +57 (60k); long P2 at
  +57 (131,744 steps); settled 231,099. X blocks appear behind the front.
- Engine moves 0..17 cells right per overflow (12 consecutive overflows).
- TODO: classify the left-end return (E vs F vs B) per overflow with the TRUE pre-overflow engine (busiest C over the
  previous counting phase may differ by 2 from the post-overflow engine); write front rules for the right counter
  (misaligned words under C-calls), show the front ends, long P2s there have chain just reset.

## Transient vs chain capacity (later on 8 Dec; in README, patch refreshed)
- nT (right digits at settle) ~ 1.24*k at overflow k. For k>=100 transient dt <= 9.4*nT^2 (worst k=327: 1,512,412, nT=403).
- calls-to-left-end after reset >= 10^(0.57 k). At the 286 long P2s, dt/calls <= 8.1e-4 (k=7). So the open lemma is just:
  transient returns to `counting` shape within poly(tape length) steps.
- Right-word rules found with /tmp/w/py/rcall.py (copy in scratch/): A- or D-call into 010 passes C-call(s) right, unchanged,
  answers D; into 110 -> 010 D (stop); into 100 -> 000 D. C into 000 -> 100 A, so 000 is a second spelling of digit 1.
  011 under A/D -> 010 with an F-call right (F reading 1 halts!), so the front must never hand an F-call to a 1.
- Tracers: scratch/trans2.py (calls into right side, tokenised), scratch/trans3.py (raw tape at given steps after overflow).
