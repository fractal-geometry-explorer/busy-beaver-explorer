# Base-4 wall counter 1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC--- : how births and mergers set K and the drift (9 Dec 2026)

Patch: merge-train/incoming/wc4-drift-events.patch (lean/Events.lean, py/drift_events.py, README section, claims).

- Rules (w y x z v, x = S1 run 0 dies, z = S3 run rz): birth K=3, D=4L-16r-6.  K(y,x)=3: (w,y') K-1 D-4, (y',z) K(x,z),
  D(y,x)+D(x,z)-6.  K=2 (X6, birth later): same, (y',z) K+1, +2.  K=0 (X5): z swallows y ([a+rz-1]S0), w +1 carry,
  birth; (w,y') K+rz, D+D(x,z)-2; (y',v) D(y,x)+D(z,v)-10.  K=1 (U,V): same without carry/birth; K+rz-1, D+D(x,z)-6;
  (y',v) -14.  Exception: X5 at the top with w=S3 (carry runs off the top).
- Deep exact scan (macro4 twin, 1500 s, to 1.49e90 steps): 20 dangerous triples (K=1, D(y,x)<0<D(x,z)), min D(x,z)
  74,718 at 1.6e14 steps; next 2.1e8.  Top forecast P=19 1.09e6 cycles: min 4.9e11.  Odds sum 12/D: 1.6e-4 (all at
  1e15, already excluded), 5.8e-8 rest; top 2.7e-11.
- Next ideas: prove the gap picture on the abstract model (event-driven model of deaths as local minima of death
  times), quantify how top runs grow at left-end events (decides whether the odds sum converges), extend Events.lean
  with the left-end events and the X5-runs-off-the-top case.
Scratch here: events.py, pairs.py, mtype*.py, mverify.py (rule fitting), danger.py, topdanger.py, outputs.

## A plain lower bound on gaps is not inductive (9 Dec, coordinator's suggestion)
cex.py: [0]S [2000]S0 [5]S3 [0]S1 [24]S3 [300]S3 [1203], every |Delta| >= 90, halts after 735 exact digit-model
sweeps: the S3 death adds -90 + 98 - 6 = 2 under a K=1 pair.  Observed minima in the real run (minabs.py, to ~1e60):
|Delta| 34 (K=2), 282 (K=3), 1726 (K=1, left end), 16890 (K=0).  Any invariant must constrain sums of consecutive
gaps (equivalently, pairwise differences of all death times), not single gaps.
