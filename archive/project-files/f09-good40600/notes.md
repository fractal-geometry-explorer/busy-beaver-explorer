# Good40600 (first run of 1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1RE--- never below 4 cells): working notes

Thread "Prove F09 four-cell run condition", started 16 Nov 2026. Everything below is in the table of
1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC--- started in state D (the run of 1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1RE---,
mirrored), so Bad = head on the leftmost 1 in state A or B. r0 = first run (from the leftmost 1), r1 = second, ...
Scripts are in this folder (copies from the scratchpad); none of this is in the repository yet.

## Searches that found nothing (each a certificate-style search: a closed set excluding Bad, halts allowed)
- satgood.py: tools/py/satctl.py with the halting clauses removed and Bad forbidden. Cell DFAs 4x4 .. 12x12 (dd), all
  UNSAT (12x12 in 108 s).
- runsat.py: run-level DFAs (cell states = run-level state x length class (exact < T, mod 4 above) x last bit; only the
  run-level transition is unknown). n = 1..6 per side, T = 4, 8, 12: all UNSAT (6x6 T=8 in 28 min).
- runbad.py / anch.py: py/closure/runcps.py with Bad as target (halts allowed); anch.py adds f runs anchored at the
  far end of each side (two-ended windows) and can start from a late concrete configuration. K = 1, 2 windows reach
  Bad through spurious paths; K = 2 with anchors hits 3-12M configurations or reaches Bad. The spurious paths all
  pass through a prefix "r0, r1 = 1..3, long x1" (see below), created when the window forgets the long r1 behind a
  swept r0.

## Robustness (trusted Python, rsim.py)
- mintest_good.py: every distinct trip start of the first 1e9 steps (D start) with every run >= T cut to the least
  length >= T of its residue: T = 4: 0 of 5,070 reach Bad (24 halt), T = 6: 0 of 7,119, T = 8: 0 of 9,155 (30,000 moves).
- randtest_good.py: random lengths of the same residue (T + 4j, j < 10 or 15), 3,000 tapes each at T = 4, 8, 12:
  0 Bad, 0 halts (100,000 moves).
- itermin.py: 200 walks of 300 trips each, re-cutting every long run after every trip: T = 4, 8, 12: 0 Bad
  (T = 4: 87 walks halt). So Good is far more robust than non-halting: lengths >= 4 seem irrelevant to it.

## Deterministic left end (det.py, det2.py)
- If the run right of a stretch is long (>= 5), the head can only come back across it in phase (B on 0 / C on 1),
  so everything left of it evolves deterministically per return; the tail only chooses when (and whether) to return
  and can erode that long run from its right end.
- r0 with r1 long: a fixed 3-return cycle, r0 after each return: +7, -1, +2 (net +8 per 3), never Bad for r0 >= 2.
- Prefix (r0, a, 1) before a long run (the end of a transfer of r1): safe for every a = 1..7 and r0 = 8..23; merges
  into a long r1.
- Prefix (r0, a) before a long run with a = 1, 2, 3: NOT safe. a = 1, r0 even: Bad after r0/2 returns; a = 2: Bad
  (r0 even) or halt (r0 odd); a = 3, r0 odd: halt. a >= 4: safe.
- Samples of the real run at rest (head far right, 1e9 steps): the first short runs after r0 are (L, 1, L) [transfer of
  r1 in progress], (L, L, L), (5, 1, L), (3, 1, L), (L, L, 3), (L, L, 4); never (a <= 3, L).
- Between long runs there is almost always at most one short run (block statistics, 1e9 steps).

## Where this leaves the proof
Good fails only if, at some return, the prefix before the first long run is one of the unsafe ones, i.e. r1 is
1..3 cells with a long run right after it (or another prefix not yet classified). r1 shrinks only when it is eroded from its
right end, which needs x1 short; with y1 long that is again deterministic (shuttles, 2 cells per return), ending in
the safe prefix (r0, a, 1). So the proof needs: whenever r1 is eroded to <= 3 cells, x1 is 1 cell and y1 is long.
That is a statement about the tail (when and how x1 becomes short), i.e. the transfer theory of the README of 32883.

## Later the same day: tails and games
- restpref.c (cell simulator, 3e9 steps): at every return of the head across the first long run (>= 8) after r0, the
  runs between r0 and it are (), (1, 1) or (3, 1); r0 is always long. So in the real run the prefix is always safe.
- splice.py: keep the first m = 2 or 4 runs of a real trip start and replace the rest by (a) the tail of another
  trip, (b) a shuffle of its own runs, (c) random runs from {1..12, 20, 33, 50}: 1,000 tapes each, 100,000 moves:
  0 Bad in every case (11 to 165 halt). Random tails do not drain the first run; only adversarial ones do.
- game2.py / game3.py / game4.py: the left part up to the k-th long run is deterministic; let an adversary control
  everything beyond the k-th long run (it may erode that run at any time and put any short runs behind it).
  k = 1: Bad at once (the adversary makes r1 short). k = 2, long runs as their residue mod 4 (least or large
  representative): Bad. The adversary erodes x1 to 1 cell at will, so the second run is moved (transferred)
  again and again, and each transfer end costs r0 a cell before r0 can grow back.
  The same holds with a separate threshold (guards >= 8, residues kept from 16) and with blocks restricted to
  (), (s), (a, 1). So no argument that forgets the lengths of long runs and lets the tail beyond some fixed
  depth be arbitrary can work: the proof must bound how often the second run can be transferred compared with
  how often the head sweeps the left end (r0 gains 8 per 3 sweeps; in the real run there are thousands of sweeps
  between two transfers of r1, because x1 loses only 4 cells per cycle of digit 1 unless y1 is short, and so on).

## Conclusion so far
Good40600 needs a quantitative, multi-level statement about the counter: how fast x1 can be eroded (which needs
the same for y1, x2, ...). That is the transfer theory of the README of 32883, the same thing the halting question
needs. No shortcut through regular invariants, residues, or bounded-depth adversaries was found.

## 16 Nov, afternoon: 10^30 check and the top of the counter past 10^12

- `bb6-1RB1RF_1LC0LB/py/good.py` (merged, PR #267): no Bad in the first 1.0e30 steps of the accelerated run
  (3.8e14 trips, 28,911 concrete trips, 1,632 cycle jumps, none moving a count near the right end; 54 min). Log: good1e30.log.
- classify.py runs accel.py and puts each concrete trip through the theorems that top.py check uses (families of
  TopFam.lean, wall trips of Rework.lean, shapes of Top.lean). Token lists after a bulk step must be re-read with
  counter.blocks first (bulk writes seps `1 0` with an empty block between them, which is the same tape).
  To 8.7e17 steps: proved 2216, family 642, wall 92, counter 979, trips with a cycle jump 255 (not classified),
  **unlisted 16** (correct by symbolic run, shape not in top_shapes.txt). The first unlisted one is at 1.6e12, just
  past the 10^12 the README covers. About 12 distinct new shapes, some a growing list
  (`10 (1010)^x0 10 0 (1010)^x1 10 10 0 ...` with 2, 4, 6 repeats: a new family), some with a wall length left
  concrete (900, 334, 4606: the generaliser does not make it a variable). Log: classify18.log.
- Structure seen in the top trips (tops16 in the scratch run): after a wall forms, the top part replays the blank
  run exactly, same block lengths, with the wall as the last W of the inner run (shrinking instead of growing).
  Non-last levels keep g + W fixed. The wall sizes (258, 1752, 10766, 43798, 263748, ..., 68902038, 137804272) are not
  a simple sequence.
- Conclusion: the set of trip theorems is not yet closed (new shapes keep appearing past 10^12), so a closed set of
  token lists is not in reach with the present theory. The next concrete step is to add the new shapes and family
  to Top.lean / TopFam.lean and extend `top.py check` coverage to about 10^18.
