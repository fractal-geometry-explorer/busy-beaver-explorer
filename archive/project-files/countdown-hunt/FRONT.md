# FRONT: closed form for the front of 1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB--- (started 23 Nov 2026)

Goal: reach the A phase in round 16,359,800,336,602,988 exactly, from postA (round 16,952,683,091, 135,663 groups).

## Log
- 00:52 read README, model.py, skip.py, cycle.py, rightpart.py, aphase.py.
- (00:58) FINDING: postA.pkl (round 16,952,683,091) has n0 = 1 mod 3, d1 = 2: n0 + d1 = 0 != 1 (charge.n0rel False).
  One exact round (aphase.py run) -> round 16,952,683,092: charged pairs [(135664 from right, residue 2), (201, residue 1)].
  So the A phase of round 16,952,683,091 DID make a new charge (residue 2) at the front; README 23 Nov "no new charge" is
  wrong (it checked charges(G) before the round end that creates the pair). Charged block lifetime ~2^75.5 rounds, right
  neighbour ~2^71.6.
- cycle.py from postA got OOM-killed (likely ecount(lam, K) with large lam and K up to 2^40: lam**j).
- Profile at preA: lifetimes l = n/3^q: idx0 ~1, idx1 ~2^-56285, idx2.. ~2^18..2^40; base-3 digits of sizes look random.
- (01:05) Perturbation test (skip.py, round 1e5, m=325): +3^(j+1) on group 4 or group 0 with j down to 20 trits below
  the top: no change in the (round, #groups) sequence over 400k rounds; a 2^-268 relative perturbation grew only to
  2^-245 over 1.6M rounds (steps of x9). So the dynamics read the low digits only very slowly.
- Lifetime model (l = n / 3^q, the round as time t in [0,1)), derived and seen in traces at round 1e6:
  every group loses 1 per round, the front block (n0) gains 1; when group j hits 0 at time t it is removed with
  its right neighbour, l_(j-1) <- 9 l_(j-1) + l_(j+1), and every l_i left of j-1 (front block too) <- 9 l_i.
  At the round end the front block becomes the newborn group (l = 1 + 8t after one death at t) and restarts at 0.
  Ignores O(3^-q) terms. 2-cycle [1,0,X,Y] -> [1,X+8,Y-1] -> [1,0,X+7,Y-2] falls out.
- Mid deaths (not the 2-cycle) at R=1e6: ~157 per 200k rounds, mostly at front index 2..20. Extrapolated count to
  1.6e16 rounds ~1e10 (rate ~R^-0.31). Young front at 1.6e16 ~1.3e8 groups of ~1e8 trits: an explicit exact state
  there is ~1e16 bits, so an exact run in the present representation is impossible; needs the l-model.
- (01:15) The 2-cycle hides a geometric term: the aged newborn (idx 1) has exact size c, the next newborn has excess
  c' = 8c + 8 over 3^q (checked at round 2e4: 287609416 -> 2300875336 -> ...), so the idx-1 lifetime grows x8 per
  cycle from a seed ~3^-m and becomes O(1) after ~0.53 m cycles unless a mid death comes first.
  Synthetic single-death rounds: newborn = 3^(m-2) + 8*3^(j-1)*s + 7*3^(j-1) + 1 for group j (front index from 1
  after the newborn... j = index) of size s, independent of m (rightpart.exact_round on m = 8, 9, 10).
- (01:30) lm2.py (scratch, fixed point 2^-P, with seeds) = exact model: 20,000 rounds from round 2e4 and 50,000 rounds
  from round 1e6, all l within 2^-56 / 2^-187 of skip.py, same group counts. So the l-model IS the front's closed form.
- Event rate (float model from preA's front, 1e9 rounds): with the tiny chain the list grows like the real one
  (135.7k -> 139.4k, sqrt law). A chain blow-up about every 1.25 m rounds; ~17 other deaths per blow-up.
  To 1.6e16: ~2e8 blow-ups, ~4e9 events -> needs C.
- Right-end events (rightpart from round 16,952,683,092; X = old charged block, 201 groups): removals at rounds
  22942956308407 (q=10, t=5689/59049), 61099052331890 (q=3, 16/27), 61236386801232 (q=1, 1/3),
  1255967991009204 (q=4, 46/81), 3642120303309682 (q=1, 1/3); A round starts 16359800336602987 (E A F D).
  Each removal of 2 groups = x9 for every lifetime left of it.
- Old groups just left of X have l = 2^44..2^47 at postA: they die before the A phase -> include as active nodes.
- (01:55) c/front.c (C, 256-bit fixed point, chain exact, cycle skips, frozen runs) vs skip.py: from round 21,800
  20,000 round starts, 0 mismatches (worst rel. error 1e-10); from round 20,000 it drifts past 1e-6 after 23,173.
  Exact charge check: rounds 16,952,683,093..095 (aphase.py): the residue-2 charge stays on the block holding the old
  front block (it is merged into the newborn every second round): charges [(135664,2),(201,1)].
- (02:15) KEY NEGATIVE RESULT: the exact model is sensitive to low digits. chaos3.py: add random multiples of 3 of
  relative size 2^-128 to every young group except the two chain carriers; the difference grows to O(1) in ~21k
  rounds at m~150 (round 2e4) and ~100k rounds at m~1050 (round 1e6): about 1-1.3 bits per chain blow-up.
  To 1.6e16 there are ~2e8 blow-ups, so a faithful run needs ~2e8 bits per front value: the exact integers
  themselves (state ~1e16 bits). No bounded-precision closed form can follow the exact run to the A phase.
- (02:40) Exact A round from preA instrumented (ainstr.py): of the 37 deaths only two are first-group merges into
  n0, at jumps 5 and 7, the very start of the wraps; the second breaks n0+d1 = 1 -> 0. So the new charge is
  decided by the first 2-3 front groups when the wraps start, not by the deep front.
- Right part at the A round 16,359,800,336,602,987 (exact, rightpart): last groups q=1 n=1.985e21, q=0 n=1, so the
  A phase lasts ~6.6e20 wraps. The old residue-1 charge survives it (zero feed: X lifetime 2.8e22 -> 1.9e26 after,
  charge still there). The new residue-2 block has l = 1.81e22 at round ...092 (2^73.9), neighbour 3.64e21: it
  cannot run out before or in that A round (only merges and x9 change it, both upward).
- cycle.py: capped kmax at 2m+8 when lam > 1 (ecount(lam, 2^40) was the OOM at postA).
- (03:05) Conditional A-round forecasts (acond.py, reduced exact states: preA-like young template + C + old + the
  exact right part at round 16,359,800,336,602,987): outcomes differ with the template (new charge or not; in some
  the residue-2 block C is merged into n0 by a cascade of first-group deaths). No halt in any. Not predictive.
- cycle.py (exact) from round 16,952,683,095: 384,142,296 rounds in 650 s to round 17,336,911,461 (young front
  small, fast); 137,197 groups, charges [(135664,2),(201,1)], no exact-model rounds.
- front.c vs the exact run at real scale (m = 135k, from round 16,952,683,092): young front identical (count, and
  lifetimes to 5e-15) at +2.0e6, +4.0e6, +6.1e6 rounds; 3e-8 at +8.2e6; 0.16 at +1.0e7; diverged after. That is
  ~40 blow-ups at ~2 bits each from the 2^-113 quad-precision chain conversion: the chaos measured above.
- (02:58) started cycle.py long run from round 17,336,911,461 (6300 s cap) -> scratch cyc_long.pkl.
- (04:05) Long exact run stopped at memory ~8.8 GB (state grows linearly with the round, 2.1 GB pickle) after the
  3600 s checkpoint: round 19,437,497,185, 145,285 groups, charges [(135664,2),(201,1)], no exact-model rounds, no
  halt. Checkpoint: countdown-hunt/1RB1RF_run/cycle_round19437497185.pkl.
- README section "The front in closed form, and why the next A phase is out of reach (23 November 2026)" added
  before "## Pages"; one heuristic status.json claim added after the round-16,952,683,091 trusted claim.
  The coordinator's 23 Nov section and claims were not touched.
