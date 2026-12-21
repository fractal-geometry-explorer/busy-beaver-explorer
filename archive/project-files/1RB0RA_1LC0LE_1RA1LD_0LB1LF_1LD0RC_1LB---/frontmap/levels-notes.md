# 1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB--- level resets: state of decoding (4 Dec 2026)

Levels after the front: (a, b) = (110)^a 11 (100)^b (b counts every 100; README lv(a,b) = (a, b+1)).
Repo: py/frontmap.py `lstep` (one- and two-level resets), `lhybrid`; checks `check_frontmap.py levels|ldeep|lsynth`.
Lean: lean/Reset.lean (N phases with L1 b = 0, 1; y = 0, 1, 2).

## Decoded
- 1-level: front map on shifted count (s = 2 for b in {0,1}, s = 0 for virtual b in {-2,-1}, E only);
  L1 -> (c, A+b+1-c), c = 6,2,8,4 (b = 0,1,-2,-1) for N result, +2 for E; L2 ticks.
- 2-level (L2 b2 <= 1, L3 b3 >= 2): L1 as 1-level with b+1 and new sum A+b-c... i.e. A+b; L2 -> (c2, a2+b2+1-c2),
  c2 = 6 (b2=0), 2 (b2=1); L3 ticks. Normal steps need b >= 3, or b = 2 with L2 b2 >= 2.

## 3-level, partly (from /home/user/work/casc3.pkl, synthetic, lost with the container)
- L2 = (a2, 0), L3 b3 in {0,1}, L4 roomy: L1 as in 2-level (shift 1, sum A+b); L2 -> (2, a2-2) (sum +0);
  L3 -> (6/2, sum+1); L4 ticks.
- L2 = (a2, 1), L3 b3 = 1: L1 as 1-level (shift 0, sum A+b+1); L2 -> (a2, 0); L3 -> (0, a3+b3+1); L4 ticks.
  The state then carries (a2,0),(0,c) for a whole L2 lifetime; the next L2 reset reads it as L2=(a2,0) with L3=(0,c)
  (2-level rule, L3 ticks to (2, c-2)).
- L2 = (a2, 1), L3 b3 = 0: different shape again (levels merge); not decoded.
- Right end: tail "W2 11100 W2 1110011" = (2,1),(2,1),(0,0)+end; alternates with W3 1011111100 forms.

## Runs
- deep800k.txt / deep800k_events.jsonl: lhybrid 800,000 phases, 6 min, y 180,297 digits, 55 exact phases, no halt.
