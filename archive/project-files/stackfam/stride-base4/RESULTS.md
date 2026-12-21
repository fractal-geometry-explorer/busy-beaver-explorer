# Family "stride-base4": 2nd-order stride-k digit stacks and base-4 separator odometers

Worker report, 4 December 2026. Repo checkout: /home/user/bbe (files mirrored under `holdouts/` here).
Scripts and logs: `work/`, `logs/`, `ckpt/` in this folder. Claims: trusted = Python/C runs, heuristic = extrapolated.

## Headline

Nothing decisive (no halt, no proof). New: the stride-k pair 1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB /
1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC is decoded at right-end visits as a **level tower with the same timer law as
the base-4 odometer twins** (timer k from the end loses 2·4^(k-1) words per visit; the front block F → 9F + c per
15-visit cycle). A period-skip driver with residue arithmetic (H2 style) runs it far past every earlier bound:
- 1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB: no halt through 21 more timer run-outs (including the event forecast
  "near 10^(1.2·10^8) steps"), to more than 2^(6.2·10^1343) right-end visits, i.e. more than 10^(10^1343) steps
  (previous exact bound 4.06·10^9138 steps). Heuristic (jumps extrapolate the cycle law).
- 1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC: no halt to more than 2^(2.6·10^45) right-end visits (previous exact bound
  3.99·10^7073 steps). Heuristic.

## Per machine

| machine | rule T / structure used | validation | depth reached (previous) | verdict / lead |
|---|---|---|---|---|
| 1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB | DeepMind: 6 modes A–E, BR; digits = 1-runs between single 0s; D unit peel, BR mod-3 peel, E mod-2 drain; halt only from BR on a right digit 1. Arrival map (here): tape at right-end visit = front cycle (15 shapes) · F · T_n…T_1 in words 111110; T_k −2·4^(k−1) per visit; F → 9F + c per cycle; run-outs reorganise, then F joins the timers | skip vs plain regaccel: identical tape at visit 7,000 (4 jumps); residue vs exact: equal at visit 178,449; tower-jump formula vs exact: 30/30 | > 2^(6.2·10^1343) visits, > 10^(10^1343) steps; 21 timer run-outs (prev. 4.06·10^9138 steps, 2 run-outs) | open; no halt at any run-out; level tower like PR 66/75 |
| 1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC | E1 sibling (same table, started in C, mirrored); DeepMind: modes B1, E1, E0, C1, stride-2 drain; halt from C1 on (1::L). Same arrival map (mirrored table) | identical tape at visit 14,619 (3 jumps); residue vs exact equal at visit 152,233 | > 2^(2.6·10^45) visits (prev. 3.99·10^7073 steps) | open; same tower |
| 1RB0RB_1LC1RA_0LE1LD_0RE1LF_---1LA_1LD0LC | DeepMind: modes A, B, CR, F; A–B stride-2 walk turns 1^(2k) into k zero digits, F–C–D stride-3 walk 1^(3k) into k one digits; ValidStack718; halt = pass ending on leftmost block of length 3n+3 | — | not extended (prev. 10^16; regaccel K=2/3/6 and pskip reach only 10^7–10^12 in 30–150 s: right-end visits have no periodic shape) | open; needs a T-level simulator (pass map on the digit list); not done |
| 1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC | DeepMind: 30 local rules on modes BR, D, AR, B (listed in its M_ file, e.g. BR4/AR2 halt on R = [0]); stride-3 peel in D; ValidStack6 | — | not extended (prev. 10^9; regaccel reaches 10^4–10^7 in 30 s) | open; chaotic digit string (G13 family); not attempted further |
| 1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE | base-4 separator odometer; DeepMind era map [a0..am] → [a0−9, a1−24, …, 6·4^(m+1)+3] | — | not extended: pskip with K=3 reached only 2^11 overflows (10^243 steps) in 8 min, no periodic arrival shapes (the counter's own run-outs change the shape every overflow); prior exact 8.56·10^262, forecast through 3 top-timer run-outs | open |
| 1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD | mirror/twin of the above (halts iff the above from state B halts, Lean) | — | not extended | open |

## Method (`holdouts/<M>/py/pskip.py`, `res.py`)

1. Exact engine: `tools/py/bbtools/regaccel.py` (region memo, symbolic macros with linear side conditions).
2. At every arrival (top level, head at right end facing blank) record the run-length tape: shape (symbols, small
   counts) and the big counts.
3. If the last 2P arrival shapes repeat with period P and every big count follows c → a·c + b over the last two
   periods (fitted exactly), jump K periods: a = 1 counts move by K·b, a ≥ 2 counts by a^K c + b(a^K−1)/(a−1).
   K = lifetime of the shortest-lived shrinking count minus 4 periods, so the run-out itself is simulated exactly.
4. Counts above CAP = 20,000 bits become `Res` values: integer combinations of atoms known by residues modulo
   2^3000·3^1500·5^400·7^200·11^50·13^50 and sizes; floor division splits atoms (B = o·B' + B mod o) so quotients
   stay linked to their dividends; comparisons need sizes 8× apart or raise; step polynomials with huge inputs are
   dropped (steps become a lower bound; reported bounds use "steps ≥ right-end visits").
5. Tower level: when the binding timer is a `Res`, K = (x − margin)/d is a `Res`, x − d·K stays exact, and a^K is
   computed modulo the part of the modulus whose Carmichael exponent divides K's modulus.

## Lean

No Lean files added (all new results are computations; check.sh unchanged).

## Open questions / next steps

- Prove the 15-visit cycle map (F → 9F + c, T_k − 30·4^(k−1)) and the run-out maps symbolically (symtm → Lean),
  then find the invariant on (timer list, residues) that keeps BR off a right digit 1. The data show the run-out
  reorganisations always return to the same cycle structure; that is the H2 shape of busycoq PR 66/75.
- Link the stride-k pair and the base-4 odometers: identical timer decrements 2·4^(k−1) per visit; one proof core may
  serve all four.
- The odometer twins need a hierarchical skip (cycles of the counter inside cycles of the timers); pskip at the
  overflow level sees no repeating shape.
- 1RB0RB_1LC1RA_0LE1LD_0RE1LF_---1LA_1LD0LC and 1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC: implement DeepMind's T
  (17 and 30 local rules) with era skips; not done here.

## Files changed in the repo

- holdouts/1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB/{README.md, status.json, py/pskip.py, py/res.py, py/pval.py, py/pval2.py, py/pval3.py}
- holdouts/1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC/{README.md, status.json, py/pskip.py, py/res.py, py/pval.py, py/pval2.py, py/pval3.py}

No longrun jobs registered.
