# Bounding glider shapes: collisions can halt (2026-12-07)

Machines: 1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB and its mirror 1RB0LB_1RC1LD_1LD0RD_1LE0RC_1LF---_0LA1RF.

Result: the set of defect shapes is NOT closed under merges in a halt-free way.
- Halting defects exist, e.g. 8.1 4.2 (1^8 0 1^4 00), 8.4 8.1 4.2, 20.1 4.2: any visit halts (C reads 1 mid-tape).
- Two-glider merges (242 shape/phase pairs, scratch /tmp/w2/pairs.py): all resolve to standard shapes, 301 composite shapes, no halts.
- Composite + glider: 8346 composites, 336 halting runs. Arbitrary multi-merge closure blows up (>21k shapes).
- Direct search (py/collide.py search, 2e6 steps): 143 of 16,807 three-glider placements (gaps 0..6 words) halt;
  13 of 8,575 with both gaps >= 2. List: collisions_halting_3gliders.txt (step counts are bbchallenge counts, +1).
- g0,3,g1,2,g2 halts after 140,316 steps (+halt step): merge -> 12.4 4.2 (odd return, birth) -> ... -> 8.4 8.1 4.2 -> halt.
  Lean: lean/Collide.lean, collide_halts : Halts trans collide_start.toCfg (native_decide on the list simulator).
  The symtm literal proof (kernel) timed out (>4M heartbeats); not used.
- Real run: precursors 4.2 4.1 4.2 and 12.1 4.2 occur 9 times each in 1e7 returns, never with the third glider.

Next step for a proof: control the phases/spacings the left-end gun produces (births set by odd returns), i.e.
show the gun never lines up a halting triple. A halt from blank tape needs such a collision; none up to 1e16 steps.

## Why the run avoids it (heuristic), 2026-12-07
- py/collide.py far 40: triples entering from gaps <=40 words (wall far right, no right-end events): 26,620 meetings,
  26 halts, all with third glider 8..28 words away when two first meet (13-17 most).
- py/collide.py miss 2e7 (M and mirror): meetings 15-20 per decade of returns; nearest third glider min/median by decade
  M: 1e5 39/674, 1e6 455/4739, 1e7 653/84683, to 2e7 110065/320043. N: 1e5 32/371, 1e6 328/3040, 1e7 3693/91427.
- Scaling: distances grow ~ returns, so P(close triple) per decade falls ~10x per decade; expected halting collisions ~1e-5.
- A proof would need a lower bound on third-glider distance at every meeting, from the gun's birth spacing.
