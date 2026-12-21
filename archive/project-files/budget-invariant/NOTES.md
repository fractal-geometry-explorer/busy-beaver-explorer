# Budget invariant (busycoq PR 157) applied to other holdouts — working notes

Thread started 2026-12-18. Scratch code in this folder (turns.c, big1.py, stack/).
PR 157 source: `git fetch https://github.com/ccz181078/busycoq pull/157/head` (verify/M_1RBHHH_0RC0LA_...v, 1798 lines).

## PR 157 shape
Form = (left word, ctrl letter, right word); 22 Local laws hold for ANY words. Inv x := x = fX a b with Fit b a:
b ends in 1 and every Block decomposition of b has budget h < a + 4*2^|b| (Block: h=6 for [], run of r zeros then 1:
h -> 2^(r+1)(h-r), needs r<h). Closure: splitB (decidable) -> valid & a<=h: counter runs (evalX) back to Inv;
overshoot or invalid run: `resolve` lands back in Inv. Key enabler: the micro laws are complete for arbitrary words.

## Candidates
1. 1RB1LC_1LA1RB_1LD0LA_1RE1RD_---1RF_1LB0RF (124655). X(k,W) = C>0 1 0 1^(5k+3) 0 W, W Manchester words (1 x0 1 x1 ..).
   Closest analog of PR 157 (head block 1^(5k+3) ~ (10)^a, W ~ wI(b)). Rounds + small restructures proved (Lean).
   Big restructure Z(s, v odd, W): always ends in X(0, W') for s<=9 (big1.py), passing through
   C>0 1 0 1^(5j+1) 0 W events; W' has ~3s+b bits and depends on v bits and the old word (old ones -> zeros).
   Missing for a PR157-style proof: micro laws valid for ALL words (the big restructure is not decoded). The 10^83
   nested counter (inner run left of a 0^21 gap) is the PR157-like recursion a budget would have to bound.
2. 1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA--- (116343) and its 3 same-table siblings (78977, 47099, 145615).
   Micro level already complete: 12 two-stack macro rules (lean/Macro.lean). Stack map phi covers all but small
   cases: a passed level (2,c), c<=4 (c=5 widen), level1 (0,m<=3), (1,m). Small case = nested phase inside rebuilt
   levels (smallcases.py table: outcomes linear in N, all resolve, none halt). Upper level units: reset to 6 by
   carry, decremented by each zero event (glue), so (2,4) needs two zero events then a carry with a deeper passed
   level. PR157 analog: "resolve" lemma for the nested case.
3. 1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF (50436): PR 93 engine table with halt moved; bouncer + sorted block
   list. Not a Manchester counter; poor fit for the budget method.

## 2026-12-18 findings (stack table, H47099 names; scripts in stack/)
- Every tape parses as a stack, so "phi* total + sound" would decide all four machines at once.
- Random tapes up to 21 cells (63k): every excursion from `w C>` returns, head ends 0..5 cells right, never beyond (exc.py).
- Carry formulas extend: passed level with region r=c-1 gives i=r-3 over a trip bottom, i=r-5 over a zero bottom;
  the machine follows them for i >= -1 (c=3,4 over trips, c=5 over zero) -- one.py table.
- i <= -2 is the nested case: an inner phase runs left of a "wall" (R = 00 (10)^k ...): e.g.
  [(0,0),(2,42),(2,2),(3,6)]: inner SC events [(0,10)] -> [(30,3)] (wall adds 4 vs blank glue 26) -> END
  [(0,0),(71,0),(30,6)] (inner.py). So the PR157 move needed here is a `resolve`-style lemma for "SC with a wall":
  generalize the configuration to (stack, wall R) and find the wall versions of glue/bump/carry.
- 124655: big restructure always ends at X(0, W') (s<=9); passes through C>0 1 0 1^(5j+1) 0 W events.

## KEY: candidate closed invariant (2026-12-18)
G(s, rs) := build(s) C> 0 (01)^r1 0 (01)^r2 ... 0^inf   (left: any tape read as stack s; head C).
Events = moments with q=C, head on 0, next cell 0, right side of that shape (gen.py `events`).
Inv(s, rs) := rs = [] or level1(s) != (0,0)   (i.e. with a wall, the cell left of the head is 1).
- inv1.py: 19,748 random Inv configs -> next event always exists, never halts, always in Inv.
- Halting G-configs all have level1 = (0,0) and rs != [] (halts.py, badpat.py).
- From blank-right starts, wall events never have level1 = (0,0) (reachG.py).
Since Inv is a regular condition on the event, a proof needs the event map Phi(s, rs) for all Inv configs
(no recursion needed: inner phases of the nested case are themselves events with rs != []).
- Refinement (inv2.py multi-event runs): "wall => level1 != (0,0)" alone is NOT closed: right lists with inner zeros
  ("0 0 0" gaps) or small entries (1, 2) after the first can lead to level1 = (0,0) with a wall (not a halt).
  Reachable right lists (rsshape.py, from blank-right starts): zeros only as r1; later entries 1..2 occur but only
  with particular stacks. So the invariant couples s and rs (as PR157's Fit couples word and block). feat.py collects
  reachable (s[:3], rs) for fitting.
- bwd.py/bwd2.py (c/ev.c): all 1,375,920 configs with depth<=2 stacks (n<=5, m<=7) and rs of <=3 entries <=7:
  511 halt at the next event, exactly s=[(0,0),(2,3)] with r1>=1; NO config in the universe maps into them, and
  no output ever has s0=(0,0) with r1>=1. Deeper halting shapes: (0,0),(2,1),(n3>=1..) etc. (badpat.py).
- Candidate Inv "not (s0=(0,0) and r1>=1)" + "no 00 in rs" still fails multi-event: [x,2,0,y] -> [0,0,y];
  [0,1,0,2] -> s0=(0,0). Reachable rs (from blank starts): later entries 1,2 rare, later 0 very rare.
- c/rnd.c: random deep blank-right stacks, direct simulation 1e6 steps each: no halts (2,000 + 4x30,000 runs).
- Micro mechanism of the return: an E/D shuttle carries a "00" marker right through (10)* units; at a segment gap
  it becomes 000 and A runs right (snap.py on [(0,0),(2,12),(2,2),(3,6)]).

## 2026-12-18 (later): Danger set and closure evidence
- c/ev.c = C oracle: stdin lines "n1 m1 n2 m2 ... | r1 r2 ..." -> next event (canonical stack) or HALT. tab.py run().
  Stacks must be canonical (canon.py): (1,m) levels alias units of the level to their left.
- u3.py: 6,890,184 configs (stack depth<=2, n<=5, m<=6; rs <=5 entries <=4): halters = exactly
  s=[(0,0),(2,3)] with r1>=1 (3,124); backward closure adds NOTHING (no config maps into a halter).
- u4.py: depth 3 (n<=4,m<=5, rs<=3 entries <=3): 2,144,550 configs, no inflow into halting shapes.
- rbad.py/rbad2.py (random, depth<=9, big values, canonical): no HALT outside
  "s0=(0,0) & s1.n=2 & r1>=1"; that superset is entered only from configs with zero entries later in rs.
- Exact halting predicate (chain.py): s0=(0,0), r1>=1 (value irrelevant), then a chain of (2,c) levels and a
  bottom X (T = trip level n>=3, Z = zero level/blank). Halts e.g. for [1]+T, [3]+Z/B, [3,>=3]+T, [3,>=4]+any,
  [5,2]+T, [2,1]+Z, [1,x,0]+T, [1,x,2]+Z/B ... a recursive chain condition (PR157 Block-like).
- So Inv := not Danger (Danger = next event halts, i.e. s0=(0,0) & r1>=1 & HaltChain(s[1:])) is empirically
  closed with zero inflow. Simpler invariants (forbidding zeros/small entries in rs, or s0=(0,0) with a wall)
  are NOT closed: decrements of later entries (consuming r1>=3 takes 2 from r2, r1=0 takes 1) create zeros.
- Reachable from blank-right starts: walls always have m1>=3, n1!=1, never s0=(0,0).
- Plan: (a) characterize HaltChain exactly; (b) decode event map for all non-Danger configs (Local-law style);
  (c) Coq: Inv closure + Danger never entered -> all SC(s) nonhalting -> the 4 machines.

## 2026-12-18 (end of session): why no closed invariant yet
- Walls are born only from s0=(0,0), s1=(2,c) with rs=[] (flip.py): e.g. [(0,0),(2,c)] -> [(4,3)],[c-2];
  [(0,0),(2,7),(2,11)] -> [(4,3)],[10,7]. So rs is a queue of flipped (2,c) levels; Danger is the same
  flip pattern meeting an existing wall.
- Generic event: (n,m),[a,b,..] -> [(2a-8,3),(n,m+3)],[b-2,..]: only r2 is ever decremented before it becomes r1.
- But the r1=0 small cases flip more stack levels INTO rs (prepend), e.g. [(2,7),(2,8),(0,5),(2,0),...],[0,1,9,..]
  -> [(16,3),...],[7,7,0,9,..]. So (s, rs) behaves like two coupled stacks; invariants on rs alone
  (k-grams, zero/gap rules: kgram.py, kgram2.py, rbad3.py) all fail. A proof needs a Fit-style relation between
  rs entries and the levels they were flipped from (PR157's Fit between word and block).
- Long-run behaviour from blank-right starts (walk.py): walls only in the transient; then the plain counter
  (n,m)->(n-3,m+5), (0,0),(0,M)->(0,0),(2M+6,0) with the level below counting down.
- 124655 is already decided upstream (BB6 f78f735, busycoq PR 43). 50436 is a PR 93 engine table (poor fit).

## 2026-12-18 (later): wall phases
- A wall phase starts at a flip: (0,0),(2,c1),...,(2,ck),X with rs=[] -> X', queue [ck+1+d, c_{k-1}+1, ..., c2+1, c1]
  (deepest adjusted: +0 over a trip X=(n>=3,m) -> X'=(n-3,m+4); -2/-1 over zero/blank -> (2m+5,3) etc.).
  On the tape this is just the head walking left over the chain, turning each "11" into "00".
- Phases always end (wphase.py: <=10 events in 300k random starts), at rs=[]; the end is often (0,0),(2,c) = next flip.
- Main event rules (rules.py checks them on pev_7.pkl, 126k genuine phase events):
  G a>=4,b>=2: (n,m),[a,b,R] -> (2a-8,3),(n,m+3),[b-2,R];  J a=1: (n,m+b+2),[R];
  T a=2: (2b-2,3),(2,0),(n,m+1),[c-2,R]; RF3 a=3 over chain top: X',[ck+1..c2+1,c1+4,b-2,R];
  RF0 a=0 over chain top: X',[..,c2+1,c1,b-1,R]; Z3 a=3 over (0,m),(n1,m1): (2m+11,3),(n1,m1-1),[b-4,R];
  r2=1 joins: [a,1,c,d,R] -> (2c-2,3),(2a-5,1),(n,m+3),[d-2,R]; last entry a: (0,0),(2a-5,0),(n,m+3) ... ~50 families.
- Entries get decremented each time they sit at r2 (by 1, 2 or 4); re-flips (RF0/RF3) push them deeper again, so a
  zero's predecessor needs a budget -- this is the PR157-like Fit. Danger needs "0,0" after a small entry (3,0,0 / 2,0,0,0).
- absint.py (abstract BFS: top 2 levels capped at 6, whole queue word capped at 7, deeper stack random): closes at
  71,234 abstract states, no halt (abs_6.pkl). Coarser abstractions (tail regenerated) give spurious halts.
  Key coupling: s0=(2,3) (fresh push) => s1.m>=6, so RF0 chains like (2,3),(2,1),(2,4) do not occur.
- Abstraction attempts on the queue tail: window(4)+3-gram tail (absng.py) does not close (1M states, gram violations,
  0 halts); threshold rules on a zero's predecessor (hyp.py/hyp2.py) fail because each entry is hit (-1,-2,-4)
  every time it sits at r2, and re-flips can put it back at r2 => need a budget per entry (PR157 Fit analogue).
- Why re-flips are shallow: tops in a phase are fresh pushes (2a-8,3); only a=5 gives a (2,3) chain top, and the
  level under a fresh push has m>=6, so re-flipped entries are 7 (c=6 -> +1) and c1+4=7 (RF3) or c1=3 (RF0).
- rulefit.py: fits every event of pev_7.pkl (126k genuine phase events) as an affine template per class key;
  2125 keys, all but 20 fit (the 20 are re-flips with variable chain length). Output rulefit.out. Next: merge the
  keys into ~40 parametric rules (with chain re-flip as one recursive rule), then derive the budget from them.

## 2026-12-18 (evening): toward the budget
- Genuine phase data (pev_7 + wph_*, 515k queues): no "0,0" anywhere; a zero's predecessor is 1, 3, 5, 7 or >= 9
  (never 0, 2, 4, 6, 8); "1,0" and "5,0" only at the front; [r1, x, 0] has r1=0 only with x>=9.
  Bad shape (0,0),(2,c) with a nonempty queue NEVER occurs in genuine phases.
- So the invariant is a parity/budget condition on the entry before each zero: G hits r2 by 2 (keeps parity),
  r1=0 rules (A0, RF0) hit by 1 (flip parity), Z3 by 4, J/T absorb r2. Danger comes from RF0 on top (2,3) with
  [0,1,0,..] -> [3,0,0,..] or similar, which needs "1,0" deep in the queue -- never seen genuinely.
- Learning attempts: kfix*.py (k-gram fixpoints with stack context). Queue-only 4-grams converge (5,192 grams) but
  ignore the coupling; with context they keep growing or give spurious halts (context too coarse at (0,0) tops).
  hyp3.py/hyp4.py test hand-written zero-context rules; hyp4 (pred odd<=7 or >=9) fails only on r1=0 inputs
  [0,x,0] (hit by 1 flips parity) and [3,3,0] (RF3 pushes a hit 1 deeper). Next: add "r1=0 => r2>=9 if r3=0"
  and the RF3 case, i.e. write the budget as: value of the predecessor after all hits it can still receive.
- Plan for a proof: exact symbolic rule set (from rulefit.out) + abstract domain (values 0..9, >=10 with parity)
  + exact closure check over the rules (not sampling); then each rule becomes a Coq lemma.

## 2026-12-18 (night): symbolic event map (stack/sim.py)
sim.py `ev(s, r)` reproduces the oracle on 125,444 of 125,951 genuine phase events (pev_7.pkl); 491 unknown (small
zero-top cases), 16 mismatches (a (2,0) level right above a zero level or the tape end inside a re-flipped chain).
Structure found:
- Trailing zero entries vanish (0 (01)^0 then blank = blank).
- SCAN (r1 = a >= 4, or a = 3 with r2 = 1, or a = 2): the queue is read as a (1 x)* e f: the first element gives
  (2a-5,1) if followed by a marker 1, else (2a-8,3) and hits f by 2; later elements give (2x+1,1) before a marker,
  else (2e-2,3) and hit f by 2. End of queue right after a marker: last level m+1 and (0,0) on top; end after a value
  x: (0,0),(2x+1+off,0). f = 0: (0,z) zero level on top, (2x+1+off,0), z consumed. a = 2 starts with (2,0) and top
  m+1 and treats r2 as a later element. Top gets m+3 (a>=3) or m+1 (a=2).
- a = 1 (J): (n, m+b+2), b absorbed.  a in {0,3}: trip top (n-3, m+3|7), hit b by 1|2; zero top (0,m): new level
  2m+3|2m+11 (borrow one unit from the level below), hit b by 3|4; chain top: re-flip (RF0: nearest c1 raw, b-1;
  RF3: c1+4, b-2), deepest adjusted +0 over a trip, -2 over zero/blank (X' = (n-3,m+4) / (2m+5,3) + borrow / (4,3)).
- Consequences: (0,0) tops with a queue need s1 = (odd,0) from SCAN, so the bad shape (0,0),(2,c) can only come from
  the small a in {0,3} cases on a chain top with b in {0,1}. In a phase every chain top has m >= 3. Mid-queue zeros
  only appear right after a re-flip's nearest entry (c1+4 or c1).
- sim.py extended: generalized SCAN with a virtual first element for zero tops (Q = 2m+13 for a=3, 2m+5 for a=0,
  next entry b-2 / b-1), a=3 with b in {0,1} goes through SCAN, y=0 at the queue end = end. Now matches 125,935 of
  125,951 genuine events (16 edge: (2,0) at the deep end of a re-flipped chain over a zero level / tape end).
  On arbitrary inputs with s0.m>=3 and no "0,0": 39,511 of 40,000; misses are [2,0,..] and [x,1,0,..] fronts, which
  never occur genuinely (outside the invariant).
- abs2.py: abstract BFS with lazy tokens (top 2 levels: n exact <8 else parity, m capped 6; queue entries exact <10
  else parity; 'T' = untouched arbitrary tail of entries >= 1; deeper stack arbitrary), transitions by sim.py on
  boundary-covering representatives (8 samples/state). From 20,000 random flips: CLOSES at 36,893 abstract states,
  0 bad shapes, 216 transitions where sim.py has no rule (to fill). => a finite closed invariant exists at this
  granularity (sampling-based, not yet exhaustive). Next: exhaustive representatives, systematic abstract starts,
  complete sim.py on the reached domain, then shrink the state set (merge classes) for a Coq-sized certificate.
- sim.py now also does the initial flip (incl. the special case: deepest (2,0) over a zero level / tape end gives a
  marker level (2m+8,1) [(7,1) at the tape end] and scanning continues in the same event). Matches all 125,951
  genuine phase events; flips: 29,753 of 30,000 random (247 unknown edge flips, e.g. lone (2,0) at the tape end).
- abs3.py (abs2 on sim.py only, 100k random flip starts, 16 samples/state): CLOSES at 124,632 abstract states,
  0 bad shapes, 0 unknown. Explicit queue prefix <= 9 tokens (mostly <= 4). Zero predecessors seen: e,o,8,9,7,3,6,5,1,4.
  Next: compress into a small predicate (front window + top) that is still closed; that predicate is the "budget".
- Compression attempts (abs4/abs5/abs6.py): exact window W + remainder token R with a zero-context language.
  W=3 with R = "zero not after 0/2": spurious BAD via (3,0,0,R). R = "zero after >=7": no BAD (W=3 and W=4) but not
  closed: re-flips push "x,0" pairs with x in {3,5,6} deeper (e.g. RF3 on [3,8,0] -> [.., c1+4, 6, 0]).
  abs6.py grows the allowed (q,p) zero contexts as a least fixpoint: after 4 rounds 79 contexts, p in {3,5,6,7+},
  never p in {0,1,2,4} in R; no BAD. Not yet converged. The exact-token BFS (abs3) does show "4,0" and "1,0" in some
  contexts, so the true language is context dependent (budget = value minus the hits still to come).
- PROOF PLAN (current best):
  (1) Lean phi already covers SC(s) away from small cases; add the "widen" formulas and
  (2) a PHASE LEMMA: from a flip (0,0),(2,c1..ck),X,.. with rs=[] the machine reaches some SC(s') (rs=[]) without
      halting. Proof: the rules of sim.py as Coq lemmas (scan by induction over the marker run; flip/re-flip by
      induction over the chain), plus a closed invariant on (top 2 levels, queue) that excludes the bad shape.
  (3) The invariant: either a short budget predicate (still to find) or a finite abstract-state certificate checked
      by computation (abs3: 124,632 states) with a per-rule soundness lemma for the abstraction (values exact < 10,
      parity above; n exact < 8, parity above; m capped at 6).
  Phase termination: each event consumes >= 1 queue entry or pops a chain; a measure is needed for re-flips
  (they push back fresh levels only, finitely often since tops after a re-flip are not chains).
- abs7.py (abs3 with class caps as args: VCAP NCAP MCAP PARITY): parity is NOT needed. Closes (no BAD) at
  (8,6,4): 32,108; (6,5,4): 22,867; (6,5,3): 16,504; K=1 (only the top level tracked) (6,5,3): 4,135 states.
  BUT sampling is not saturated: K=1 with 64 samples/100k starts -> 25,987 (+1,339 sim gaps), 128 samples ->
  >255k and growing (7,384 gaps). With K=2, 32 samples/60k starts -> 43,299. So the sampled certificates are not
  yet closed sets; transitions must be enumerated exhaustively (boundary representatives + lazy deep stack + an
  ARB token for arbitrary prepended entries) before any certificate is trustworthy. 0 BAD in all runs (tens of
  millions of sampled transitions).
- Also seen: 2-context zero languages (abs6.py) become unsafe as they grow (BAD after 10 rounds): the budget is
  genuinely long-range.
