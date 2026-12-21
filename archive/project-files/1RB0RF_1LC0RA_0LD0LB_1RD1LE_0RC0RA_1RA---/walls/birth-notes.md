# Birth of a wall: notes for the Lean lemma (7 December 2026)

Rule (heuristic, py/wall_birth.py in the repo): left end G a b at R1 start, R1 pairs (x,y), (P,q), (z,w), right end.
With P = 0 or 1 a wall is born between the y and q blocks; first wall-zone anchor H W n a b has
n = y-1+P, a = q-4+P, b = z-12-P. Death (counter or first block runs out): next left-end anchor is a valid
G at R1 start; the wall's whole life fits inside one cycle of the enclosing zone.

The bad pair as a "negative p" pair (symbolic local runs, scratch/merge1.py, merge2.py):
- R1: pass_R1 handles p = 0, 1 as is.
- L1: glue R1->L1 needs p >= 2; the local run shows the L1 pass still goes through the bad pair and the pair left
  of it, giving out_L1 with p = P - 2 (P=0: 0 0 1 0 0 1 (01)^Q; P=1: 0 0 1 0 1 0 0 1 (01)^Q).
- R2: the R2 pass also goes through (scratch/merge2.py), but the output of the pair left of it changes
  (its q block gains 2 and is followed by 0 1 0 0 instead of 0 0 1 0 1).
- Later passes: not yet worked out. Plan: one local lemma per pass for (left neighbour + bad pair) with abstract
  L and T, chained with pass_X / glueL_X like wall_cycle, until the head turns at the bad pair (the wall).

Tooling snag: the symbolic runner crosses whole repeats, so it never stops exactly at the H anchor (the anchor
sits inside the w block); detect the anchor on a concrete run and build the end form by hand.

## Update, later on 7 December 2026

- Done in Lean (queued as 1rb0rf-birth.patch): `birth` (first block 0: R1, L1, R2 pass through, L2 turns) and
  `birth_one` (first block 1: R1..R3 pass through, L3 turns), from a left-end cycle start to the first H anchor.
  Generator py/gen_birth.py. Method: local lemmas for (left neighbour + bad pair) in each pass with abstract tapes on
  both sides (scratch/loc.py), chained with pass_X/glueL_X; the zone right of the wall is re-paired one block later
  (repair, repair4).
- First block 2 (traced, scratch/explore.py, scratch/findH.py): R1..R4 pass through; at L4 the local run ends in
  state F touching the right context; after that the zone does not reach an H anchor in a few passes but runs like a
  left-end zone whose left end is the bad pair (counter y shrinks); the concrete run (x=y=q=z=w=40) shows a D turn at
  the wall site at step 11773 and the first H at 12098. Needs a closer look: possibly an intermediate zone type.
- First blocks 3, 4, 5 (traced): the pair survives a whole left-end cycle and comes back as P-2 (wall_birth.py
  trace shows the next G anchor with (P-2, q+2)). Needs a "slow pair" cycle lemma (local lemmas in all 8 passes).
- Caveat for explore.py: an L pass that "ends touching T" may be a zigzag reaching into the next pair, not a turn;
  confirm turns with a right context that includes a pair and with findH.
- First block 2, closer look: R1..R4 go through; L4 really turns at the bad pair (with a right pair present the
  head runs on as a standard R1 pass with U_R1 on top: left "... (01)^(y+1) 1 0 0 1 0 1 0 1 0 1 0 1 0 1 0 (10)^(Q+2) 1 1").
  After pass R1, a right turn and pass L1 back, the head turns at the bad region in state D (the concrete run: L4
  turn at step 9835, D turn at 11773, first H at 12098 for x=y=q=z=w=40) but the symbolic local run from that D turn
  does not reach an H anchor before the next pair: the wall "1 1" is not yet there. Work this out next
  (scratch/findH.py with the start in this note).

## Update, 7 December 2026 (later): first block 2 and slow pairs done

- Correction: for first block 2 the turn is at the end of pass L4 (concrete steps 10917-11773 are L4; the earlier
  "L4 turn at 9835" was only a zigzag inside pass R4). After the turn the head runs straight into the first pair right
  of the bad one and reaches the H anchor there (state A after "... (10)^(z+10) 0 1 0 1"). The tracer's H numbers
  differ from Lean's only by how the same tape is split (W absorbs (10)^6; a and b are split differently).
- In Lean (queued as 1rb0rf-birth-two-slow.patch): birth_two (R1 pairs (x+5,y+4), (2,Q+4), (z+12,w+4) -> H W y (Q+2) z,
  repair1 re-reads R1-form pairs as R2 form one block later), slow3/4/5 (R1 pairs (x+6,y+4), (P,Q+4) ->
  (x+4,y+6), (P-2,Q+6) after one whole cycle, i.e. the slow pair moves like any pair).
- Generator: slow_chain(P) in py/gen_birth.py finds the local lemmas automatically (strip shift words, run to touch).
- Scratch: walls/scratch/p2.py, slow.py (chains), craw.py (raw concrete snapshots).
- Next: short neighbouring blocks (the lemmas need offsets like y+4), death of a wall in Lean, walls inside wall
  zones, then the nested induction.

## Death of a wall: first findings (7 December 2026, 03:5x UTC)

- Traces (wall_birth.py trace): counter death `10 10 40 6 P 40 40 40 300`, first-block death `10 10 40 40 P 12 40 40 300`
  for P = 0, 1, 2. Long gaps between H anchors are walls born inside the wall zone (its own pairs running down).
- Lean H vs tracer: W's trailing (10)s merge with the counter. BW x L = L (01)^x 0 0 (10)^2, so
  H (BW x L) n a b = H (L (01)^x 0 0) (n+2) a b; wall_cycle runs down to counter 0 of that form.
- P=0 counter death, concrete (x=40,y=6): last wall turns at L2/L3 ends around position 150; at the L3 end of step
  50563 the wall cells are already "0 0 0 0"; the next R2, then L2 goes straight through to the left end (54154-54309),
  and the outer cycle goes on (lturn1 at 54309, R3, L3, R4, L4) to G 9 12 at 60114 with regular pairs.
- Symbolic (scratch/death.py XO AO BO, here 3 6 3): from H (L (01)^x 0 0) 0 a b: L2 end with counter 0 turns
  (state F) and erases the wall (d1); L3 end turns again (d2, state A); next L2 goes through (d3) as the outer L2.
  BUT d2/d3 leave an irregular separator "0 0 1 0 0 1 0 1" after the b block, and the outer R3 local run then ends in
  state A with a new "1 1": this does not match the concrete tape at 54309 ("(01)^41 0 (01)^33 0 (01)^53 0 (01)^27",
  all regular). Suspect: the glue strings assumed for d2's right context (wall zone L3->R2, "0 0 0 1 0 1 0 T") or
  for d3. Next: check each d-step against the concrete tape (instantiate x,a,b from the run, compare snapshots at
  43470, 47000, 50560, 54100), fix the contexts, then chain like gen_birth (zone passes with h2/h3 hypotheses, then
  the rest of the outer cycle R3..L4, lturn3) and an un-repair lemma for the merged pairs.

## Death, first case done (7 December 2026, ~04:30 UTC)

- The "irregular separator" was my error: at an L-pass end the left context is the part WITHOUT the shift word
  S_RkLk (the glue consumes it), as in wt1/wt2. Fixed in scratch/death.py; d1, d2, d3 then match the concrete run.
- In Lean (queued as 1rb0rf-death.patch): py/gen_death.py -> lean/Death.lean, theorem `death` (wall from first
  block 0, counter runs out) ending at the enclosing zone's R3 start after lturn1; unrep inverts repair.
  Wrappers normalise rep placement with simp [rep_succ, pull] (pull: rep n [x,y] (x::y::s) = x::y::rep n [x,y] s).
- Next: death for walls from first blocks 1, 2 (W = BWp, BWt; enclosing zone frozen in L3 / L4), death when the
  zone's first block a runs out (trace 10 10 40 40 0 12 40 40 300), then gluing birth + wall_cycle^k + death into a
  whole-cycle statement, walls in walls, nested induction.

## First block runs out: it is not a death yet (7 December 2026, ~04:05 UTC)

- Write the zone anchor as Hm W n m B = "W (10)^n 1 1 0 0 (10)^m (01)^B 0 1 0 0 1 0 1" (R2 start, state A).
  Then H W n a b = Hm W n (a+4) (b+10), and wall_cycle reads Hm (n+1) (m+1) B -> Hm n m (B+2) (it needs m >= 7
  only because of the offsets in wt1/wt2).
- Symbolic (scratch/dA.py, start "L (10)^n+10 1 1 0 0 (10)^3 (01)^.. B> 0 0 0 1 0 1 0 1 T", 16 local turns): the
  same law holds for m = 3, 2, 1, 0 (one cycle each, counter -1, B +2). At m = 0 the next L2 end gives
  "1 1 0 0 0 1 ..." (state F) and the L3 end gives "1 1 1 0 0 1 0 1 ..." in state A with "(10)^.. 1 1 0 1 0 1 0" on
  the right of the zone left end: something new happens there (probably the real death, or a hand-over); not yet
  understood. Concrete: trace 10 10 40 40 0 12 40 40 300, last H 31 0 at step 86815, next G at 122070.
- Next steps: (1) wt1/wt2 for small m (or one generic pair of lemmas in Hm form) so wall_cycle covers m >= 0;
  (2) follow the m = 0 case further, concretely (csnap/craw around steps 86815-122070) and symbolically;
  (3) deaths for walls from first blocks 1, 2 (W = BWp, BWt).

## First block runs out: second death, done (7 December 2026, ~04:15 UTC)

- Concrete (trace 10 10 40 40 0 12 40 40 300, scratch /home/user/w2/hm.py finds HZ anchors): HZ W 28 0 62 at step 85741;
  L2 end 89128 (turn in A), pass D to the right end, L3 end 91335, R4, then L4 goes through the wall to the outer left
  end at 93785 (that is the outer L2 end; outer lturn1). G 9 12 at 99718.
- Lean (queued as 1rb0rf-death-first.patch): py/gen_death2.py -> lean/Death2.lean, `death_first` from
  HZ (W0 (x+1) (S_R2L2 ++ inL_L2 A.reverse (K1 c' d'))) (n+2) 0 (b+3), R2 list ((a+2,c+3) :: (rs.map F11).map F12).map F11,
  to the outer R3 start. New pass D (state A, packet 1101010, reads in_R3 pairs, out_D p q = 01010101 (01)^p 001010 (10)^q);
  glueD: D output = L3 input half a pair later (unrep); conv: R1 list read as R3 (unrep). Hyps: R2 right turn, D right
  turn (consumes U_D (rep (lastq c rs + 3) [0,1] (S_R3L3 t))), R4 right turn (-> 0 0 0 R3).
- Hypothesis shapes checked on the concrete run (scratch /home/user/w2/chkhyp.py): L3 start after D at step 90469 (pos 1068),
  L4 start at 92703.
- Edge cases not covered: counter < 2 at m = 0.
- Next: deaths of walls born from P=1, 2 (W = BWp, BWt; outer frozen in L3 / L4).

## Deaths for walls from P=1, 2 done (7 December 2026, ~04:40 UTC)

- Zone-side turn lemmas of both deaths are W-generic (gd1/gd2/ge1/ge2 in lean/Death3.lean; d2/gd2 changes the last
  cell of the frozen tape 0 -> 1, nothing else). Only the through-pass depends on the birth type:
  P=1: W0p x L = L (10)^x 0 (BWp = W0p + 4 on the counter), outer frozen in L3 -> lturn2 -> R4 start.
  P=2: W0 x L (BWt = W0 + 6 on the counter), outer frozen in L4 -> lturn3 -> R1 start.
- Queued as 1rb0rf-death-p12.patch. Concrete check: outer left-end turns after the m=0 anchor match (README numbers).
- Final right tapes are left as explicit words (XC*/XF*); converting them to pair lists (R4/R1 forms, conv-style
  unrep) is part of the composition step.
- Next: composition. One statement per birth type: from the R1 start of the enclosing zone with a pair (x,y),(P,Q),...
  -> birth -> wall_cycle^k / wall_small -> death -> back at an outer pass start, with the zone's pairs accounted for.
  Needs: (1) wall_cycle iterated (induction on counter / first block), (2) the right-turn hypotheses become one
  uniform "right end behaves" hypothesis per pass type, (3) list bookkeeping lemmas (repair/unrep).

## Census, short cases, zone_any, first look at births inside wall zones (7 December 2026, ~06:00 UTC)

- Census (c/wall_anchors.c + py/wall_census.py, blank tape to 2e10): 107 walls, 101 deaths in proved cases (after
  Death4: counter death with m = a+5 or 2,3,4; first-block death with n = 0, 1), 1 counter death with m = 1 (open:
  after d1, d2 the L2 end turns in A with a packet like e1, D pass, then at the L4 end it turns in A again: pass E,
  see below), 5 alive at the end. 80 of 107 births are inside wall zones (depth up to 5). Early births have B small
  (1..9) -> Zone2.lean zone_any (all m, all B). Queued: 1rb0rf-census-death4.patch, 1rb0rf-zone-any.patch.
- Births inside a wall zone (scratch: nest.py/nsnap.py/nsweeps.py with start blocks 40,40,0,40,40,40,12,40,40,40 c=300:
  inner wall at step 201304; zexp2.py symbolic zone explorer with pass rules R2/R3/D/R4/E):
  * pairs in the zone drift -2 per zone cycle in R2 form; a pair reaching R2-form p = -1 (odd case): concretely the
    zone's L3 pass turns at the bad pair (new wall), outer zone frozen in L3 (like P=1 births). Quick: one cycle.
  * p = 0 (even case, symbolic zexp2 start 'L (10)^n+3 1 1 0 0 (10)^m+5 (01)^B+5 S21 A> 1 0 0 1 (01)^q+12 0010 10 ...'):
    normal R2/L2/R3/L3, then the next L2 turns at the bad site in A with the packet (pass D), L3 turns in A (R4),
    L4 turns in A: new pass E = state A over R1 pairs: (10)^(P+3) 0 (10)^(Q+3) 0 -> (01)^(P+2) 0 0 1 0 (10)^(Q+3)
    (= L1 input half a pair later), then L1 back, then a B-state pass with '1 1 0 1 0 1' ... not finished.
- Next: odd case first (looks simple), then even case; then the composition.

## Inner births (2026-12-07, later)

- `birth_in` (lean/Inner.lean, patch 1rb0rf-inner-birth.patch): a zone pair at -2 with a left neighbour reads exactly
  like the left-end bad pair `OL1 x (y+1) (D0 (Q+3) ...)`; `br2` then `bturn` apply unchanged with L = outL_R2 A (HZ W n m B).
  Concrete check: nest.py 40 40 0,40,60,60,50,15,60,70,60,80,60,60 500 — D-turn at 140380 (pos 613), anchor at 140874.
- Classification of the 80 inner births (scratch/inner: trip.py -> dump.c -> parse.py; dump of the enclosing zone
  at its last anchor before the birth):
  * 23 pair at -2 with left neighbour; 21 have right neighbour p_R2 >= 10 (birth_in); 2 have p 1 or 0 / tape edge.
  * 20 pair at -1 (ODD pattern `(10)^x 1001 (01)^y 00101001 (01)^q 001010`): R2, L2 normal, R3, then L3 turns in D at
    the site; then a B-state pass (packet 110101, "pass G") runs right to the zone's right end, turns, comes back to the
    new wall, turns, and the next A at the S21 point is the anchor. Example: blank run, birth at 20361884 (wp 10615),
    trace.py 20353527 20361884 10500 11700.
  * 37 none: the enclosing anchor's first pair already broken (birth at the first pair, next to the encloser's B
    block: new n = encloser B + 1), or the zone sits at the tape's right edge (R-list then blank).
- zx.is_anchor: detects HZ anchors in symbolic runs (strip S21, (01) units, (10) units, then 1100 or (01)^k 1 0 0).

### Odd case (-1) notes
- Local birth step proved symbolically (symtm prove OK): oddturn_gen
  start `L (01)^a+5 0 C> (01)^b+3 0 (01)^c+5 0 0 1 0 1 0 1 T`, end `L (01)^a+5 1 0 0 (10)^b+2 0 1 (01)^c+5 0 0 1 0 1 A> 1 T`
  = new HZ with n = a+4, m = b+2, B = c+5, right "1 T" (2 units of the next block eaten). Matches census
  (34,6,291) and (28,23,69).
- Zone side: o1 (R2 over ODD), o2 (L2), o3 (R3) found by oddchain.py (scratch/inner). o4 (L3 arrival) as written
  does NOT reproduce the concrete: concrete has "(01)^q' 0 0 (10)^p 1001" between the q-block and the next pair, the
  symbolic chain has "0 0 0" (one cell more). To resolve: compare chain step by step against the clean concrete
  instance dump2.txt line 0 (encloser anchor 20353527, D-turn 20360108, birth 20361884; ODD x=2 y=32 q=4, then the
  right-edge pair (292,12) with blank trailer). Instance 731793699 has an extra event inside the R3 pass
  (turns at 6586/1396), not clean.
- Replicas: rep4.py (turn list from a dump line), rep5.py (snapshots) in scratch/inner; dump.c with trip2.txt
  (rows: step, from, to) dumps the tape at the encloser's anchor up to the right edge.
- Concrete D-turn (instance 731793699, step 731793222, state C): right of the head = "0" + inL_R2 [(23,68),(17,174)]
  + edge. In R2 terms oddturn reads: right = 0 :: inL_R2 ((b+2, c+4) :: (p'+1, q') :: rest) R; new HZ n=a+4,
  m=b+2, B=c+5, anchor right = inL_R2 ((p'+1, q') :: rest) R unchanged. So the q-block of the -1 pair and the next
  pair's p are re-paired ("0 (01)^b 0 (01)^c"), SINGLE 0 between.
- The generic symbolic chain (o1-o3 plus the generic right turns h1/h2) gives "(01)^q 0 0 (01)^(p+5)" (DOUBLE 0) at
  the same moment; then the B pass (packet 110101) runs through all pairs to the right end instead of turning.
  So with generic right turns a -1 pair writes 1100 at the site but the birth is not local; both concrete instances
  have something non-generic between (edge pair right after the -1 pair, or an extra event in R3). Next: find where
  the single/double 0 comes from (compare the concrete R2/L2/R3 laps of instance 0 cell by cell with o1-o3), and
  what the right end does with pass G.

## The tape's right end (started 2026-12-07)
- All right turns in the Lean theorems are hypotheses; the odd (-1) births and the 37 first-pair/right-edge births
  depend on what the right end does. Instance 0 shows the R2 pass ending at an edge pair `(10)^p 1001 (01)^q 000...`
  (no trailer): left "(01)^292 0 (01)^13 0 | 0" in A, then C runs left — not the S21 shape h1 assumes.
- scratch/inner/rend.c: logs every right turn within 3 cells of the rightmost visited cell. To 2e9 steps: 115,200
  such turns, 105,431 with the tail "(01)^n" (state B); then "(10)^n 1 (10)^n 1" 3,014, "(10)^n (01)^n" 2,766,
  and a long tail of shapes with defects "00", "10", "00101" near the end (new separators being made).
- Existing Lean right-end lemmas: Cycle.lean RE0..RE4 (right end (10)^(c+4) 1 then blank, `cycle_example`) and
  WallCycle.lean WE0..WE2 (`wall_example`).
- Most right-end turns are short bounces on a long last block (rend.txt: (01)^40+ in the last 80 cells, turns every
  1,300-2,600 steps). rend2.c keeps only turns of passes that came from >300 cells left: 99,450 to 2e9 steps;
  96,726 with tail (01)^n (state B; the long last block, cf. RE0/WE0 in Lean), 2,166 "(10)^n 1 (10)^n 1", 198
  "(10)^n 11", 181 "1 (10)^n 1", 106 "(01)^n 0 (01)^n (10)^n 1", 37 "(01)^n 0 (01)^n 1", 18 "(01)^n 00101 (10)^n 1",
  and a few others. Next: tie each shape to which zone pass arrives (R1..R4, A packet D/E/G) and prove the turns.
- rend3.c (state and 24 cells behind the head when the pass enters the last 100 cells, and the tail at the turn):
  95,544 of 99,450: enters in B over (01)^n and turns on (01)^n (the plain long last block); 1,406 enter in F over
  (10)^n and turn on "(10)^n 1 (10)^n 1"; 1,215 F then (01)^n; the rest (about 1,300) are short-last-block shapes.
  Entering 100 cells from the end only sees the last block, so the pass type (R1..R4, D/E/G) must be read further
  left: next, record the word at the last pair boundary instead.
- rend4.c (to 1e9: 61,388 long-pass right-end turns): the cell where the last periodic block starts is crossed in
  state B almost always; the context left of it is "(10)^n 1 (10)^n" (32,073: a single 11 defect before the last
  block) or "(10)^n (01)^n 0" (26,885: a 00 defect), then a long tail of defect combinations (110, 0100, 00101, ...).
  So the right end = last pairs + one or two defects + a long last block; the defects are where new separators form.
  Plan: write the right end as a small state (defect word, last-block length) and find its transitions per arriving
  pass, the way the left end was done (Cycle.lean lturn0..3).
- rend5.c (last 6000 cells at each long-pass right turn, steps 1e9..1.003e9): perfectly regular. Two long passes
  alternate (reaching 10,2xx and 3,7xx cells left); the tail alternates between
  "(01)^a 0 (01)^b (10)^c 1" and "(01)^a 0 (01)^b 0 (01)^c", with a -1 per pass, b -1 per two passes, c +3 per two
  passes (a=259,b=895,c=1845 at step 1,000,092,437). That is the last pair drifting and the last block absorbing the
  shift words: the shapes of RE0..RE4 / WE0..WE2.
- rend6.c (to 2e9, 99,450 long-pass right turns; runs = maximal alternating stretches, separators 11 or 00): 45,304
  one long last run; 27,201 + 23,185 "...11 [long] 00 [long]" (regular); about 3,700 with a short run (<40 cells)
  among the last three: the irregular events, where a run near the right end runs out or a new separator appears.
  Next: the regular right turns in general (the last run long, the runs before it long) should follow from the
  existing right-end lemmas plus pass lemmas; then the short-run events one by one.
- Right-edge births are deterministic local events: all 13 walls with first anchor (n, 297, 1) before 2e9 are born
  exactly 1,250 steps after a long-pass right turn whose last runs read "7:11 4:00 596:01" (rend6 format: run length
  in cells : separator; last run 596 cells = the new wall's m 297 + ...). Also (28,23,69) [-1 case] is 1,148 steps
  after "25:11 352:00 40:01" and (54,54,16) 1,010 steps after "211:11 34:00 110:01". Median gap birth-to-previous
  short-run event 153,560 steps vs 8,142 between events, so only these few births are right-end driven.
  Next: snapshot one "7:11 4:00 596:01" event (e.g. the one before step 153,216) and derive its symbolic lemma.
- birth_edge PROVED (lean/Edge.lean, patch 1rb0rf-edge-birth.patch): from `L (01)^a+5 0 0 (01)^c+5 0 0 1 0 1 1 0 1 0
  1 0 C> 1 1 0^inf` to U_R2 (HZ (0 L) (a+4) (c+4) 1) with right `(10)^4 0^inf`, 4c+77 steps. Concrete: snapshot at
  151,966 (bsnap.py) "(01)^7 00 (01)^298 00101 (10)^3 [C] 11". Open: that the right end reaches this shape.
- How the right end reaches the birth_edge shape (rend6 rows before step 151,966): the right end is
  "... (01)^k [short block] (01)^L [C] 1 1 0^inf" with L ~ 290-298 (the last block) and a short block next to it
  that shrinks by 2 cells every two right-end passes (rend6: "529:11 14:00", "541:11 12:00", ..., "589:11 4:00",
  then 146,329 "1:11 594:00 4:01", 149,136 "1:11 6:00 594:01", 151,966 "7:11 4:00 596:01" = birth_edge shape).
  bsnap at 141,336..151,966: "(01)^5 000 (01)^3 (10)^291 [C]11", "(01)^5 00001010 (01)^292 0[C]11",
  "(01)^6 00101 (10)^294 [C]11", "(01)^6 0010 (01)^295 0[C]11", ... So right-edge births are the right-end analogue
  of the -2 pair: the last pair's short block drifts to 0 next to the long last block. Next: the two alternating
  right-end turns with the short block symbolic (k+?) as lemmas, then the last three steps to the birth_edge shape.
- Right-end turns, symbolic (loc.go): 'Y (01)^k+3 0 0 1 0 1 (10)^L+5 C> 1 1 0^inf' -> touch Y in B, right
  "1 (01)^k+2 0 0 1 0 0 1 0 1 (01)^L+5 0 1 0^inf" (6L+2k+53 steps); 'Y (01)^k+3 0 0 1 0 (01)^L+5 0 C> 1 1 0^inf' ->
  touch Y in B, right "1 (01)^k+2 0 0 1 0 0 1 (01)^L+5 0 1 0^inf" (2L+2k+25). Next: the returning passes from the
  left (which lap arrives) and close the two-pass right-end cycle with the short block symbolic.
- cross.py (config when a rightward pass crosses hi-K): before the first edge birth the tape is only ~760 cells, so
  the right-end passes are entangled with the left end; arrivals at the right region come in A or B with packets
  ("(10)^13 01010 (01)^6 0010 (01)^297", "(10)^7 11010 ..."). For a clean right-end cycle, use a later edge-birth
  instance (e.g. 1,917,528,778 or 1,953,454,092, same (n,297,1) shape) where the tape is large; get the rend6 rows
  before it and snapshot the right ~1000 cells with a C dumper (dump.c with trip rows: step, hi-1000, hi+5).

## Self-similarity of the right end (2026-12-07 06:20 UTC)
- The right-end episode before the first edge birth (rend6 rows from step 121,078: "529:11 14:00", "531:01", ...,
  "1:11 594:00 4:01", "1:11 6:00 594:01", "7:11 4:00 596:01", with the same pass lengths and the same step gaps,
  e.g. 1,170) recurs EXACTLY: 12 consecutive rows identical (pass lengths and runs) at 20 times before 2e9:
  121,078; 309,167; 819,433; 18,706,149; 19,480,347; 20,312,705; 380,932,023; 384,709,781; 388,549,299;
  680,343,147; 684,130,359; 719,281,895; 726,191,228; 1,594,528,960; 1,604,687,618; 1,614,914,836;
  1,907,987,040; 1,915,610,952; 1,951,449,962; 1,964,732,400 (often in triples).
  Together with the wall census (walls with identical parameters at 20M and 388M), this says the run replays whole
  episodes inside larger contexts: the induction should be over these replays (an episode lemma with the
  surrounding tape as a context), not over right-end shapes one by one.
- rhash.c (hash of the last 1500 cells + state + head offset at each long-pass right turn, to 2e9): 99,450 turns,
  15,925 distinct windows; 83,525 turns (84%) repeat a window seen before (first repeat at step 2,758,764).
- regaccel (tools/py/bbtools/regaccel.py, K=4, mirror): 20 s -> ~1e16 steps, 33,355 macro entries; 60 s -> 83,026;
  184 s -> ~1e17, 186,430. Entries keep growing about linearly with time, so its macro set is not closing up as is.
  Lead: macros keyed on shapes with all long runs symbolic (not just those above a threshold) might close; that
  would give a finite set of episode lemmas for the induction.

## Counter death with first block 1 (2026-12-08)
- gen_death4.zone_turn with block '1 0': cd1 -> F at "W 0 0 0 1 0 0 1 0 1 (01)^b+9"; cd2 -> A at
  "W 1 0 0 0 1 0 1 0 1 0 1 (01)^b+9 0 0 1 0 1" (ends in S21: a normal R2 start, but the wall's 1100 is gone).
- Next lap (R2, right turn, L2): the L2 pass turns before Y for all three birth types and the R pass reaches T in A
  with the pass-D packet 1101010; left "Y S21 0 (10)^x 1 1 0 0 (10)^(b+12) [packet]" (type 0; p, t similar), i.e. a
  wall with counter x (the frozen part's first block), first block b+12 and second block 0 reappears. To finish:
  continue with pass D, h2, L3 as in death_first (ge2, R4, h3, L4) and see where it ends.
- RESULT (2026-12-08): the census case (key 99101, anchors (54,54,16) ... (1,1,122), then (0,1,199) at 691,192,872)
  sits at the tape's RIGHT EDGE: right of its anchor is only "(10)^744 1" and blank. It does not die: 17,599 steps
  later the next anchor is a new wall (255, 201, 744) (key 98590, lives 202 anchors to 709,086,397). Symbolic run
  (edgeM.py, stop at zx.is_anchor): 'Y (01)^x+3 0 0 1 1 0 0 1 0 (01)^b+10 0 0 1 0 1 A> (10)^c+10 1 0^inf' ->
  'Y (01)^x+3 0 1 1 0 0 (10)^b+11 (01)^c+10 0100101 A> (10)^6 1 0^inf' in 20b+18c+587 steps (17,599 at x=252,
  b=190, c=734). Lean: merge_edge in lean/Merge.lean (patch 1rb0rf-merge-edge.patch):
  U_R2 (HZ (W0 (x+3) Y) 0 1 (b+9)) -> U_R2 (HZ (cons false Y) (x+3) (b+11) (c+10)). New event type ("merge"): the
  dying zone + the encloser's frozen block become a new wall (counter = frozen block, first block = old B + 2).
- With pairs instead of the edge (not in Lean, symbolic pieces only, _cd1x.py): after cd1, cd2 the L2 arrival turns
  in A with packet 1101010 (pass D); out_D of the first pair matches glueD; L3 arrival turns in A (R4 start,
  'W (01)^x 0 0 0 1 0 1 (01)^b+10 0 0 1 0 1 0 1 0 1 0 1 0 1 (01)^a+1 0 0 1 0 1 0 1'); L4 arrival 'B> 0 0 0' turns in A
  (pass E over R1 pairs: (10)^p+3 0 (10)^q+3 0 -> (01)^p+2 0 0 1 0 (10)^q+3). The L1 arrival with my guessed
  context ran through into the frozen block; the instance instead turns at the end of the new first block, so the
  L1 context guess is wrong. Not needed by the census.
- Scratch: tr.c (turn list), dm.c (tape dumps at given steps), edgeM.py, pm.py, _cd1x.py in scratch/inner.

## Odd (-1) births at the right edge (2026-12-08)
- Full-zone dumps at the encloser anchor (dm2.c: tape from wall to the rightmost visited cell; oddanch.txt in /home/user/w5,
  regenerable): every one of the 20 enclosers is the outermost zone and reaches the tape's right edge; its tail after
  the pairs is "(10)^E (01)^F" then blank (one case "(10)^42 1"). The earlier "ODD is the last pair" claim came from
  windows cut short: in 7 cases the ODD pair is the last pair; in 13 there are pairs right of it.
- ODD last + tail (10)^E (01)^F: both right turns are local (oe2.py): R2 arrival -> back into t in B with
  "0 s23 R1"; R3 arrival -> L3 turns at ODD (D) -> pass G to the edge and back -> new anchor; never touches t.
  New wall (y+2, q+2, E), right "(10)^(F+3) 1" blank (= wr2_gen edge shape). Lean: py/gen_oddedge.py ->
  lean/OddEdge.lean, odd_edge (any pairs ws via wall_cycle's first half; needs encloser m>=7, B>=11, pairs (p+3,q+2),
  x>=1, y>=5, q>=2, E>=4, F>=5). Census: 20361884, 388598478, 1614964015 (34,6,291), 319349532 (182,136,7),
  1920088621 (34,14,15) all match. Not covered: 1920065109 (E=2), 312380644 (tail (10)^42 1), and the 13 with pairs
  right of ODD (pass G then has to cross pairs; G turned at 113258 in 1155129260: look at G over pairs next).
- Patches: 1rb0rf-merge-edge.patch, 1rb0rf-odd-edge.patch (apply in that order).
- ALL 20 odd births covered (patch 1rb0rf-odd-in.patch, after 1rb0rf-odd-edge.patch): odd_in (lean/OddIn.lean,
  py/gen_oddin.py): ODD followed by a normal pair (p,r): local lemmas oa (R2 over ODD+next), od (L2), oe (R3), of_
  (L3 -> D-turn -> pass G over the next pair's first block -> anchor (y+2, q+2, p+1)), right of the new anchor
  OREM r (inL_R2 (vs.map F14) R2) = (10)^(r+5) 1001010 then the right pairs (not yet re-expressed as a pair list:
  `repair`-like lemma needed for the composition). chain.py (scratch/inner) = symbolic lap with the right-turn rule.
  13/13 census cases match. odd_edge2 (tail 1010 (01)^F), odd_edge1 (tail (10)^E 1) cover 1920065109 and 312380644.
- Earlier "o4 mismatch" was a wrong context; with the full dumps the chain is clean.

## The 37 "none" births, with full dumps (2026-12-08)
- allanch.txt (dm2 at every trip_meta encloser anchor - 1, tape to the right edge; regenerable with dm2.c): 23 bad,
  20 odd, 37 none. The 37 are births at the zone's FIRST pair (next to the encloser's (01)^B block), many replayed
  (20439559/388676153/1615041690 etc. in triples):
  * N1 (24): no pair parses; right of the anchor "(01)^a 0 (01)^b 0 ..." (first pair at -1 next to the wall's B
    block). New wall: n = enc B + 1, m = a + 1, B' = b - 2 (e.g. enc (23,27,308) -> (309,43,5)).
  * N2 (13): first pair (0, q): new n = enc B + 2, m = q + 3, B' = next pair's p (e.g. (301,46,25) -> (27,38,281)).
- Generic chain (chain.py, right-turn rule) from 'W HZ A> 1001 (01)^q+5 001010 NEXT T': lap 1 normal, lap 2 L2 turns
  at the first pair -> anchor with m = q_conc + 2, but the concrete (full.py 20978962 100000: whole tape symbolic with
  big offsets, explicit right end, 21,645 steps) gives m = q_conc + 3, matching the census. So for N2 the generic
  right-turn rule does not reproduce the run: compare the two lap by lap (the right end here is ~1000 cells from the
  first pair, small zone) before writing lemmas. Not started for N1.
- CORRECTION: the N2 "q+2 vs q+3" mismatch was my miscount; the generic chain gives m = q_conc + 3 (matches).
- N2 at the edge (only the first pair, tail (10)^E (01)^F): first_pair_edge in lean/FirstPair.lean
  (py/gen_firstpair.py, one whole-run lemma, no hypotheses; offsets n+1, m+3, B+3, q+3, E+5, F+5): 7/7 match
  (722457580, 722648796, 788336631, 1920235454, 1970846710, 2151135418, 5094204371). Patch 1rb0rf-first-pair-edge.patch.
- Open: N2 with pairs after (6: 21000608 x3 replays, 1923505523, 2263376883, 2399915464): chain works with offsets
  n+1 m+3 b+3 q+3 p+4 r+3 (wall + first pair + next pair local, three right turns h2, h3, h2'); write like gen_oddin.
  N1 (24): encloser zone has no pairs yet, right-end blocks "(01)^a 0 (01)^b 0 ..." follow the wall (young zone in
  the right-end region): needs the right-end model.
- N2 with pairs after: first_pair_in (lean/FirstPairIn.lean, py/gen_firstpairin.py; laps: R2, L2+wall turn+R3,
  L3+wall turn+R2, L2 turns at the first pair; three right-turn hypotheses; right of the new anchor
  FREM r (inL_R3 (vs.map F03) R3), pairs in R3 form). 6/6 match. Patch 1rb0rf-first-pair-in.patch (5th in order).
- Census births now covered by some lemma: 23 (-2) [21 birth_in + 2 open], 20 (-1) all, 13 first-pair-at-0 all,
  24 first-pair-at-(-1) in a young zone: OPEN (right-end model). (The other 27 of 107 walls are not inside another
  wall's zone; see the earlier sections for their coverage.)

## State at hand-off (2026-12-08 ~10:15 UTC)
- Queued (in order): 1rb0rf-merge-edge, 1rb0rf-odd-edge, 1rb0rf-odd-in, 1rb0rf-first-pair-edge, 1rb0rf-first-pair-in.
  Branch claude/project-thread-fsq5j2 in the thread's clone has the 5 commits (not pushed; merge train only).
- -2 births NOT covered by birth_in, with full dumps (allanch.txt): mostly the BAD pair is the zone's LAST pair with
  edge tail (10)^E (01)^F: 95188662/463425256/1689790793 (replays), 1268579769, 1930124415, 14870083562, 731507141
  (tail 1010 (01)^6), 1984778567 (BAD first, then (0,288)); 689947966 is a census artefact; 691210471 is merge_edge.
  Lead: a bad_edge lemma like odd_edge. Symbolic: 't S21 A> (10)^x+1 1001 (01)^y+5 001001 (01)^q+5 001010
  (10)^e+6 (01)^f+6 0^inf' reaches an HZ anchor without touching t in 26e+16f+18q+2x+6y+607 steps with
  (n,m,B) = (y_c, q_c, E_c+3) [hzparams.py/firstanch.py: params via the census regex on expanded tapes]. CAUTION:
  census first anchor for 1930124415 is (405,327,413) at +17,193 steps, the symbolic/concrete runs find the anchor at
  +32,377 = census's (404,326,415)? Resolve which anchor is the birth (check anchors.c's detection vs HM regex on the
  real tape at +17,193) before writing the lemma.
- 24 births at a first pair at -1 in young zones (no pairs yet): need a right-end model. The right-end episode
  replays (see "Self-similarity of the right end") are the best lead for that.
