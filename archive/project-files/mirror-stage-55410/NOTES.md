# 1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB--- change of stage: state (7 Dec 2026)

- Lean: stage law + mirror + reduction (not_halts_of_stage_changes) in patch mirror-relative-stage-law-lean.
- The sibling's change-of-stage rule fails here: D1 (=1RB renamed) fires at an item's 01 during the return in C.
- Returns (same event cell after a carry out of R, 2,132 in 357 stages) = chain event with the carry out of R
  dropped + linc on the left: 216/233 readings match except last item; cells match up to last item in 134/233, the
  rest differ only in the P just before the last item. Tools: py/mreturns.py, py/mreturn_rule.py (copies here).
- Next: (1) the rule for the last two items of a return (print cells there, old vs new); (2) the 61 changes to a new
  event cell; (3) then Lean: a return lemma (chain_event machinery with R's overflow cut + an end lemma) and a
  StageChanges-style reduction over returns.
- (later) Return = drop law exactly up to the first cell right of e where D reads 1 (137/137 in 40 stages; 13 returns
  have no such D1). That D1 is at an item's 01 with b>=2 or before an item's 11 after b>=2. Right of it: the item's
  11 becomes 10 01, the rest shifts 2 cells right, P words of ones cleared. Next: state that right-hand rewrite
  exactly (cells), check it, then the new-cell changes; then Lean.
- (8 Dec) Right of the first D1 the final tape = tape at the D1 moment except D1+1 (135/137). Return = C-wave until D meets 1, then drop-law event left of it. Next: port CWave.lean, predict the D1 cell from phases, then new-cell changes, Lean.
- (8 Dec, item 6 of brainstorm-20-dec08) CWave.lean does not port: mechanical port fails on every row that uses D1/F
  (w_qtop_F, cw2, item_a*, nb_a*, last_11 ...), i.e. exactly the C-wave pieces where this machine reflects.
  Empirical C-wave automaton (fit10.py here, 40 stages): going left from the end, the wave CROSSES items with b = 1
  and a in {1, 3} (exits left of their 11 in A for (1,1), in D for (3,1)); it HITS (D reads 1) at the 01 of the first
  item with b >= 2, or before the 11 of a last item with phase (2,1). First predictor (fit11.py) misses: items with an
  empty P (phases from incB of [] are misleading there), (2,1) items with empty P, and 13 returns with no hit.
  Next: redo the automaton with P-empty items as their own case; then write Lean rows for cross (1,1), cross (3,1),
  hit at 01 (b=2, b=3), hit before 11 (2,1), with this table's MVis; then the reflection + leftward wave lemma.
- Predictor rule (b=2 hit at 01; else a=2 hit before 11; else cross) = 217/233 exact; misses all at P-empty items. Patch mirror-relative-return-hit queued.
- (9 Dec) Automaton table with entering state (fit14.py, f14.txt here, 60 stages): among the 215 returns that have a
  D1 the phase rule places it right in 212; the 18 returns with no D1 are not misses of the rule but a separate kind
  (their items include ones the rule would stop at, e.g. (3,2) entered in A crossed 4 times there vs hit 52 times in
  D1 returns), so the wave there likely never comes back from the end. Next: check where the head goes in those 18
  (does it pass the end of the chain?), then Lean rows: cross (1,1)->A, cross (3,1)->D, hit at 01 (b=2), hit before 11
  (a=2), reflection, leftward wave.
- (9 Dec, later) All 6 patches landed. The 18 no-D1 returns (fit16.py/f16.txt, 60 stages): 15 of them have a short end:
  the last word R of 1 digit (8 of the 36 returns with such an R) or an empty last item (7 of 15); with R of 0 or >= 2
  digits a no-D1 return is rare (2 of 180). So the no-D1 kind is the return at a 1-digit or empty end, where the wave
  coming back has no room to meet a b=2/a=2 block before the C-wave state changes. Next: rows for that end case, then
  the Lean rows listed above.
- (10 Dec, check-in) Plan for this session: Lean rows first, starting with cross (1,1)->A and cross (3,1)->D as MVis
  statements over one item 11 [Q] 01 [P] 10, generated like MLayers (py/mlayers_gen.py style), then the two hit rows.
  Side observation from f16.txt MISS lines: the actual tail after a mismatch ends in (1,0,5,0),(1,0,0,0) or
  (0,0,1,0),(5,0,2,2) every time -- a fixed end shape worth stating as the short-end row.
- (14 Dec) Crossing data (mcross.py = mreturn_hit.py + item snapshots at entry from the right and at exit left of 11;
  x25.txt, 25 stages, 51 crossings; cells from the cell before 11 to the next item's 11). Main case (1,1) entered in D,
  left in A, 25/25 uniform: the wave turns the item's words of 1-digits into 0-digits (0101/1010 units -> 0001/1000) and
  rewrites the head 1 0010 -> 1 1011, i.e. the cross is the carry over an all-ones item. Other combos are rare and mixed
  (some recorded after the first D1, so the snapshot gate needs fixing before using them). Next: the Lean row for the
  (1,1) D->A cross from the digit rows (l_q_*, l_p_*), then (3,1).
- (14 Dec, later) Done: MWave.lean (39 block rows of a return, all checked) and MCross.lean (short end: last item
  Q = 1^w, R = 1 or empty, B -> A, every w). Patch mirror-relative-short-end-cross queued. Next: middle-item crossings
  (1,1) via the 10-block row `10 B BE-FC-AE-BC A` and (3,1), using the recorded call trees (mwave_rec.py + TREE print).
- (14 Dec, 10:30) cross_mid / cross_run proved (all-ones middle items 11 1^w 01 1^m 10 crossed B->A given the next
  item; a run of them up to the short end). Patch mirror-relative-cross-run queued. Next: (3,1) crossing out in D
  (tree: '11 A EC-AE D 01 00' and '10 B BE-FC-AD-EC-AD E 10 01'), then the D1 places (b=2 at 01, a=2 before 11).
- (15 Dec) cross31 (+ mid, R1, R0) proved, patch mirror-relative-cross31 queued. Next: D1 places (b=2 hit at 01; a=2 hit before 11), from tree data (mtree2.py in /tmp, copy of mwave_rec.py with TREE print).
- (16 Dec) hit_a2 + 10E/10B proved (D1 before 11), patch mirror-relative-hit-a2 queued. Next: b=2 hit at 01, then composition.
- (21 Dec) hit_b2 proved, patch mirror-relative-hit-b2 queued. All local pieces now in Lean (short end, all-ones run, (3,1), D1 before 11, D1 at 01). Remaining: composition into a whole return per phase list (needs the forward C-wave rows for items left of the hit and the general Q/P forms), then StageChanges.
