# Collision regime of 1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC (7 Dec 2026)

After the number fills the Z0 zero words (width ~6.45e10), E-mode's A-sends overflow: c = floor(aE/3^Z0) carries
per epoch reach the end as A-sends (they cross all-2 digits as 1101 marks). c = 1 at the first such epoch, 2 or 3 at
the second, then doubling.

End-only probes (scripts here, all exact sends with the row abstracted as m words):
- acar.py: from any 3-word phase, <= 4 carries saturate the counter to 1100 1100 1101, later carries count up a base-3
  tail in words 1000/1001/1011 (row words 1001 = digit 1).
- dflow.py / dflow2.py: saturated 3-word + any tail of <= 6 digits, with or without the arriving pair: E-visits always
  return to a standard 3-word phase (clean or with the tail left behind >= 3 row words deep). 1093/1093 each.
- eatt.py: a single carry at phase 0 or 3 gives a variant 3-word E-cycle {1101 1001 1101, 1101 1000 0101,
  1101 1000 1101} (period 3); 3 carries at phase 0 give a 2-word counter 1100 0101 (period 3), which shrinks to 1101
  (period 1, 2 row words per send).
- vsat.py: from the variant, many carries give the end 1101 1110 1101 + a base-3 counter that counts E-sends (op2.py).
- eat.py: carries into that end make it take one zero word in front of it (the "return in state C" of the end-only
  model), then it settles: 0111 1011 0110 1101 + a base-3 counter of the sends.
- Bare row (no counter) would be fatal (E-send returns in C, arrival halts): never reached so far.
- fclos3.py: closure of end fronts over one epoch (carries 0..1000, arrival or not, 3000 visits), exact, zero words
  in front. After 6 fronts checked: 46 fronts, 0 bad; still growing (fclos3.txt).

## C version and the picture (7 Dec 2026, later)
- epo.c: one epoch at the end, exact (c carries entering with 1101 marks in front, optional arrival 1110 0010,
  N E-sends through 12 zero words; the row abstracted). clos.py: closure of fronts (end cut at the first 1001^3,
  trailing 1000/1001/1011 words dropped) over carries {0..5,9,27,100,1000} x arrival x 7 tails.
- clos1.txt: 401 fronts, 259 halts. Every halt traced is reached only through 3 carries with the pair arriving, twice
  in a row (phase 0 -> 1100 1101 1101 -> 3 carries+arr -> 1100 0101 1101 1001 1001 1011 0111 -> 3 carries+arr ->
  1100 0101 1101 1001 1001 1000 1101 -> 3..9 carries halts). The real carry counts are 1, then 2 or 3, then
  floor(alpha 2^k) (doubling), so this path is not available; small extra carries from A-mode's <= 40 A-sends need
  the number within 40 of 3^Z0, probability ~ 40/3^Z0.
- real.py / real3.py: realistic sequences (alpha random, random start phase, random arrivals, 2000-2500 visits per
  epoch): 72/72 runs of 8-10 epochs and 6 runs of 14 epochs without a halt. The end settles in one of two families:
  (1) the standard 3-word counter (most runs), (2) 1101 1011 0110 1101 (via the variant 3-word cycle, then
  1101 1110 1101, then one zero word taken: 0111/0001 1011 0110 1101) followed by a base-3 counter of the sends.
- f2.py: family (2) with random tails, carries 0..5000, arrival or not: always back to family (2), no halt.
- dflow*.py: family (1) after saturation, any tail <= 6 digits, arrival or not: always back to a standard phase.
Conjecture: after the collision the end stays in family (1) or (2), and the machine does not halt. A proof needs
the saturation and return lemmas for both families for every tail (symbolic in the tail), the finitely many
transitional branches for c = 1, 2, 3, and the window/epoch glue with carries.

## The normal shape for every tail (7 Dec, afternoon)
- Phase 7 of the 3-word counter is the saturated form; one carry from phase 7 runs a one-way transducer through the
  tail (trans.py, tinf.py; all 3,280 tails <= 7 digits): E: 1001->1011 stop, 1000->1001 go C, 1011->1000 go C;
  C: 1000->1011 stop, 1001->1000 stop, 1011->1001 stay C. Handed to the helper thread for Lean.
- Visits: only phases 2 and 6 enter the tail (trips), both in state F with the same effect (tripwalk.py). The tail
  holds digits 1000/1001/1011 and at most one marked word 0000/0001/0011 (= digit with first bit cleared) (tlang.py).
- A trip skips leading 1s (F over 1001), then: at a 0 it marks the next word (0 x -> 0 x*); at 0 x* it writes 1 x
  (unmark); at a run of 2s it carries through the run both ways (depth = run length + 1, depth.py, two.py:
  2 0 y -> 1 2 y', 2 1 y -> 1 0 y'', 2 2 ... see two.py); with no non-1 word it reaches the row end and adds a word.
- Lean plan: skip lemma over rep k row in F, return lemma over rep k row in C, local rewrite lemmas for the window
  after the first non-1 word with an induction over runs of 2s, all with the rest of the tape arbitrary.

## The normal shape is not closed in a simple way (7 Dec, later)
- Trip rule at a run of 2s (two2.py): 2 0 -> 1 2 then the C-transducer on the rest; 2 1 -> 1 0 then C; 2 2 0 -> 1 1 1
  then C; 2 2 1 -> 1 1 2; 2^j x (j >= 3) -> 1 1 0 1^(j-3) x' with x' = 2 (x = 0) or 0 (x = 1), rest unchanged.
- Carries from phases 1, 2, 5, 8 also run through the tail (cm.py), and a carry at phase 7 while a mark is present
  turns 0 x* into 2 y* (cm.py).
- Free interleavings of E and A sends halt (bfs.py), so any invariant has to use the schedule (bursts of carries,
  then many visits). sched.py: from clean states (standard phase, tail <= 3 digits, mark only right after a 0), a
  burst of c carries then 400 visits: 4580 clean again, 2008 not; for c >= 5 the misses keep a frozen "2 x*" pair in
  the tail with digits changing behind it (nc.py) -- a second counter layer. The tail language needs these junctions.

## Tail independence and the true row end (7 Dec, evening; scripts in rowend/)
- send1.py / indep3.py: for the 9 standard phases and every tail of plain digits 0/1/2 (with at most one mark,
  right after a 0), every single A- or E-send returns in B, takes no zero word, and changes the 3-word counter the
  same way whatever the tail holds. Marks in other places (first tail word, after a 1) can halt.
- epo2.c + rsig.py: the tail seen before every send in realistic runs (40 runs x 13 epochs): family (1) tails are
  plain or "1^a 0 x*" only; carries never meet a tail mark.
- fclo*.py: closure of counter fronts with the tail kept symbolic (tails <= 4 digits): 56 fronts; the only failures
  come from carries while a tail mark is present, which realistic runs never show.
- IMPORTANT: epo.c treats the row as endless (m = 1e9). The real row is 1001^m then a single 1 cell (word 1000),
  and per epoch the trips (~2/9 of the E-sends) are comparable to m (at w = 318: m ~ 4.7e94, trips ~ 7e94).
  rle.c: exact sends on a run-length tape (runs of 1001/0111/0110/1101 skipped by the lemmas F:1001->0111 right,
  C:0111->1001 left, E:0110->1101 right, B:1101->0110 left), true blank end, N = N0 2^k E-sends and
  c = alpha 2^k carries per epoch, row m0 = rho * (2 N0 / 9).
- Result (16 runs: seeds 2..9, rho 0.5 and 1.0, 13 epochs, both families): once the first defect reaches the row end
  the row stops growing and the tape becomes
      front counter, 1^R, 2, B (4 words over {0111, 0011, 0001}), 0110^Z, blank
  B cycles like a counter driven by the trips (period 81 trips with no defects) and Z grows by 2 per 81 trips
  (far2.py). Defects from later bursts walk out and merge at the "2" without changing this shape. No halts.
- farclo.py: one send on front + D + 1 + 2 B 0110^Z for every block B: clean for E-sends; carries at phase 1
  (and others) misbehave only when non-1 digits sit within ~3 words of the "2", which needs R tiny (realistic R is
  about m, astronomically large).
- arrive.py: a defect "2 0" walking into "2 B 0110": settles in most cases; with Z = 1 it sometimes builds a new
  end counter past the zero words (1100 ... words), i.e. the far structure looks like a copy of
  number + zero words + end counter. Open.

## The far end is a copy of the window and block (7 Dec, night)
- burst2.py / burst3.py: c carries into the saturated counter with a 1s tail, then E-sends: for every c tested
  (1..40, and every 7th c up to 3000) the near region is cleared within 62 sends, leaving either nothing or one
  walking defect "2 0" (273 one, 155 zero of 428). So a burst resolves to a parity-like single defect quickly.
- arrive2.py: one defect walking into "2 B 0110^6": the shape returns to "2 B' 0110^Z" in most cases; in the others
  a transient "0* 0010" appears past B and is cleaned up later (far2.py, ~600 sends).
- farlang2.py (defects injected every ~100 sends, far more often than the real once per epoch): the far end builds
  deeper structure (a second "2", words 1100, 1110 0010 = an arrival pair, 0010/1110 digits in the zero region), then
  a regime where the zero words grow by 128 per trip. No halt (the stop was the 10^7 step cap).
- KEY: the alphabets match the README's odometer description exactly. B uses the window's t-digit words
  (0011 = 0, 0001 = 1, 0111 = 2; four of them, like t0..t3), and the zero region is the block (0110 = 0, 0010 = 1,
  1110 = 2, 0000 = h). The front's 3-word counter phases (1100 0100 0101, 1100 1101 1101, ...) look like G''s E-mode
  words. Conjecture: after the collision the tape is the window and block again, with the row 1^R inserted between
  G' and the t-digits; a trip enters the "2" in state F and leaves it in E, i.e. it is an E-mode bounce of the copy.
  A proof could then reuse the odometer lemmas (Dense.lean, block rules) one level down, with induction over depth.

## Window match is only partial; stress run (7 Dec, night)
- seam.c (real B-overflow transient, w = 9): the window in E-mode is G' = 0110 | 1100 0101 | 1001 1001 1001 | 1011
  (zero word, 2-word counter, three 1s, a "2"), then t0..t3, then I = 0110110110110110110 (19 cells), then the
  block. The far copy has "2", four t-like digits and then zero words aligned with B, with no I. So the alphabets match
  but it is not a literal copy of the window.
- arrive2.py with 1200 sends: every single arrival settles, but in 81 of 729 cases (one front phase) B loses a digit
  (4 -> 3). With repeated arrivals B shrinks over time (rle.c FLAT mode: 4, 3, 2 digits seen).
- Stress run (rle.c with FLAT=3000: c random in 1..3000 every epoch, N = 20000 sends per epoch, row 0.3 * 2N/9,
  5000 epochs, 8.1e10 steps; long1_tail.txt): no halt. The tape nests further: the front ends up in family (2)
  (1101 2 0110 1101), then 1^8876, then a second "2 0110 1101" end with a base-3 digit tail behind it, 1^72274, then
  "2 2* 2*" and 4.1 million zero words. This schedule is far harsher than the real one (real c is tiny next to N).

## The far counter decoded (7 Dec, late)
- fartrip.py: read the far block with the window's t-digit coding (0011 = 0, 0001 = 1, 0111 = 2, lowest digit
  first, next to the "2") as a number N with k digits. One visit (trip) adds 2 to N; when N passes 3^k it wraps and
  one zero word 0110 is appended at the far end. Checked for all 81 blocks with k = 4. So Z * 3^k + N grows by
  exactly 2 per trip that reaches the far end.
- farmath2.py: an arriving defect resets N to a fixed value (the same for every starting N, e.g. 5 = digits "2 1"
  for k = 2, matching the README's normalisation fixed point) and shifts Z by a bounded amount (-8..+4 seen). Only
  N = (11...1)_3 loses a digit (k -> k-1). k = 0 ("2" then zero words) is stable under trips (Z += 2 per trip) and
  under arrivals (Z -= 8). So the far end cannot go wrong in these tests: k only falls, and k = 0 absorbs.
- Proof sketch for the real schedule (after a few epochs, trips per epoch >> R, so every epoch ends clean):
  (L1) counter automaton per send for any plain tail (helper asked); (L2) a burst S(c) clears to at most one
  defect within O(log c) trips -- the hard part, outcome pattern in burst4.py is not simple; (L3) walking defect;
  (L4) far counter N += 2 per trip with wrap -> zero word, induction over Z; (L5) arrival: finite table per (k, N)
  plus induction over Z; (L6) the far structure forming at the bare row end; (L7) the same for end family (2);
  (L8) schedule arithmetic: trips per epoch >= R + O(log c) from the closed forms.

## L2 solved: the tail is the README's block, and bursts follow the normalisation map (7 Dec, 15:00 UTC)
- scode.py / trv2.py: read the tail lowest-first with 1001 = 0, 1000 = 1, 1011 = 2 and a marked word as the half
  digit h. Then a carry at phase 7 adds exactly 2 (all v < 3^8), and a trip is exactly the block E-send of
  Block.lean: skip zero digits; at the lowest nonzero digit 1 -> h, h -> 0, 2 -> 0 with the number above gaining 4
  (all v < 6561). The row is all zero digits and its end word 1000 is a top digit 1.
- So with v = 3^j u (u not divisible by 3), one or two trips give 3^(j+1) g(u), g(u) = u/3 + 4 if u = 2 mod 3, else
  u/3. A burst of c carries on a clean tail gives v = 2c (burst5/6.py: the clean-up outcome matches the orbit of
  2c under g for all c <= 243 and every 23rd c up to 6000). The walking defect "2 0" is u = 5 (digits 2, 1), the
  fixed point: it moves up one digit per trip.
- NormMap.lean (lean, no imports, checks in a second): every orbit of g reaches 0 or 5 (reach), and below 3^k + 6
  it does so within k + 4 steps (reach_log). So a burst of c carries is cleaned up within about 2 log3(2c) + 8 trips.
- Consequence: the whole near tail is one number v < 3^R under "+2 per carry" and "E per trip"; several walking
  defects are just digits of v. Only the front automaton (helper's Tail.lean) and the far end remain to check.

## L4-L6 and the self-similarity (7 Dec, 15:10 UTC)
- Helper: Tail.lean (sends for any tail, walking defect, row end), TripE.lean (trip = block E-send in the tail coding),
  Far.lean (far trip adds 2, wrap appends a zero word), all kernel, queued. NormMap.lean handed to the helper to fold
  into its next patch (avoids two patches editing check.sh).
- arr3.py (L5): a walking defect arriving at "2 B 0110^Z": for Z >= 8 all 9 phases x all blocks k <= 4 settle to
  the far shape with k' in {k, k-1} (27 cases pass through a block with an inner zero word and then settle to k-1).
  For Z <= 3 many arrivals build a further end counter and row beyond the zero words (a deeper level). No halts.
- form.py (L6): a walking defect reaching the bare row end forms the far shape with k = 4 (N = 14..26) in all 54 cases.
- Self-similarity: py/epochproof.py run() is the same story one level up. Its cleanup is g (T3), the travelling "2 1"
  crosses the Z0 zero words and arrives at the end counter. After the collision: bursts give v = 2c in the tail,
  cleanup by g, the travelling 5 crosses the row and arrives at the far end, whose block counts trips like the end
  counter counts sends.
- L8 margins: before the collision m_w / (trips in epoch w) -> 1 from below (epochproof.py 45: 0.67, 0.63, 0.81,
  0.94, 0.94, 0.97, 0.99, 0.99 for w = 38..45, after a reset of m at the w = 37 arrival); the margin
  trips - m stays positive but is small (a few 1e9 at w ~ 40), so whether the first defect crosses the row within its
  own epoch is a delicate arithmetic question. Not fatal either way: an unfinished walk continues next epoch in the
  same number.

## L7: the second end shape (7 Dec, 15:20 UTC)
- The second shape's front is one fixed word string, 1101 1011 0110 1101, and it never changes (fam2.py).
- In the same tail coding, one carry adds 8 and one E-send makes 8 trips (the walking defect moves 8 words per
  E-send; at the far end N gains 16 per E-send). So it is the first shape's arithmetic with other constants.
- All 2 x 1,630 sends on tails of <= 6 digits (with or without a mark right after the leading 1s and a 0) return in
  B, take no zero word and keep the front. Unlike the 3-word counter, even carries over a mark are safe here.

## Deeper levels
- In arr3.py with Z <= 3, the arrival builds, beyond the zero words, "1101 1^m 0": a one-word end counter and a new
  row, i.e. the level-1 pattern (end counter + digit row) again. So the tape can be read as levels:
  counter, digit row, "2", block, zero words, [next level: counter, row, ...]. The 16 realistic runs never formed a
  second level; the 5,000-epoch stress run did. A full proof would need the levels handled uniformly (induction over
  depth), or a margin argument that arrivals always find >= 8 zero words.

## The far end's shapes (9 Dec, thread "Finish the B-overflow no-halt proof")
- Exact far-end simulator collision/farend/farc.c in the repo patch (copies in /home/user/w were scratch). 70,000 arrivals
  (30k-90k trips apart): four shapes only: plain far counter (70%), counter + digit behind one zero word ("hole"),
  counter + 1011 + up-counting Block number U ("up-counter", gains 6 per overflow, never cleared), and the absorbing
  x4 gadget `1011 t 0110 1101 1011` (each overflow = 4 E-sends beyond; a second end counter E2 forms behind it).
- Margin: settled for the plain shape (lean garr*: <= 4 zero words, any tape beyond; census min 85 at arrivals).
  "Arrivals always find >= 8 zero words" is false for the other shapes, but hole/gadget arrivals need none (harr*, garr4x*).
- DANGER: E-send into `1011 U` halts if U's lowest Block digit is 1 (lean s3halt1..4). Trips add 6 -> U = 0 mod 3 kept;
  9,720 arrivals at U = 0 mod 3 (U < 3^5) keep both trips in C. Need: all U (symbolic high part).
- The up-counter U grows forever: if the shape lasted, U would fill its zero words = a collision one level further out.
- Patch: merge-train/incoming/collision-far-shapes.patch (lean/FarGad.lean, py/far_gadgets.py, collision/farend/).
- Later: upsym.py: arrivals at the up-counter keep U = 0 mod 3 for every U (lazy digits; open branches only runs of 2s).
  Far-end-only model is not closed: some trips return in B (e.g. after `1000 0101 1011`); whole-end runs (rle_far.c,
  300 up-counter starts x 10 epochs) absorb them into x4 gadget shapes, no halt. Next: Lean for runs of 2s + up-counter trip
  rule (E-send into 1011 U: +6 back in C), and a level-1 lemma for B-returning far trips.

## Up-counter for every U, B-trips, the arrival trap (9 Dec evening, thread "Finish the B-overflow lemmas")
- Patch: merge-train/incoming/collision-upcounter-tripb.patch (lean/UpCounter.lean, py/up_counter.py, farend/quick_arrivals.py).
- Correction: E-send into `1011 X` = C-send into X, back out in C. Block overflow at `1011 ds 1011 U`: C returns to the
  top digit's 0111 mark, sends E again, top digit becomes 1 (incC). So +12 to U per overflow, block restarts at 3^(k-1).
  Proved for every U (up_trip_num). Runs of 2s: just asend.
- uarr<i>: arrivals at the up-counter for every U: C-sends then E-sends into U; lowest digit stays 0 (up_sends, ezw).
- B-trips: TripB.row = the row word in front absorbs a B-return (1001 -> 1000, back in C). k=0 shapes sa(3 phases)
  -> sb (B-trip) -> sc (2 phases) -> sd = `1011 0110 1101 1011` absorbing. All trips/arrivals proved.
- TRAP: 19/121 up-counter arrivals leave `1011 t^j 0000 1011`; top word 0000 -> 0110 -> 0001 within ~3^j trips. A
  second arrival in that window halts for 19/80 blocks (tarr<i>, any U). quick_arrivals.py (arrivals every 0..40
  trips): 5/200 halt, all in this window. Real arrivals are an epoch apart -> a proof needs a gap lower bound.
- Free BFS over far prefixes with arbitrary trip/arrival interleaving blows up (650k states, many halts): must use schedule.
- Next: gap bound between arrivals (in trips) from the epoch model; shapes keeping a 0000 digit with U behind;
  blocks > 4 digits (lemmas are per block, need a symbolic-block version like incrU); U growing into the zero words.

## Arrival gap (10 Dec, thread "Finish the B-overflow lemmas")
- lean/Gap.lean: v < 2*3^L kept one level up per g-step (step_bound) and per burst of <= 3^L carries; from clean tail
  front <= L0+t+b (front_le) -> arrivals >= m-2-L0-b trips apart. Rules out the tarr trap (<= 27 trips, k <= 4).
  Up-counter arrivals never lengthen the block (checked on uarr table). gap_check.py: exact trips, margin >= 3.
- Patch: merge-train/incoming/collision-arrival-gap.patch.
- Still informal: "v = 0 right after an arrival, arrivals only with front at top" on the real tape; m stays large;
  blocks > 4 digits; shapes keeping 0000 with U behind; U growing into the zero words (next-level collision).

## When U runs out of zero words (10 Dec 21:55, check-in; scripts in u-overflow/, scratch, need ent.py beside them)
- Plain far counter adds one zero word per block overflow (far_trip: Z + ovf), so when the up-counter shape forms the
  zero words behind U number about (trips so far)/40: billions. U grows like log3(trips) (+12 per 3^(k-1) trips),
  so U reaching the blank needs ~3^Z more trips: a next-level collision, astronomically late.
- If U does reach the blank (ovf.py: U packed against blank, no zero words): its top carry writes a growing run of
  `1100` words (about one per carry); trips stay in C, no halt in 12-trip runs for k = 1..3.
- With arrivals too (ovf2.py: 120 runs, U against blank, arrivals every 60..400 trips, 8 arrivals): 88 fine,
  31 end in a B-trip (absorbed by the row in reality; this model has no row), 1 HALTS: run 110, k = 2, after the k = 0
  gadget `1011 0110 1101 1011` forms and arrivals keep feeding E/C-sends into the `1100/0100/0101/1101` soup beyond U;
  the trip right after the 5th arrival halts in the soup. So the region past an overflowed U is NOT safe in general.
  Whether it matters depends on U ever outgrowing ~billions of zero words, i.e. on the infinite tail of the run.
