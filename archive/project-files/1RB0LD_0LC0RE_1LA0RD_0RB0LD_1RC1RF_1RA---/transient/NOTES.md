# Overflow transient (thread "Bound long-P2 overflow transients", 9 Dec)

Patch: merge-train/incoming/122751-transient.patch (c/transient.c, py/transient/, lean/Cascade.lean, README section
"The overflow transient, cell by cell"). Input: preov_5.4e279.txt here (= py/preov.py on the no111-far gen 12
state.pkl; the far2 job with 2,354 overflows was deleted 8 Dec).

## Facts
- settle.c's 1.5M case (k=327) = one extra 1 81 cells deep behind a P; with WF grammar 60 deep all 471 settle
  <= 39,226 steps (median 2,615), all 56 LP2 before. 7 extra-1 (4 behind P, 3 between d2 digits), 2 unexplained (li 168, 374).
- Far end: head first passes the left end in A with 010101 at the 6 leftmost cells (471/471): A onto blank answers B.
- Cascade crossing table (xall.py, 90 cleanly parsed): d2 ones pass B, d1 ones pass C, d0 ones pass D (C-call);
  M/X1/X2/P 3-15 patterns; engine reached in B 78, C 10, A 1, D 1.
- Digits change kind in the cascade: d1 ones -> d2 zeros, d2 ones -> d1 zeros, d0 ones -> wbrk (Cascade.lean).
- Right: one slipped cell (0 before 110 / 1 before 011 / 0 before 010), 3..51 cells from engine, seen in 200/471;
  ends as an x2 block (k=432: 0->1 at 1st carry with the LP2, '1 110'->'1010' at the 2nd). 53/56 LP2 = carry into it.
- Caveat: fronts.py uses the engine cell where transient.c settled; during some transients the engine sits elsewhere
  (busiest-C cell differs by up to ~40: scratch/eng.c), so slip positions are approximate; the 3 LP2s not at the slip
  (k=123, 246, 335) may be that.

## Next (the proof plan in the README)
1. Break rules for M, X1, X2, P and the engine from resp.py / cascade table, generated like ChainRules (CGen in
   py/transient/cascade.py already handles plain Call hypotheses with any states).
2. Call rules for the slipped cell incl. the LP2 excursion (3 Q0 calls into: wrapped low digits, engine, reset chain).
3. Race: 3*3^d (d digits before slip) < room of reset chain, for every overflow.

## Part 2 (coordinator: keep going), patch refreshed to 3 commits
- Race: 3*3^d (d <= rel/3) vs calls-to-left-end at all 56 LP2: worst 5e-4 (k=7, d=5 vs 1.47e6). room 1.0 at all.
- All 56 LP2 windows have cells a-4..a+3 = 1101|0|110; head back on a in C after 64..17,492 steps (lp2back.py).
- harvest.py: 75 distinct single-region calls in the 90 cascades; mutate.py (random digit-run lengths, 450 copies,
  MAXT=200000) adds 2 -> 77, all proved in lean/CascadeFacts.lean (cascade_facts.py; CGen handles chained Call hyps).
- rharvest.py: 61 right-side region calls during transients (slip 0: C -> A in 1 step, becomes 1; slip 1: C, D>D B>C, A).
  Not in Lean yet: needs RCall facts with chained hypotheses (mirror of CGen) -- next.
- Missing for a proof: (a) all-ones chain of any shape only produces the 77 rules (needs a symbolic behaviour
  composition over WF region words, not sampling); (b) engine reaction + right-side facts as a general statement.

## Part 3 (patch now 4 commits)
- lean/RightFacts.lean: all 61 right-side region calls (right_facts.py, mirror generator; ALL CHECKED).
- synth.py: random all-ones WF chains -> 132 / 141 distinct single-region calls (vs 77), 19 new in batch 2: no closure
  as a rule list. No halt in 776 synthetic overflows.
- Next idea: regions as transducers (answers-in -> answers-out), compute behaviour classes of suffixes restricted to
  run-shaped chains (oldest unit at the far end); or restrict synth to the unit grammar + real end shapes and see if
  it closes there.
- synth_unit.py (all-ones, unit grammar, oldest-unit far end): 16 distinct calls per batch of 300, closes (2 new vs run,
  added: 79 rules). Real overflow chains have 0 digits past multipliers -> next: synth with chains that need exactly
  one call to overflow (absorbC passes 1 off the end) rather than all ones. Patch: 5 commits.
- synth_carry.py (random digits, one call overflows): 109/121 calls, 32 then 19 new: no closure as a list. Patch 6 commits. Next: transducer/behaviour-class formulation.

## Part 4 (patch 7 commits): re-typing
- ncalls.py: calls per region in a cascade unbounded (27 run, 179 synth) -> no bounded signatures.
- heal.py: at a region's first out-of-protocol answer, the tape behind parses as a WF chain whose protocol that answer
  fits: 38,390 / 43,053 (with EXTRA brk word '0010' in Q0). Remaining 4,663: D answers where a former M is now 1010
  next to a P (SHOW=1 li 16). Next: give that shape a reading -> finite re-typing table -> Lean transducer.
- heal.py EXTRA brk(0->0)+Mr 1010(0->2): all 43,053 parse. Q0d = (D->B, C->D); ReType.lean rd_brk/rd_one/rd_mr. Next: full re-typing table + chain_n-style composition; engine answer to Q0d. Patch 8 commits.

## Part 5 (9 Dec): re-typing table in Lean, tchain_n
- table_lean.py now uses chain.py Gen (Gen handles 'Q0d' inst kind); ReTable.lean: 19 rows / 29 rules, full protocols (Q0, Q1 alternatives case-split; Q0d plain). All generate without SimError.
- rechain.py -> ReChain.lean: TReg (one ctor per row), ty/nx (0,1,2,3=Q0d), carry/upd/enc, tdigit_n (different protocol behind), treg_n, tchain_n, Reg.tr embedding. Kernel, ALL CHECKED.
- heal_table.py (table grammar, (call,answer) pair check; call = state on stepping onto region edge = tr[2]): 42,440/43,053 fit. 613 don't: M C->F 101, M C->C 96, X2 A->D (no Q1 parse) 103, P A->A 79, X2 A->A 78, X1 A->E 78, P A->D 76, P D->A 1, X2 D->D 1. All late: far tape = 1010 then runs of 0010. results/retype_table_5.4e279.txt.
- Earlier heal.py only checked answer letter, not call; README corrected.
- Next: the 613 non-protocol calls (fifth protocol? far end end_a acts like Q1 A->B), engine answer to Q0d chain.
- Patch 9 commits on 6275d2ed.
- 613 non-table calls: all sweep to exactly lo-2 (2 cells past left end) and back, <=4.67 steps/cell, 89 overflows, max 16 per overflow. sweeps.py, results/sweeps_5.4e279.txt.
- #875 landed only the first 2 commits of the transient patch (machine dir = d65250fc). Rebased the other 8 onto a6944221 as incoming/122751-retype-table.patch.
