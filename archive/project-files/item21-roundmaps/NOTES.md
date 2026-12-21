# Item 21 (leads-50-20261207): prove the fitted round maps — thread notes

## Done (7 Dec 2026)
- 1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA: full stack map + halts_iff proved (lean/StackRules.lean, Stack.lean,
  Sweep.lean, Orbit.lean; py/stackrules.py). Raw fallback via FCfg for small shapes; s0 = A(103) (kernel decide,
  36,757 steps). GMP module tools/sweep/maps/m_1RB0RF_0LC1RE_ZZZ1LD_1LE0LB_0RF0LD_1RD1RA.py, difftest 0 mismatches.
  Run: 6,841,280 rounds, 1,873,174 bits, no halt (m55875/run/m3.json checkpoint, run1.log).
- 1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC: already had deepmind_halts_iff (lean/DMMap.lean); board fixed;
  py/dmorbit.py 3e9 iterations, no A(a,a).
- Patch queued: merge-train/incoming/item21-stack-map-55875.patch (1 commit on main 892e8283).
- Copies of the Lean files: item21-roundmaps/m55875/. Scratch tools: item21-roundmaps/scratch-work/ (+ mr/:
  macrorun.py, stackgen.py, trym.py, upto.py = symtm run-to-regex helper).

## Method that worked (reuse for the sibling)
1. Find the phase structure with concrete traces, then symtm `upto.py START REGEX` to get each fixed piece as a
   symbolic rule (`prove(M, name, start, end, rotate=True, max_seg=20)` in a py/*rules.py generator).
2. Represent what a sweep leaves behind as a token list (`tk : List Bool → Tape → Tape`), prove the return phase
   by induction over the token list, and compute results from token COUNTS only.
3. Map `next` on an inductive State with a `raw (c : FCfg St)` fallback (`rawNext`, `lands_raw` via
   FCfg.step_eq) so halts_iff needs no domain invariant; start the orbit after the small early states.

## Next: 1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA (sibling: B0 = 1LC and A1 = 1RE differ, so different dynamics)
- Tape at left end: E> 0 1 a^x0 110 a^x1 110 ... 110 a^xk, a = 01. README has the closed-form round for large
  blocks and drainS/drainSD (lists of middle blocks, seqtm) already in lean/Rules.lean.
- To do: sweep rules (carry through blocks, parity split), group ends/merges in the drains, return to left end,
  the map on lists with raw fallback, halts_iff, GMP module.

## Sibling findings so far (7 Dec, symbolic runs with mr/upto.py START REGEX M2)
Notation a = 01, b = 0111, M = 0110101 (the sweep marker, head D> right of it), lists [x0, ..., xk].
- The closed form of py/roundmap.py fails on ~19% of orbit rounds (blocks 0 and 2 passing the carry, block 3
  stopping it; first 20,000 rounds: 1485x block0@1, 1031x block2@1, 554x block3@1, 471x block0@2, ...). So small
  blocks must be in the structured map; a raw fallback can only cover rare/early shapes.
- First block odd: `0^inf E> 0 1 (0101)^x+2 0 1 1 1 0 R` -> `0^inf (0111)^x+2 0 1 1 0 1 0 1 D> R` (4x+21 steps),
  i.e. a^(2x+5) 110 R -> b^(x+2) M D> R.
- First block even: `0^inf E> 0 1 (0101)^x+2 1 1 0 R` -> `0^inf (0111)^x+1 0 1 0 1 0 1 0 1 0 F> R` (stop).
- Pass, later even block x = 2y+6 (also holds for x = 4, 2 with y = -1, -2):
  `L 0111 0110101 D> (0101)^y+3 1 1 0 R` -> `L 0 1 0 1 1 0 1 0 1 0 1 0 (1110)^y+2 1 1 0 1 0 1 D> R`,
  i.e. L b M D> a^x 110 R -> L a^2 1 a^3 b^(x/2-1) M D> R (borrows the b just left of M).
- Stop, later odd block: `L 0111 0110101 D> (0101)^y+3 0 1 1 1 0 R` -> `... (1110)^y+2 1 0 1 0 1 0 1 0 F> R`.
- Empty block: `L b b M D> 110 R` -> `L b b 0110101 011 B> R` (5 steps): a different marker (B), continue from there.
- When no b is directly left of M (after a block 2), the pass borrows the nearest b further left, crossing the
  b-less segments: `L b a^2 1 a^3 M D> a^(2y+6) 110 R` -> `L a^3 1 a^4 1 a^3 b^(y+2) M D> R`.
- Drains (already proved, lean/Rules.lean drainS/drainSD): one trip per b, last group first; group ends merge
  (`a^3 b^0 a^p` -> `a^4 11 a^(p-..)`), see tr.py traces in scratch m2/.
Plan: describe the left tape after the sweep as a token list (a, b, 1), prove the sweep as marker crossings
(with the borrow as a seqtm-style crossing of b-less segments), the drains by induction over groups, and the
return; map on lists with raw fallback; halts_iff.
- KEY INSIGHT (bits.py in scratch-work/m2): the sweep's net effect on the bits is local. Inside a carried block
  every pair 0101 -> 0111 (flip the third bit), and around each separator there is a short fixed patch
  (+-+-+-...). So the sweep is a left-to-right local rewrite with bounded context; the "borrow" is just the patch
  before a separator reaching back into the previous block (and across a block of 0 or 2, which is shorter than
  the patch). Idea: prove the sweep as marker crossings of (block parity class, separator) units with a bounded
  look-behind, not as group arithmetic.

## 1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA: phase model (7 Dec, later)
- Gave up on a generic learned token engine (representation drift; needs canonicalisation proofs). Instead a
  hand-designed phase map: m4905/model.py (states A/S/B/F/R/T over segs = (patch, b-count) and block tuples),
  every transition one symbolic rule (strings found with scratch-work/mr/upto.py, M2). m4905/check.py verifies a
  model step by simulating from enc(s) to enc(step(s)) (translation invariant).
- t1.py: 297 sampled orbit rounds (blocks cut to 20) pass step by step. orb2.py: the model orbit from (7,) matches
  roundmap.nxt for 3000 rounds and runs 20000 rounds without Stuck (~7 map steps per round).
- Next: Lean. Rules via symtm (start/end strings in model.enc form), map with raw fallback, halts_iff, GMP module.

## 1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA: DONE (7 Dec)
- halts_iff proved: lean/MapDefs.lean, MapRules.lean (py/maprules.py, 29 rules), MapTrip.lean (generic drain trip by
  induction over blocks: pieces p_dsep/p_dsep1/p_turn/p_fsep/p_fsep1 with abstract contexts; per-length symtm trips
  were far too slow to compile), Map.lean (State A/S/B/F/R/T/raw, lists nearest-first, `split`-based proofs,
  map_simp macro). Copies in m4905/lean/. Start A [7] at step 120.
- Lesson: never put a non-recursive def (rtail) in simp only — it delta-unfolds to a match and loops; use eq lemmas.
- GMP module tools/sweep/maps/m_1RB1RE_..., difftest 0; direct check (scratch dcheck.py) 185 states; A-states equal
  model.py for 20,000 rounds. Run: m4905/run/m2.json, run1.log.
