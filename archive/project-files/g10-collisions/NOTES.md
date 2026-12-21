# G10 collision kinds (brainstorm-50-dec14 item 6), 14 December 2026

Patch: merge-train/incoming/g10-collision-kinds.patch (one commit on main 5ba7fa46).

## 1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---
- py/collision_census.py: block_sim's accelerated run with an instrumented bounce; segments = cell-by-cell
  stretches between mover lemmas. 29 token kinds to 1.7e74 (last new at 1.3e70). Output: collision_census_1e74.txt.
- py/gen_kinds.py: 2,084 stack-context patterns -> 34 symtm lemmas (lean/Kinds.lean, kernel, axioms propext and
  Quot.sound). Last new lemma at 1.5e20 (`0^inf (01)^(a+2) E> 0 R`). Output: gen_kinds_1e74.txt.
- stack_shapes_1e74.txt: 1,564 stack shapes (counts as 1p/2p/n). They look regular: B 1 M (X n M)* top.
- Open: exhaustiveness = closure of that grammar under a bounce with side conditions on small counts. Count classes
  alone don't close (block_search.py); it needs relations (fuel vs gap), as in the rebuild transducer.

## 1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---
- bad_edge (lean/BadEdge.lean, py/gen_badedge.py): pair at -2 as the zone's last pair, tail (10)^(e+6)(01)^(f+6).
  New anchor (y+6, q+6, e+7) after 10e+8f+10q+2x+6y+271 steps from pass R2 at the bad pair. 6/6 census births match.
  The census's first anchor IS the birth (settles the CAUTION in walls/birth-notes.md).
- young3 (lean/Young.lean, py/gen_young.py): young zone, right of anchor (01)^(a+3) 0 (01)^(b+5) 0 (01)^(c+5) 0 blank.
  New anchor (B+4, a+4, b+3) after 8B+18a+14b+16c+4m+355 steps. 9/9 three-block census births match (anchor + steps).
- Not covered: 15 young-zone births with 5..13 blocks (symbolic run needs a split on the first block: induction over
  the blocks needed), -2 births 731507141 (tail 1010 (01)^6) and 1984778567 (pair after), the nested-zone induction.
- Census tooling used: c/wall_anchors.c to 2e10 (80 s), walls/scratch/inner/dm2.c for tape dumps.

## 14 Dec, later: young zones of any length (machine 2) — done
- `young` in lean/YoungList.lean (py/gen_younglist.py): after blocks (01)^(a+3) 0 (01)^(b+5), young pairs
  `0 (01)^(x+2) 0 (01)^(y+4)` (any list), edge `0 (01)^(e+5) 0`. Passes Y1 (R,F) Y2 (L,B) Y3 (R,A, U=011010) Y4 (L,B);
  turns yrturn1/yrturn2 take the last pair; glue words `0 1` (Y1->Y2), none (Y2->Y3), `0010101` (Y3->Y4), `101` -> in_R2.
  End: HZ (YW W n m) (B+4) (a+4) (b+3), pairs (x+1, y+1) in R2 form, edge rep (e+8) [1,0] 1.
- All 24 census young births fit (3..21 blocks); patch g10-young-zone.patch (on top of g10-collision-kinds).
- Still open for machine 2: births at -2 of other shapes (731507141, 1984778567), nested-zone induction.

## 15 Dec: 1RB0LC_1LA1RF exhaustiveness, piece 1 done, piece 2 (drain end) mapped
- copy_even / copy_odd (lean/Copy.lean, py/gen_copy.py): all six transducer rows; patch g10-copy-one-gap.patch.
  Turns: turnA `L 00110 0 (01)^a+2 E> 0` -> new mover gap a+2; turnB `L 00111 E> 0` -> `L 001010 D>`;
  turnC `L 00110 1 (01)^a+3`, turnD (mover gap a+7 with a 1 left of it), turnE `(01)^x+1 1 E> 0` -> Cfgm false x 3.
- Drain end (fuel f < gap, right block one mover), traced at bounce 620 (step 985,671, shape (131,'0',4,54)):
  1. walkm down to fuel 2, bounce0m to fuel 1 (Cfgm true c (A+3) [1]);
  2. two bounces (symtm, no hypothesis): `Z 00110 (01)^c+2 1 (01)^A+3 00110 01 E>` -> Q1 (A+9) 2 with L = `Z 00110 (01)^c 1`
     (8A+104 steps);
  3. Walk.lean `walk` on Q (bounce1 then walk k);
  4. from Q0 0 (a+8) with that L: bounces each take one pair of the left gap c and add 3 to a run `1 (01)^j 0`
     left of a new fuel mover (the gap a+6, a+4, ... shrinking by 1): a walkm-like phase with a non-standard
     separator `1 (01)^j 0 00110`, not in Lean; needs a bounce family like bounce_m for that word, then the
     S2 transfer start (README: gap f+3 shorter, fuel 2 n_e + 7). Symbolic runs: /tmp/run1.py style, offset a+8.

## Drain end done in all parities (15 Dec, later)
- lean/Drain.lean: drain_even, drain_odd, merge_odd, merge_even (patch g10-drain-end, on top of g10-copy-one-gap).
- The "uncovered" parities are a merge: the walk ends at Q0 1 and one bounce (merge0_gen / merge1_gen:
  Q0 1 (a+2) (cons q (rep c (w0 Z))) -> rep (a+c+5+q) (w0 Z)) folds gap rest + Q + run into the left top mover.
- They occur when the fuel runs out twice in one gap (a drain flips fuel parity). block_sim rule 1.3e6: 7 single-fuel
  run-outs: 5 S1-even, 1 S0-odd (drains), 1 S0-even at bounce 27,028 (merge -> one block M[1551 ..] at 27,348, as the theorem predicts).
- Phase-4 note above is superseded: the refuel is one bounce.
- Next: nesting (fuel runs out with more than one right mover) and un-nesting.

## Nesting done (15 Dec, later still)
- lean/Nest.lean (patch g10-nesting, on top of g10-drain-end): bounce_f1 (fuel 1 -> 0, end1_gen at right end),
  bounce_f0 (fuel 0: ordinary Q bounce, lm0_gen for the empty mover, end0_gen turns mover h into Q1 h 2 background),
  then bounce1/walk and restart_odd_gen / restart_even_gen. Six nest_* theorems (fuel even / odd>=3 / 1, h odd / even).
- Frozen Q is just a Q that took one more ordinary bounce. Real nestings: h >= 124, always a mover g behind h.
- Not covered: h = 1, right block of exactly two movers.
- Next: un-nesting (block_sim rule mode's 'un-nesting' branch: ll == 1, frozen run r copied like a gap).

## Un-nesting done (15 Dec, latest)
- lean/Unnest.lean in patch g10-nesting: copy_even_any/copy_odd_any (copy with anything below the next gap; turnE_any_gen),
  unnest_own1/own0 (even remainder: run -> own gap A+6k+2; outer transfer resumes S2 on m / S0 on m+1),
  unnest_join1/join0 (odd remainder: run+Q+bit+m -> one gap, levels become one block; join0 is a pure tape identity).
- Frozen form: rep r (cons bit (rep m (w0 Y))). Checked vs direct sims (run 25 -> M[11..] 0 2 M[5,29,75]; run 24 -> M[6,29,88,6..]).
- Still open: one-block moments (the bottom: G drains into reservoir), reservoir level changes, whole-tape invariant,
  rare cases (h=1, two-mover right block at nesting, copy with fuel c+2/c+3).

## One-block moments done; boundary f = c+1 started (15 Dec)
- lean/Bottom.lean (patch g10-bottom, 4th in series): res_turn_gen ('0^inf 1 E> 0 R' -> '0^inf 1 0 0 1 1 F> R', 9 steps),
  res_step/res_drain (top gap -> reservoir, +1 one-pair mover at bottom per bounce), res_f1/res_f0, bottom_odd/even.
- Boundary f = c+1 (2 cases: bounce 100 [S1 c1 f2 right 2,34,40], bounce 10,769 [S1 c1617 f1618 right [1618]]).
  Symbolic, c odd, after walkm+bounce0m: Cfgm true 0 A [1] (w0 (rep (x+1) Y)):
    turnC bounce with fuel 1 -> fuel mover gap 0; turnD bounce with fuel 0 -> Q1 (A+?) 2 over the NEW right mover (3g+8),
    with below it w0 (cons true (rep (x+3) (w0 Y))) = a frozen level with run 0 and bit 1 on the left block's next gap.
  Then Q walks the new gap; the restart differs from nest_tail (no mover below, a frozen 1 + gap). Real case 2 ends
  '1' 13 M[386 ..] '0' 2 M[9717 4]. Probe: python3 /tmp/seg2.py 'Y 0 0 1 1 0 (01)^x+3 0 0 1 1 0 1 (01)^a+3 0 0 1 1 0 01 E> 0^inf' 8
- PLAN for the invariant: don't predict numbers; define a grammar of well-formed tapes (0^inf 1, reservoir, frozen levels
  rep r (cons bit (rep m (w0 ..))), active transfer Cfgm / one block) and show every case steps to another well-formed
  tape. Needs ALL boundary cases: fuel f in c-1..c+3 (both parities), h = 1, two-mover right block at a nesting, run 0 frozen.

## 2026-12-16: fuel = gap+1 probe (not proved)
- After the turnD bounce, Q1 walks the frozen run (01)^(a+3) in 8 steps per bounce
  (symbolic, seg2), then reaches `1 0 0 1 1 0 0 1` and walks (01)^(x+3) at about 120 steps per bounce.
- When x runs out, Q enters the next mover of Y. With Y = `0^inf 1 0 0 1 1 0 (01)^7` the walk keeps going,
  but the tape now holds TWO interior `0 0 1 1 0` markers moving together (a nested walker pair).
  None of the Cfgm/Q0/Q1 shapes covers this. The rebuild grammar needs a new form for it before
  this case (and the real instance, ending at '1' 13 M[386..] '0' 2 M[9717 4]) can be proved.
- Status: research-scale, parked. All proved events landed in #923.
