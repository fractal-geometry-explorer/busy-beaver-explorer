# Stage-layout lemma (StageChanges) for the 1LE family — working notes (15 Dec 2026)

Thread: "Prove the stage-layout lemma for the 1LE family". Target: `StageChanges` of
holdouts/1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---/lean/StageReduction.lean, then the seven siblings
(the mirror relative 1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB--- is the "Port the stage law to the mirror relative" thread's).

## What is proved (main 5ba7fa4 + PR 913)
- StageChange.lean / StageTrans.lean: class E (given an ordinary unit into the rest), the first crossing in A/D on a
  wide chain, and 35 whole changes of stage (D -2, D -6, A -9, A +2, A over a run of 0 digits) when the nearest left
  units are digits and every item after item 0 is wide (Q >= 2, P >= 3 digits).
- junction0_d0/d1a/d1b: a carry into a junction 0 before a digit 0/1.

## Census (transient60.txt, unc60.txt; stage_change.py transient 60 from ~10^128 events)
73 changes of stage with Z empty and >= 2 items: 50 fit a proved rule (A-9 6, A+2 6, D-2 16, D-6 15, E 7), 23 do not:
- 15 "cell moved otherwise" (A 8, D 7): in nearly all of them a separator is among the three nearest left units, or
  item 0 / item 1 is narrow (Q of 1 digit); the head then crosses the event cell repeatedly (DCDCD..., AA, AAA).
- 7 with an empty word (E with P of item 0 empty 3, E with Q of item 1 empty 3, D -6 with item 0 empty 1).
- 1 other (no crossing seen, shift +27).
Not in this census: changes with Z non-empty or a single item, and events where a carry reaches the end of the left
words (junctions, the top).

## Separators among the nearest units (sep_cases.txt, sepx.py)
stage_trans_gen.run_until with a unit 's' (cells 1010) allowed among the 1-3 nearest left units, D (a = 2, 3) and A:
many cases reach an event with a fixed number of increments; the failures are "left end entered in E/F/A" (the head
goes past the explicit units in a state other than D: needs a deeper explicit window, or a lemma for a separator run)
and "right end read" (needs more of item 0's Q explicit). Next: extend the window adaptively (add units / Q digits on
demand), check each event found against the real run (stage_change.py build/sweep), then generate Lean like
StageTrans.lean.

## Still needed for StageChanges itself
An invariant for every reachable event: left side = units with at most one junction cell, then the top; items of any
width (narrow ones included), at most one half-digit item; and the case split of every change of stage under it.

## Deeper windows (sepdeep.py, sepdeep.txt; 15 Dec, 01:30 UTC)
Adaptive windows up to 7 left units and 6 extra Q digits: 1,149 of 2,112 window cases reach a new event; the other
963 all leave the 7-unit window to the left (in E, F or A), i.e. the walk is unbounded. Only 3 need more Q digits
(D2 1s, D3 0s, D3 1s: narrow-item cases, read past 6 zero Q digits in E).

The unbounded walks: after a separator next to the event cell the head walks left over a run of 0 digits in state E,
7 steps a digit, writing each 100 as 101; the run `100 100 100 ...` becomes `101 101 101 ...`, which read one cell to
the left is `110 110 110`, a run of digits 1 in the shifted alignment. At the first nonzero unit it goes on further
left (F/A/E), so the left words are being incremented in the shifted alignment (this is the junction/realignment of
the README's "settle"). So the missing ingredient is the left-visit law (LVis rows of Stage.lean) in the alignment
one cell off, for the states E/F/A, not more explicit cases. lvisit.py prints the per-unit visit table in the
original alignment: only D gives clean unit rows there (D on 0/1: +1 return in E; D on 2: carry; D on s: carry);
E/F/A do not close on units in that alignment.

Next: (1) compute the unit visit table in the alignments shifted by 1 and 2 cells (units 3 cells + separators 4
cells; find the alignment where E/F/A rows close), (2) if they close, generate Lean rows as for LVis and a walk lemma
for runs of 0 digits / separators, (3) re-run sepdeep with those walks as macro steps.

## 16 Dec: the walks end, and are affine in the run length (walkread.py, zrun.py)
- walkread.py: 300 random separator cases with a long explicit left side (random units, the top, blank): every one
  reaches a new event. The left side read from the new event cell is units up to one junction cell, then the old
  units in the other alignment (or the top): exactly the "at most one junction" shape of the README. `Ev` puts
  everything past the first non-unit into BL, so each of these ends in an `Ev`.
- zrun.py: prefix (s 0, s s, 0 s, s 1, s 2) + k zero digits + a 3-unit tail starting with a nonzero unit, k = 0..12,
  classes D2/D3/A: in 650 of 720 families the event, the increments and the steps are affine in k from k = 3 on, so
  one parametric lemma per family (like walkL/walkR) covers every k. The other 70 have a separator right after the run
  and walk on: blocks `s 0^k` repeat, so the lemma must be over a list of zero-run lengths (an induction over blocks).
Plan: (1) find the per-zero-digit step of the walk (E, 7 steps, 100 -> 101) and the per-block step for `s 0^k`, as
Lean lemmas by induction (pattern of walkL in StageChange.lean); (2) generate the end pieces for each tail as rfl rows;
(3) compose into change_* theorems like StageTrans.lean.

## 21 Dec: the left walk is a finite automaton; E walk proved in Lean
- Lean 4.34.0 installed with `scripts/setup-lean.sh`; the 1LE folder's `lean/check.sh` passes (ALL CHECKED, 86 s).
- The zero-run case (class A, d0 = 0) is already in StageTrans.lean via `walkL`/`walkR` (`change_Ap2_0_xy`): the
  "7 steps a digit" walk of the 16 Dec notes is `walkL` (A on 1, left `rep [0,0,1]`).
- symwalk.py: symbolic run with zero runs of any length (Rep blocks, walkL/walkR as macro steps, peel otherwise,
  linc at `rest` in D, branch on the next unit Z/1/2/s/top elsewhere).  With it, all zero runs close; what still
  leaves the window to the left is a walk over the left words.
- walk_automaton.txt (states at each unit boundary, from symwalk with up to 7 units): the walk is the automaton
    E00/E001: 0-run -> E, s -> E, 1 -> F010, 2 -> A110, top -> event
    A110 / F010: 1, 2, top -> event; s -> E001 (or event); 0-run -> D000/D001 (or event, depends on the length)
    D000 / D001: everything -> event
  i.e. E passes any run of digits 0 and separators; the walk ends within two units after the first 1 or 2 unless
  a separator follows (then E again).
- crosstab.py / crosstab.txt: exact crossings from E with `00` at the head: d0 7 steps -> E leaving 101, sep 4 steps
  -> E leaving 1000, d1 3 steps -> F, d2 11 steps -> A.  These four rows and the induction are in **LeftWalk.lean**
  (`ew_d0`, `ew_sep`, `ew_d1`, `ew_d2`, `ewalk` over any `ws` of digits 0 and separators, trail `wins ws X`);
  checked with the 1LE files (not in the repo yet; copy in this folder).
- rightwalk.py: after the walk ends at 1/2 the head goes back right only into the nearest trail block (the last unit
  crossed), then an event or a short return left: the end pieces are finite (last walked unit, end digit, next <= 3
  units), with the rest of the trail opaque.
Next: (1) end pieces as rfl rows with `wins ws' X` opaque (needs `wins_append`), and the A110/F010 + s rows with
their real right context (the trail) so the walk can resume (an induction over blocks `(0|s)* (1|2) s`);
(2) the entry from the event into the E walk for each class (explicit transients, some through walkL);
(3) compose into change_* theorems; then the invariant.
- Caveat (boundaries.py / boundaries.txt, explicit runs with the state each time the head stands on a unit's 0 cell):
  the real runs from the event are not one left pass.  E.g. D2 with units 0 s 0 s 1 1 1 visits boundaries
  0,1,2,2,3,2,1,1,2,3,3,4,5,4,4,5,5,6,5: two units left, one back.  The E-walk rows are exact, but the entry into the
  walk and the returns right between E stretches still need their own rows; check the automaton of
  walk_automaton.txt against these runs before generating end pieces.
