# Halt hunt: nested ternary counters (16 November 2026)

Machines: b1 = 1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---, b2 = 1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC---,
c1 = 1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB, c2 = 1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD.

Result: no halt found. b1/b2: the first collapse is reproduced exactly; the next collapse is a middle collapse near
4e34 steps (not 1e46) and is not resolved. c1/c2: no new long run (bound stays 1e19; c2 right-end events listed to 1e13).

Code (uncommitted, in the repo working tree, under holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/):
c/msimev.c, py/lawev.py, py/track.py, py/midwin.py, py/rsim.py (unused experiment), data/b1_midwin_l7q3.txt.

## b1 and b2: long accelerated run (16 November 2026)

Goal: jump whole generations and collapses, past the forecast collapse near 10^46 steps. No halt was found, and the
run did not get past the next collapse. That collapse comes earlier than forecast, and it is of a different kind.

New tools (in `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/`, shared by both machines):

* `c/msimev.c` is `c/msim.c` with exact right records. It prints the step count and the tape (as runs of blocks)
  each time the head enters a new rightmost cell in a given set of states. It accepts a run-length start tape
  (`rle:FILE`), so tapes with very long segments can be started directly. Check: all 49 D/F right records up to
  2x10^8 steps agree exactly with the direct simulator, lists and step counts both.
* `py/lawev.py` implements the general event law and parses the msimev records. `py/track.py` alternates between
  the law and reduced exact runs at collapses. `py/midwin.py` is the middle-collapse experiment.
  `py/rsim.py` is a generic recursive-rule prover; it found no rules here (the junction digits keep whole-tape
  signatures from recurring), and nothing below uses it.

Findings:

1. **General law (trusted).** At D/F right records the list is [g, y_1..y_s, c] (generator, segments, end counter),
   and the events cycle birth, drain, drain:
   * birth: [g, y.., c] -> [2*3^(s+4)-28, g-3^(s+1)+1, y_i-3^(j+1), c]
   * drain: [g+2*3^(s+3), y_i-3^(j+1), c-1]

   Here j is the number of segments to the right of y_i. The generator reset at a birth is new; in regime 1 it
   cannot be seen, because g is already 2*3^(s+4)-28 there. At every P event each segment is exactly
   a*3^(j+1)-27, and every event lowers every coefficient a by 1.
2. **The first collapse, reproduced from the law alone (trusted).** `py/track.py` simulates the collapse at P_14
   exactly on reduced tapes with m = 4, 5 and 6 kept segments. It splices the three outcomes into the full list,
   fitting the newborn left entries as A*3^s+B (e.g. 324*3^s-28 and g-2*3^(s+1)+1) and draining the hidden segments
   by E = 10 events. The resulting 18-entry list equals the real list at step 16,989,897,072,297,977,885. Every
   later record in `data/b1_far.txt` and `data/b2_far.txt` matches the spliced list continued by the law (the end
   counter to within 2).
3. **The next collapse is in the middle (event 107).** The law, run on from there, reaches P event 105 with
   coefficients (from the left) 51, 48, ..., 12, 9, 24, **2**, 35, 426, 399, ..., 75. The same holds for both
   machines; only c differs (170 for b1, 47 for b2). At event 107 the segment with a = 2 (j = 15, born at the
   first collapse) goes negative. Its position is 18th of 35, not the right end. The step at that point is about
   0.4654*g^2 with g = 300,189,270,593,998,214, which is about 4x10^34 (heuristic fit). The 10^46 forecast assumed
   that the oldest segment runs out first, and is superseded. For b2 the end counter would run out near event 176,
   so the middle collapse also comes first there.
4. **Middle collapse: unresolved.** `py/midwin.py` runs a window around the dying segment exactly, keeping 3 or 7
   neighbours on its left and 3 on its right, with a canonical generator in front. The 7-neighbour run went 3000 s,
   to 1.15x10^19 steps (`data/b1_midwin_l7q3.txt`). Neither run halted, and neither returned to the law. The
   generator becomes small and irregular, and the left neighbours carry over with coefficients one lower and a
   remainder. New births come with coefficients near 497 that fall by 3 per generation. The right part keeps
   draining as before. A model with the left part cut off is therefore not faithful: the collapse merges the
   generator region, and a real resolution needs the whole tape left of the dying segment, which is about 10^17
   blocks wide. So halting is still undecided, and the run so far is exact only up to the first collapse plus
   its law continuation.

Reproduce: `python3 py/track.py b1 200 /tmp/b1track.log` (it stops at the middle collapse with a note);
`python3 py/midwin.py 7 3 170 3000`.
