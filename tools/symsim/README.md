# symsim: a symbolic simulator for tapes made of repeated blocks

Written on 24 December 2026 for the twin defect sweepers
`1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA` and `1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_---1RA`
(one machine up to mirror image and start state). It works for any 2-symbol machine given in the usual
`1RB...` notation.

## What it does

A tape is a list of segments: literal cells, or a block `(word)^count`. A count is a number or a linear
expression in named unknowns with lower bounds. The head sits in a literal.

* **Base steps** run the machine inside the literal. Walking off the literal takes one copy of the word from the
  neighbouring block. If that block's count is an unknown, "count >= 1" is recorded as a condition.
* **Block crossing.** If between two requests to the same block the head's literal only gained a part `E` on the far
  side (same state, same literal otherwise, nothing taken from the other side), every further copy does the same,
  so the rest of the block is crossed in one jump and `E^count` is left behind.
* **Local loops.** At every request the shape of a window of R segments around the head is noted (state, side,
  literals, block words, but not the counts). A window shape that comes back is run on its own, with a fresh
  unknown for every count and nothing outside the window. If it returns to the same shape, the changes of the
  counts are a rule that holds in any context for all counts above the recorded bounds. The rule is stored and
  applied as many times as the bounds allow (also for an unknown number of times).
* **Case splits along a real run.** When the unknowns have a witness (the real sizes), each undecided comparison
  is decided by the witness and written down: a lower or upper bound, an equation when a block runs out exactly,
  a residue class when a loop takes two copies at a time, or a linear inequality between two unknowns. The result
  of a run is then a rule `FROM => TO if conditions` that is true for every choice of the unknowns that meets the
  conditions, not only for the real sizes.

Everything is exact. There is no heuristic step in a derived rule; the heuristics only decide which loops are
tried.

## Files

| file | purpose |
|---|---|
| `symsim.py` | the simulator (`Sim`, `Lin`, `blank_sim`) |
| `symload.py` | turn a concrete tape into blocks and load it |
| `tapeat.c` | direct run from the blank tape, prints the tape at a given step (`gcc -O2 -o tapeat tapeat.c`) |
| `check.py` | compares the simulator with `tapeat` (`python3 check.py MACHINE loops 2e5 2e6`) |
| `epi_rules.py` | rules for big episodes along the real run (`python3 epi_rules.py TAPE 100 sym`) |
| `visit_rules.py` | the same for single visits of the slow edge, every count unknown |
| `fuel_run.py` | the front of the tape with an endless comb: only the lattice length and the comb are unknown |
| `prefix_rule.py` | shortest prefix of the tape a rule depends on |
| `onerule.py` | one visit from a tape typed on the command line |
| `rsum.py` | compact view of a rules file: `L(k)` lattice, `C(n)` comb, `S(n)` stretch, `·` literal |

`TAPE` is the output of `tapeat MACHINE STEP`; the runs below start from step 2,833,453,193 of the first twin,
where the head is at the slow edge at the start of a big episode.

## Checks

* Without loops, with block crossings, and with proved loops, the tape agrees with the direct run at every tested
  point (up to 71 million steps from the blank tape).
* The rules found along the real run reproduce the table that the direct near-edge run (`../defectgas/nearprog.c`)
  gave: 248 teeth and a stretch of 757 from a fresh comb, 540 teeth taken, and so on.

## What it found for the twins

Notation: after the slow edge comes a lattice of k periods of 23 cells, then domains: combs `C(n)` (n teeth of
10 cells) and stretches `S(n)` (n times 4 cells).

1. **Every big episode is a rule for all lattice lengths.** All 77 big episodes of the real run that were derived
   hold for every k >= 4. The lattice staircases and return passes are found as loops by the simulator itself.
2. **The rules are affine in the sizes.** Examples (see `data/twins-real-run-rules.txt`):
   * a comb of n >= 541 teeth at the front becomes `C(248) S(757) C(n-540)` and the lattice grows by one period;
   * `C(248) S(s) C(c)` becomes `C(394) S(233) S(s+1421) C(c-797)` for c >= 798;
   * `C(394) S(233) S(s) C(c)` becomes `C(1005) S(s+3611) C(c-1949)` for c >= 1950.
3. **A fixed cycle of 13 episodes, on top of a hierarchy.** With an endless comb behind it
   (`data/twins-fuel-run.txt`) the front runs a cycle of 13 episodes that takes 18,337 teeth from the comb and
   leaves `C(8009) S(26204)`. The comb of 8009 teeth is then itself the fuel for the same cycle; when it runs out,
   a deeper level is created with larger sizes (35,930 teeth after 26 episodes). The structure in front of the
   big comb never repeats, so there is no finite rule table at the level of big episodes.
4. **In the real run the tape collapses again and again.** When the last comb runs out, the cascade reaches the far
   end and the whole tape becomes one comb and one stretch: `C(7870)` after episode 13, `C(39638)` after episode
   26, `C(99082)` after episode 52. Between two collapses the run is the endless-fuel run cut off where the comb
   ends. The machine therefore iterates a map on (comb size, stretch size), in the manner of a Collatz-like map.
5. **Single edge visits.** With every block count unknown, 700 consecutive visits of the slow edge need 111 rules,
   and new rules become rare. Most are short (`L(k) S(3) · C(n)` becomes `L(k-1) S(3) ·28· S(5) C(n-2)` for
   n >= 2). Some visits do long work inside the tape; their rules carry equations between sizes (two blocks that
   run out at the same moment), so a closed system needs these equations as part of the description of the tape.

## What is still missing for a proof

Each derived rule is a proved statement, and none of them halts. A proof that the twins never halt needs a set of
tapes that is closed under the rules, including every case where a block is too small for the rule that takes
from it. Because the hierarchy in point 3 has no bound, such a set cannot be a finite list of shapes with free
sizes; it has to describe the list of domains by a grammar, with the equations of point 5. That is not done.
