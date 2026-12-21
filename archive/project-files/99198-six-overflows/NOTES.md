# 99198 (1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE): brainstorm-20-dec08 item 2, 8 December 2026

Thread "Prove overflow cycles keep 1 mod 3 blocks". Repo patch: merge-train/incoming/99198-six-overflows.patch
(README section "Overflows with a run of 6 come back", c/vcycle.c = cyc2.c here, py/sixlaw.py).

## What was found
- The item's statement ("every list of 1 mod 3 blocks cycles to such a list or the bouncer") was already false
  (lean/Counter.lean, 7 Dec). The real open statement (lean/Cycle.lean) is "list map from [1,2,1] never meets an
  overflow with an even run >= 6".
- Regular-language invariants on run lists (SLT n-grams, with odd-before/after bits; token SLT with 2-runs capped
  at K = 1..4): all fail by splicing contexts across long 2-runs (chk2.py, chk3.py). Numeric relations needed.
- Overflow vector V = v0 .. v(k-1) a (list 2^v0 4 2^v1 4 ... 4 2^a). cyc.c: exact RLE list map, one cycle at a time.
  Generic cycle: V -> (D(k+1), v0 - D(k), ..., a - D(0)), D(0)=3, D(j)=2*4^j. Single run-out law: affine in
  t = 4q+s (table in the README section). t = D(j)-1 (last pass) => next overflow has a run 6 ("BAD" in cyc.c).
- An overflow with a 6 is NOT a halt (tm_next returns a list). Overflows with runs up to 14 come back; one-pass
  halts need runs >= 16 then a 2 (e.g. 16 2; (24,4); (12,14,2)), i.e. >= 6 timers of -1.
- Isolated 6 = timer -1; closed-form overflow law (ext2.py / sixlaw.py ovfX), 3,883 random lists agree.
- Perturbation: realA cycle 39 vector with 325 -> 319 at place 2: 6 at cycle 9 (pert319.txt), then normal;
  unperturbed (unpert.txt) has 5 there, no 6. So "never a 6" depends on exact residues and is probably false
  somewhere in the infinite run (each run-out at place j is on its last pass with chance ~1/(2*4^j)).

## Next
- Lean: generate (tools/py/bbtools/symtm.py, like py/overflowlaw.py) the sweep lemma for a block of a single 1
  between blocks 3w+4, extend img_blocks / ovfF / stepL to isolated runs 6; remaining open statement then
  "no overflow with two adjacent -1 timers" (runs >= 8). Further: closed forms for runs 8..14.
- An invariant excluding ~6 adjacent last-pass run-outs would still need residue structure of reachable vectors.

## Lean extension (done, 8 Dec)
SixLaw.lean: overflow_law_runs6 (runs 2/4/6). Cycle.lean stepL uses ovfF6; open case = overflow with run >= 8
(two adjacent -1 timers). check.sh ALL CHECKED, axioms propext+Quot.sound. Patch 99198-six-overflows.patch
regenerated with 2 commits (replaces the 1-commit version). Next idea: sweep lemma for two adjacent single-1
blocks (run 8) and beyond, by the same generator; the halting threshold is run 16.
