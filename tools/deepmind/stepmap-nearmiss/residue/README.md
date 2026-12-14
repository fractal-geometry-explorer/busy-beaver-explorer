# Is the F05 "blocked" near miss a residue invariant? (brainstorm-50-dec14 item 10)

**Answer: no.** The F05 marker-counter step maps come within one unit of their halting arm `.mD, 1 :: 0 :: _`
tens of thousands of times (seen as `2 :: 0`, [`../README.md`](../README.md)). Item 10 asked whether something modulo a small
number blocks the last unit. On DeepMind's map for `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LB---` (`m013.lean`, the
twin of `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RE---`), nothing does. You can take a real configuration of the run,
change two of its counters by multiples of m, and the exact map then reaches the halting arm. This works for every m
tried (2, 3, 4, 5, 6, 8, 9 and 12). The two changed counters are left above every small threshold, and every counter
keeps its residue mod m.

So no inductive invariant built from counter residues mod m and exact small values can exclude the halt, for any of
these m. The pairs that halt are the ones whose runs x (the left run) and y satisfy x − 5y within a few units of 0.
In the real configuration that value is 148 − 5·37 = −37. That is the drift window of the family README
(`holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---`, "The two rare events": a halt needs a block to run out while
its drift is within about 10 of 0). It is a size condition on a chaotic integer process, and residue classes cannot
express it. FAMILIES.md R01 already says this, from residue screens of the drifts on the block-list map. This folder
shows the same thing on the step map itself.

## Method

1. **Closed-set searches** (all find a path to the halting arm in the abstraction, so none proves anything):
   - `cps.py`: n-gram windows on both stacks (top nL of L, top nR of R, all windows seen anywhere), nL 3 to 6,
     nR 1 to 3, with or without windows seeded from the real run.
   - `rcps.py`: the same on run-length windows, with counts exact below C and otherwise kept mod m.
   - `pds.py`: the left stack exact, by post* saturation (L is a pushdown stack with control mode × abstract R),
     and the right stack as its top runs with counts mod m. With L exact, the witness (`bfsw.py`, a BFS with L exact and of bounded length,
     `python3 bfsw.py m013.lean 3 3 2 6 12`) shows the halt comes from right-hand run lengths that no longer match the left runs the CL/AL
     loop builds from them. The blocking is a relation between counters, not a residue of one counter.
   `leanmap.py` parses the step map's Lean text (arms of `stepMacro` and `stepAL`) into the rule tables these use.
2. **Perturbation test**: `dump13.py 2000000 > c2m.txt` gives the first `mD` configuration after 2·10^6 macro
   steps: `L = 3^768 2 0 2 3^18 2 0^2 3^367 2 0 3^148 2 1 3^37 2 0 3^2 2`, `R = a^75`. `perturb2.py` changes two
   3-runs by m·d1 and m·d2 and runs the exact map (`m13.c`, a C transcription of `m013.lean`, about 10^9 macro
   steps a second) for 3·10^8 macro steps (2·10^9 for the deeper pair). Results are in `results.txt`. For example, with m = 2,
   (148, 37) → (102, 21), (120, 25), (124, 25), (136, 27), (140, 29) and (144, 29) halt, with x − 5y = −3, −5, −1, +1, −5 and −1.
   Changing one run by 2d (|d| ≤ 40), or the right-hand run, never halts in 10^9 steps (418 runs). A halt needs two
   neighbouring runs to come into the window together, as the family pages say ("two merges close together").

## What this means for the eight item-10 machines

`1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RE---`, `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LA---`,
`1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---`, `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1RA---`,
`1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LD---`, `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1LD---`,
`1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0LA---` and `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1LD---` all run on the same
five-state core. Their F-events share the visit law and the drift window (`Family.lean`, `f05_danger.py`). "Locally
blocked" in HALTING_ODDS means the step map's distance measure stays at 1. It does not mean a small-modulus
invariant is waiting to be found. The open question for all of them is still the F05 drift statement: no block runs
out while its drift is within about 10 of 0. Halting odds are unchanged.

## Reproduce

```sh
gcc -O2 -o m13 m13.c
python3 dump13.py 2000000 > c2m.txt
python3 perturb2.py c2m.txt 2 30 300000000 10 13      # m=2, runs 10 and 13 of L (148 and 37): 6 halts
python3 perturb2.py c2m.txt 9 14 2000000000 7 10      # m=9, runs 367 and 148: 7 halts
python3 pds.py m013.lean 3 3 2 6                       # post* search, halting arm reachable in the abstraction
```
