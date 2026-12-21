# F08 zone orbits: attempt to settle them (16 Nov 2026)

Machines: 1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA, 1RB0RB_1LC1RA_1LF0LD_0LE1LD_1RA1LC_---1LA,
1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_---1LA, 1RB1LD_1RC0RC_1LD1RB_1LF0LE_0LA1LE_---1LB.

Outcome: not settled. No proof of non-halting and no halt found.

## What was tried

1. `hl.cpp`: Hashlife-style memoized evaluator of the event cascade of lean/Cascade.lean. Streams (3·2^k sweeps)
   and cell segments are hash-consed binary trees; G(cells, stream) -> (cells', output) is memoized. Checked
   against a naive simulator (`naive.py`) on random words: exit times and types agree.
   On the real Lean states (`state_*.txt`, zone step 3·10^7 from DumpState.lean) it exhausts a 2^28 memo at
   about 2^29.6 sweeps. The new zone cycles through ~2^44 states with no reusable substructure.
2. `ws.cpp`: W_m (the events entering cell m over one period of cells 0..m-1) as hash-consed trees, one cell at a
   time. Node count stays about (events in W_m) × 10 at every depth, e.g. 1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA:
   m=111, 2.2·10^6 events, 4.9·10^7 nodes; 1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_---1LA: m=131, 3.4·10^6 events,
   3.4·10^7 nodes. In other words, the streams don't compress: hash-consing finds no repetition beyond the trivial.

## Why this blocks a decision

* The halt question is whether an F ever leaves the last cell. The old zone is disturbed only once the front
  from the new zone has crossed the stranded block. That takes about 10^730 sweeps for the three machines with a
  9k-letter block (extrapolated), and far longer for 1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_---1LA.
* Reaching that point exactly needs either compressible streams (they aren't, see above) or a closed-form law
  for the cascade (none known; the cascade behaves pseudo-randomly).
* After a reset, the whole growing block (length n, astronomically large) becomes a new stranded block, so the
  question repeats at ever larger scales. A never-halts proof would need an invariant that holds through every
  epoch. Nothing found suggests one exists. Halting is equally consistent with the data.

## Smaller things still possible

* Formalize the two-zone light-cone argument in Lean (the old zone sees the background while the front index at
  its first cell is j). Together with the old-zone-alone runs this gives lower bounds only. The proved front
  index at cell 156 is 42, which is weak.
* A rigorous bound on the front speed would turn the "about 5,100 passes" extrapolation into a theorem and give
  huge no-halt bounds. It would still not decide anything.
