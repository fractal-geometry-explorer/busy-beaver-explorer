# nestsim: nested run-length simulator (runs of runs)

Written for the 66 "interleaved pair-stack" holdouts of DeepMind's cryptids StackReduction catalogue (see
`holdouts/recent-proofs/followup/deepmind-pairstack.md`).

- `nest.py`: the tape is two stacks of items `(word, count)`. A word is a cell (0/1) or a tuple of items, so a word
  can itself contain long runs, e.g. `((10)^893 1 (10)^565 1)^11`. Words are made by folding, which never changes the
  cells: when the items nearest the head repeat (`u u`, u of up to 8 items, equal counts), they become `[u, 2]`, and a
  further copy is absorbed. Crossing a compound word in state q is simulated once on the word alone and memoized.
  If the head leaves on the far side in the same state, a whole run `(X)^n` is crossed in one step, giving `(Y)^n`.
  If the head turns inside the word, one copy is unfolded.
- `nestrule.py`: one-level cycle rules in the style of Ligocki's Quick_Sim. When the head returns to the same
  signature (state, direction, the words of the 10 nearest items per side), the cycle is replayed symbolically: counts
  that changed, or are at least 4, become variables, with minimums tracked for every decrement. A rule is kept only if
  every variable comes back shifted by a constant, the window length is unchanged and the other counts are unchanged.
  It is applied k times at once, with k fixed by the first variable that would drop below its minimum. The constant
  counts are checked before each application.
- `vnest2.py MACHINE MAXSTEPS N`: at N step counts spaced evenly on a log scale up to MAXSTEPS, compares tape, head
  cell and state with a direct C run (`at.c`, compile with `gcc -O2 -o at at.c` in this folder).
- `runn.py MACHINE SECONDS`: depth run.

Trust level: trusted computation (Python). Validated on the 66 pair-stack holdouts with no mismatch at any
checkpoint, to 10^9 steps (27 machines) or 10^8 steps (the rest; on the slowest, only the checkpoints reached
within 300 to 400 s).

Depth after 90 s: 10^7 to 10^11 steps on most of the 66, 10^19.3 on `1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA`.
No halt. That is roughly what a direct C run reaches. The long phases of these machines are bounces whose
iteration counts grow with the tape, and one-level rules do not compress them. Machine-level maps (round maps, class
maps) in the holdout READMEs go much further.
