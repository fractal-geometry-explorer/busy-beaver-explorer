# Search for a regular invariant (negative, 24 December 2026)

See the section "One nested counter" of `../README.md` for the result.  Files:

* `visits.c`: random tapes, halts per visit to the blank left end.
* `grams.c`, `rgrams.c`: all windows of M cells left (right) of the head along runs of random tapes.
* `g2d.py`: makes an automaton from a set of windows.
* `far.cpp`: given an automaton that reads the tape left of the head, computes the exact set of right-hand sides that
  may lead to a halt and says whether the blank tape is outside it (a proof that the machine does not halt).
* `fate.c`: how often random tapes halt or end in the regular mode (section "Left ends").
* `walk.c`: random tapes all of whose windows are in a set, and how often they halt.
* `packet.c`: one packet through a string, and the search for repeats (library for `py/follow.py`); `plain.c`: plain run of one row, to check it.
* `parity.c`: plain runs of many rows; parity of the right end at all blank checkpoints (for `py/parity.py flip`).
* `strings.c`: plain runs of rows with several strings K or I5 (for `py/strings.py`).
* `inside.py`: the table of `lean/Inside.lean`.
* `gap_halts.cpp`: what random rows behind a gap do after a collapse, on and off the grid.
* `gap_real.cpp`: the same with rows made of the real strings.
* `arrival.c`: in which state the run on blank tape first reaches each new cell.
* `behind.cpp`: random strings behind the real left end and one block; do they halt?
* `pairs.cpp`: all automata with up to N states that read the left side in pairs; is one of them a proof? `./pairs 8 0 4` is the first of four parts, a minute each.

Example: `./grams 20 1000000 128 1 5 9 d > w; ./grams 20 1000000 1 1 0 0 d > b; python3 g2d.py 20 w b | ./far`
