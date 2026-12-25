# End screens

Two measurements on the visits of the head to the ends of the visited tape (item 20 of the 25 December brainstorm). They find
structure that searches for equal whole configurations miss. A measurement is not a proof; `tailpair.cpp` below turns some of them into one.

A **visit** to an end: the head comes within 6 cells of it after having been more than 14 cells away. For each visit the program keeps
the step, the state, the depth of the trip before it, and hashes of the first 16, 32, ..., 32,768 cells counted from the end (above 2,048 only
while visits are at least 20,000 steps apart on average).

- **`repeat`** looks for a period P such that state and cells are the same as P visits earlier, up to the last visit. `held` is how many
  visits in a row satisfy this, `since` the step where the stretch begins, `distinct` the number of different contents in one
  period, `deep` how many of the P trips leave the window (these are where the rest of the tape can interfere), `soft` the best share of
  agreement among the last 4,096 visits for a lag up to 1,024 (to see near-periods with slips).
- **`shadow`** takes all start states of one table (renamed and mirrored to one form) and slides the visits of one run along those of another.
  `late` is the agreement in the later half of the compared visits (the first 65,536 of each run). Two comparisons keep it honest: `self`, a run against itself shifted,
  and `control`, a member against runs of the same table from **unrelated tapes** (three random words, three tapes of its own run
  with the inside rearranged). Agreement that the controls reach too belongs to the table and is no link between the two runs.

## From a shadowing pair to a proof

`tailpair.cpp TABLE START START STEPS` takes two runs of one table and looks for a moment when their tapes are equal except at one end. It then follows every
visit the head can make into the two ends. If both runs always send the head back in one state, and the ends that occur are finitely many once the
cells they share are handed to the common part, the two machines halt together. `tools/lean/TM/MovingShield.lean` is the theorem;
[`holdouts/ray-pair`](../../holdouts/ray-pair/README.md) is the first use.

```
python3 tools/endscreen/run.py shadow 1e10 shadow.jsonl         # about 25 minutes on 4 cores
python3 tools/endscreen/run.py repeat 1e11 repeat.jsonl         # about 3 hours; continues where it stopped
sealed MACHINE L >> sealed.txt                                 # sealed.cpp: is an end safe for every tape further in? about 15 s
endgame MACHINE L 40 40 60                                    # endgame.cpp: exact search at a halting end; SAFE is a proof. pieces.cpp narrows it
python3 tools/endscreen/report.py repeat.jsonl shadow.jsonl sealed.txt > holdouts/END_SCREENS.md
python3 tools/tests/test_endscreen.py
```

Results for the open holdouts (25 December 2026): [`holdouts/END_SCREENS.md`](../../holdouts/END_SCREENS.md).

`ends.h` runs the tape 8 cells at a time away from the ends, about 10^9 steps a second. The test compares it with a cell-by-cell run and
with a plain Python version of the definition.
