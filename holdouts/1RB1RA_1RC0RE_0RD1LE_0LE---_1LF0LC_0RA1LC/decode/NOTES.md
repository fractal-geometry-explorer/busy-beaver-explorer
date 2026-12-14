# Doubling fronts over a list of runs (F09 decode, 14 December 2026)

Everything here is read off simulation from blank tape to 3·10^9 steps (no halt). Nothing is proved.

## The list

Write s = `111010`. At each new leftmost cell (state F) the tape is a list of runs s^m separated by a single `1`,
with a reservoir at the far left and a tail of runs of length 1 at the right end. A few places in the list are
not a plain `1` separator: these are **fronts** (cell words `10`, `1010`, `1110`, `11101`, `1110 1 10`, which
cycle with the phase of the front).

    ./leftrec 1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC 3000000000 2000 | python3 runs.py 111010

## The front law (observed)

A front sits between a run it is building (left, length x) and a run it is consuming (right, length y). Every two
left records it takes one copy of s from y and adds two to x. When y reaches 0 the front steps over the separator
and starts on the next run with x = 0 or 1. So a front passing a run of length m leaves a run of length
**2m + 1** (sometimes 2m) behind it. Example, steps 4,709,861 to 4,775,593:

    54 [front] 3   ->  56 [front] 2  ->  58 [front] 1  ->  60 [front] 0  ->  61 ...
    then on the next run 31:  1 [front] 30  ->  3 [front] 29 -> 5 [front] 28 -> 7 [front] 27 -> ...   (ends at 63)

Starting from runs of 1 at the right end, repeated passes give 3, 7, 15, 31, ..., which is why most runs have
length 2^k − 1 (at 2.9·10^9 steps: 109 runs of 7, 13 of 63, 6 of 127, 2 of 1023). A run that once got +0 instead
of +1 stays off that sequence and keeps doubling: 11 → 23 → 47 → 95 → 191 → 383 → 767 → 1534; 63 → 126;
6 → 13 → 27 → 55. So each run is a binary number written by the fronts that crossed it, one digit per front.

The fronts form a ladder of levels: the front working on runs of length about 2^k advances one run per about 2^(k+1)
left records, half as fast as the front ahead of it, which runs on runs half as long. In the bulk the gap between two
fronts should therefore grow, not shrink. Where fronts do meet is at the right end (where new runs of 1 come in and the
first fronts are born) and when a slow front is overtaken by a newly born one; at 2.89·10^9 steps one such meeting
left `13 1 12 11101 7`, which the law above does not cover.

## Halting

Halting needs D to read a 1, and D is entered only from C reading 0 at a run boundary. The fronts' cycle of words is
where C meets such boundaries. A decision needs: (1) the exact front cycle as symtm rules (one front step = two
left records), (2) the rule at the right end, where fronts are born, (3) the rule when two fronts meet. If no front
meeting produces the D-reads-1 boundary, the list never halts.

## Scripts

- `leftrec.c`: prints the tape at every K-th new leftmost cell.
- `runs.py`: writes a tape as run lengths of a given word (here 111010), with any other cells as literals.

## Front meetings (second pass, 14 December 2026)

Counting fronts (any cell word other than the plain separator `1`, left of the right-end tail) at every 20th left
record to 3·10^9 steps: there are always between 0 and 6, mostly 2 to 4 (counts over 3,560 samples: 0: 236,
1: 239, 2: 890, 3: 1,340, 4: 713, 5: 134, 6: 8). New fronts are born at the left reservoir, and fronts are lost
when one catches another, so the number stays bounded while the list grows.

A front can catch the one ahead because the fronts do not all advance on every left record: a front deep in the
list is reached by fewer sweeps. One meeting, between 2.85·10^9 and 2.95·10^9 steps:

    ... 63 1 63 1  7 [F1] 26 1 39 [F2] 6 1 7 1 7 ...          F1 doubles 31s into 63s, F2 doubles 7s into 15s
    ... 63 1 63 1 63 [F1] 10 1 13 1 12 [F2] 7 1 7 ...         F1 has caught up with F2
    ... 63 1 87 1 27 1 29 1 30 1 31 1 18 1 14 1 15 1 15 ... 15 1 11 [F] 7 1 7 ...

After the meeting one front is left. It goes on doubling the 7s into 15s. Behind it stands a short stretch of
off-sequence runs (87, 27, 29, 30, 18, 14), which later fronts double like any other run. No meeting in this run
brought D onto a 1. The meeting is the step a proof still has to cover: it would need the finitely many ways two
front phases can overlap.

## Proved: 12 trips over run lists of any length (Lean, kernel; 14 December 2026)

`lean/Trips.lean` (written by `py/trips.py` with `bbtools/seqtm.py`, induction over the lists in `lean/Seq.lean`).
From the left end in state F with the tape

    0^inf F> 0 1 [ s^(a+4) 1 ]^ts  s^(c+1) 1 0 s^(b+5) 1 [ s^(d+1) 1 ]^us 1 1 0 0^inf        (s = 111010)

`trip0` ... `trip11` are 12 consecutive trips (left end to left end). Each holds for every list `ts` of runs left of
the front (at least 4 copies each), every list `us` right of it (at least 1 each), and every b, c. They contain the
front step: trip 0 takes one copy from the consumed run (b+5 to b+4), trip 5 crosses the whole tape to the right end
and back, trip 10 takes the third copy. Each trip crosses a whole list with one induction (`seqR`, `seqL'`, ...).

What blocks the next step, closing the cycle into a statement for every number of trips: from trip to trip the
blocks of a list drift by one cell against the run boundaries. After a few trips a block reads s^a 1 s^4 instead of
s^(a+4) 1, so the minimum counts run out (trip 12 with these minimums, trip 25 with a+8). The fix is a Lean lemma
that re-cuts a list: sq (A ∘ B) (t :: ts) X = A t (sq (B ∘ A) ts (B X)). Together with `rep_rotate` and `rep_add`,
it would bring the end of a cycle back to the start shape with c + 2 and b − 1.
