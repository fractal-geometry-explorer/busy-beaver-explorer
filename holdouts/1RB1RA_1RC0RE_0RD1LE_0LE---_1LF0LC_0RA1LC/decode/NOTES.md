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

## Proved: 25 trips over run lists of any length (Lean, kernel; 14-15 December 2026)

`lean/Trips.lean` (written by `py/trips.py` with `bbtools/seqtm.py`, induction over the lists in `lean/Seq.lean`).
From the left end in state F with the tape

    0^inf F> 0 1 [ s^(a+4) 1 ]^ts  s^(c+1) 1 0 s^(b+5) 1 [ s^(d+1) 1 ]^us 1 1 0 0^inf        (s = 111010)

`trip0` ... `trip24` are 25 consecutive trips (minimum 8 copies; 12 trips with minimum 4 before 15 December) (left end to left end). Each holds for every list `ts` of runs left of
the front (at least 4 copies each), every list `us` right of it (at least 1 each), and every b, c. They contain the
front step: trip 0 takes one copy from the consumed run (b+5 to b+4), trip 5 crosses the whole tape to the right end
and back, trip 10 takes the third copy. Each trip crosses a whole list with one induction (`seqR`, `seqL'`, ...).

What blocks the next step, closing the cycle into a statement for every number of trips: from trip to trip the
blocks of a list drift by one cell against the run boundaries. After a few trips a block reads s^a 1 s^4 instead of
s^(a+4) 1, so the minimum counts run out (trip 12 with these minimums, trip 25 with a+8). The fix is a Lean lemma
that re-cuts a list: sq (A ∘ B) (t :: ts) X = A t (sq (B ∘ A) ts (B X)). Together with `rep_rotate` and `rep_add`,
it would bring the end of a cycle back to the start shape with c + 2 and b − 1.

## Closing the cycle: the re-cut lemma and what is still missing (15 December 2026)

`lean/Recut.lean` (kernel) proves the re-cut of a list of blocks:
`sq (fun a Y => A a (B Y)) (t :: ts) X = A t (sq (fun a Y => B (A a Y)) ts (B X))`, and the same for `sqr` with
`ts ++ [t]`. This is the step that lets the bookkeeping follow the drift of the run boundaries.

The cycle, from a realistic start (records of a concrete run from `0 1 s^20 1 s^25 1 s^30 1 s^11 1110 s 10 s^40 1 (s 1)^4 110`):
every 4 left records (about 10 trips) the shape `01010 s^x 1 [list] s^c 1110 s 10 s^b 1 (s 1)^u 1110` comes back
with x − 2, c + 4, b − 2, u + 1. Symbolically (`seqtm`), the trips go in a phase of 5 (states E, F, C, E, F at the
left end). The left reservoir grows by one word every 5 trips and rotates through the 6 rotations of 111010, so the
literal prefix returns to the same rotation only after 30 trips. Over the same 30 trips each block of the list `ts`
drifts by about 12 cells.

Two tool gaps stop a cycle theorem:
1. `seqtm` cannot re-cut a list (nor re-bracket a repeat) between moves. A trip fails as soon as the drifted blocks
   no longer cross in one state. The engine needs a "re-cut" move whose Lean proof is `sq_recut`/`sqr_recut` plus
   `rep_rotate`/`rep_add` on the block bodies, and a case split for an empty list.
2. Large minimum counts are expensive in Lean. With `rep (a+K)` in a block the check of the one-block lemma grows
   fast with K: K = 4 takes 2 s, K = 8 does not finish in 5 minutes. Generalizing the repeat before `rfl` did not
   help, so the cost is elsewhere in the generated proof (probably `cross_r` at count `a + K`, or the final
   `steps_congr`). With re-cuts in the engine, small K should be enough, since each re-cut restores the counts.

### Update, 15 December 2026: Gap 2 fixed; the cycle is not a single period

**The Lean cost is fixed.** The kernel timed out when `cross_r` was applied directly at a count like `a + 8`. The
same crossing proved for a generic count `n` and then instantiated takes under a second. `bbtools/symtm.py` now
does this for every crossing (`have gK : ∀ n L R, ...` and then `gK (count) L R`). With the change, 25 trips with
minimum 8 check in about 30 seconds, and the regenerated sweeps of `1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA` check
unchanged.

**What the cycle looks like** (`seqtm` from the realistic start
`0^inf F> 0 1 0 1 0 s^(x+12) 1 [s^(a+16) 1]^ts s^(c+1) 1110 s 10 s^(b+12) 1 (1110101)^(u+3) 1110`, expanded with
concrete values and compared run by run). The left part and the front come back to the same run pattern every 10
trips (trips 9, 19, 29): x − 2, c + 4, b − 2, and every run of ts the same. Each block of ts is then written with its
boundary moved (`(110101)^(a+13)` followed by 19 literal cells), and `sq_recut` with `rep_rotate` and
`rep_add` is the identity that turns that back into `[s^(a+16) 1]`. **The right end does not come back.**
The region `(1110101)^u` of runs of length 1 is rewritten a little more on every full trip (at trips 9, 19, 29
and 39 the last 40 cells all differ). That is a second front, working at the right end at its own rate. So the
whole tape has no common period: two fronts moving at different speeds never come back to the same relative
position.

**So a proof has to be compositional.** Write one lemma per region of the tape, each for a head that arrives from
one side in a given state and phase:
1. the left-end turn with the reservoir;
2. the list (`seqtm` already does this, with `sq_recut` to re-align);
3. the middle front, phase by phase;
4. the right-end front and the turn there.

A trip is then a chain of these lemmas, and each region keeps its own counter and phase. The right-end front is
the part not yet looked at. Measure its period in full trips and its words, then write the region lemmas as
symbolic rules with contexts on both sides. This is the next step, and it is still days of work.
