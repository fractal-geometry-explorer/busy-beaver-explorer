# The ray pair halts together

**Result.** `1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE` (X) halts from blank tape if and only if `1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD` (Y) does. Lean, kernel only:

```lean
theorem RayPair.halts_iff : H111043.HaltsFromBlank ↔ H78071.HaltsFromBlank
```

The two holdouts are one open question. Neither machine is decided.

## Why it holds

Rename X's states A, B, C, D, E, F to E, F, A, B, C, D and its table is Y's; Y starts in X's state C. So the question is about one table
started in two states.

After 1,005 steps of X and 3,095 steps of Y the two tapes are the same, head and state included, except at the left end:

    X:                                                      1101010101010100001010 | common part
    Y:  11010101010101010101010101010100001010101010101010101010101010101010101010 | common part

The table crosses alternating cells `1010...` in cycles of 4 cells going right and 2 going left, and what
happens at a *wall* (two equal neighbours) depends only on the phase in which the head arrives. Y's end is X's with two alternating stretches longer, by
36 and by 16 cells. Both are multiples of 4, so every wall is met in the same phase in both runs.

The proof does not use this picture. It follows the two ends through every visit the head can make from the right, in either state (E, F) that a left
move enters. Each visit sends the head back in the same state in both runs. The ends grow, so the list of ends would never close; but each visit leaves
more cells next to the cut that the two ends share. These are handed to the common part, beyond 5 cells. Then only
**nine pairs of ends** occur, and 18 visits (at most 347 steps each) are checked by `decide`. Nothing is assumed about the common part.

## Files

- `lean/Pair.lean`: the nine pairs, the two starts, `halts_iff`. Written by `py/pair.py`.
- `lean/M111043.lean`, `lean/M78071.lean`: the two tables, as in the machines' own folders.
- `../../tools/lean/TM/MovingShield.lean`: the argument for any machine (`halts_iff_of_check`).
- `../../tools/endscreen/tailpair.cpp`: finds the list. Run on all pairs of the 608 holdouts that share a table (130 tables, 298 pairs,
  arrivals at an end in the first 3·10^8 steps, up to 500 per run), it found this pair and the F09 pair of [EQUIVALENCES.md](../EQUIVALENCES.md) (already proved in
  another way; here two pairs of ends are enough), no others. No open machine was tied to a decided one.

```sh
holdouts/ray-pair/lean/check.sh
python3 holdouts/ray-pair/py/pair.py | diff - holdouts/ray-pair/lean/Pair.lean
```
