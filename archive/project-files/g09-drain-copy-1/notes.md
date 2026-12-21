# 1RB1RA_1LC0RB_1LE0LD_0LB1LD_0RA0LF_---0RE (id 46435): level-map notes (started 13 Nov 2026)

Folder `holdouts/<M>/` in worktree /home/user/wt-a (branch g09-a). Scratch: /tmp/claude-0/g09/work-g09-a.

## Setup (done)
* Checkpoint ("sample"): state B on the first blank cell to the right of the tape (`... B> 0^inf`). Every phase
  visits the right end often (2,315 samples up to step 8.05e6), unlike the left end.
* Level start: a sample `T (01111)^b B> 0^inf` (the final block has just been rewritten as (01111)^b).
  Level = (b, T), T = everything left of the block.
* Real run, first level starts (sample no., b, T):
  14: b=4 | 37: b=12 | 64: b=14, T holds (100)^9 | 277: b=107, T = `0 111 000 1111 0 (01111)^3 0` |
  504: b=114, T holds (011110)^4 0 1 (100)^102 | 2315: b=906, T = P = `0 111 0 11111 0 1111 0` |
  4134: b=910, T = `0 111 0 11111 0 1111 00 1111 00 1 (100)^901 111 000 11111 0`.
  So there are two level starts per "copy" (after the (01111) block is copied, the (010) copy is drained and a second
  rewrite happens).
* Tool: `py/closure.py` = the sibling's closure.py run on the mirrored machine (so right-end samples become left-end
  samples); same recorded assumptions (counts >= lower bounds, a step depending on an unknown count raises, a halt
  raises, cycles re-run with free counts before use).

## Halting condition (exact, by hand from the table)
F halts on 0 and is entered only from E reading 1 (E writes 0, moves left). E is entered from C reading 0 (C writes 1
and moves left, so E reads the cell left of C's) or from F reading 1 (moves right onto the cell E just zeroed, E reads
0: no halt). So the machine halts iff **`0 1 [C on 0]`** occurs: C reads 0, the cell to its left is 1 and the next
one to the left is 0. Not seen in 1.05e15 steps.

## Symbolic closure, first full run (py/closure.py, 59 s; output closure.txt) -- DOES ANY CLASS HALT? NO.
Tapes below are MIRRORED (read right to left for the real tape); head `B>` on the blank left of them.
14 level types, 89 cases pass, 2 fail, no case halts. NOT CLOSED, for the same reason as the sibling 180438:
* 12 types pass for all counts above their lower bounds (b >= 24 for the base type; others see closure.txt).
* Short tails (types 0, 3, 4, 9, 10, 11): b mod 4 picks the next tail, b' = (9/2) b + c: e.g. type 3
  `4k+216 -> 18k+971` (type 0), `4k+217 -> 18k+975` (type 2), `4k+215 -> 18k+967` (3), `4k+218 -> 18k+980` (4).
* type 0 (P = real `0 111 0 11111 0 1111 0 (01111)^b`): b -> type 1 with (b+4, b-5): the copy; type 1 (block (100)^c
  left of the final block): (4k0+r, 4k1+s) -> 18k0+14k1+const, next tail by residues (16 cases).
* type 2: b even -> type 5 (2b+1, m = b/2+1), b odd -> type 6 (2b+1, m): the "split" (doubling) levels.
* types 6 `(01111)^b (011110)^m 0111` and 7 (same with (110011)^m): proved only for the first two values of m
  (m = 110/111, 108/109); beyond, "a phase with no linear cycle": the binary-counter feed phase. Open classes.
No symbolic run met a halt (a halt raises `Halted` and would be listed as FAIL HALT).

## Real run as levels (py/levels.py, closure engine on numbers; mirrored tapes)
level 5: (01111)^906 + P (type 0) | 6: (01111)^910, (100)^901 (type 1) | 7: (01111)^7265 tail `0011110111100 1` (type 2)
| 8: (01111)^14532 (001111)^3634 0 0 111 (type 6, the counter type, m = 3634). The engine is too slow beyond
(a counter level needs ~m increments); later levels from hsim2.

## Counter type 6 with made-up counts: b = 400, m = 1..48 (levels.py 6 400 1 48, 110 s; scratch lev6.txt)
No halt. Every m reaches a next level; b' between 1797 and 2441, not monotone in m (m=13: 2048, m=14: 2441,
m=15: 1862), next tail one of >= 9 shapes, among them two not in the 14 types of the closure run
(`(01111)^b 0 (01111)^3 0 0 1` and `(01111)^b 0 (01111)^3 0011110 00111`). So the outcome depends on the binary
digits of m, as in the sibling; the 14-type list is not the full list once counter levels are followed.

## Real run, later levels (hsim2 + level detector, scratch h3.cpp / lvx.py; b read mid-rewrite, so +-6)
step 8.05e6: b=906, T=P (type 0) | 1.97e7: b=910 with (100)^901 (type 1) | 5.16e8: b=7265 (type 2) |
3.17e9: b=14531 with (110011)^3635 (type 6, counter) | 6.82e10: b~83546, real T = `0 111 00 1111 0 1111 0` (type 4) |
1.39e12: b~375960, T=P (type 0) | 3.37e12: b~375965 with (100)^375959 (type 1) | ... (longer run pending)
Exact values for non-counter levels follow from closure.txt: type 0: (b) -> type 1 (b+4, b-5); type 2 odd b=2k+215
-> type 6 (4k+431, k+110), i.e. 7265 -> (14531, 3635).

## Real run to 1.646e15 steps (570 s, scratch lv2.txt): no halt; levels and types
8.05e6: 906 type 0 | 1.97e7: (910, (100)^901) type 1 | 5.16e8: 7265 type 2 | 3.17e9: (14531, m=3635) type 6 |
6.82e10: ~83546 type 4 | 1.39e12: ~375960 type 0 | 3.37e12: (~375965, (100)^375959) type 1 |
8.85e13: ~3007734 type 2 | 5.43e14: (6015471, m~1503869) type 6 | then inside the counter level at the end.
(b read mid-rewrite: +-6 except where the closure formulas pin it.)
Type sequence so far: 0 1 2 6 4 | 0 1 2 6 ... : the second round repeats the first four types.
**No exact growth cycle of the 65826 kind**: growth is multiplicative (x4.5 on short tails, x8 on type 1, x2 on
type 2, about 4.5 + 5 m/b on the counter type), the next type is picked by b mod 4 / b mod 2 and, after a counter
level, by the digits of m. Whether the type sequence stays periodic is not decided (it would need b mod 4 and the
counter outcome to repeat, which the maps b -> 18k+c do not preserve: 18k + c mod 4 depends on k mod 2).

## Counter type 7 with made-up counts (levels.py 7 400 1 40 300): no halt, b' from 2876 to 4000, not monotone in m.

## Which tail types close, and why not all (answer to item 4)
* Close for all counts above the bounds: types 0-5 and 8-13 of closure.txt (short tails, the copy tail with (100)^c,
  the doubling tail, and their variants with one more `00 1111`). Only four cycles are ever used: copy (1 word per
  visit), drain (28 visits: (100) -4, final +14), split (4 visits: (100) -2, six-cell block +1, final +2) and pour
  (20 visits: (100) -2, final +10).
* Do not close: types 6 and 7 (a block of m six-cell words next to the final block). The zero-split device gets
  through m = base and base+1 and then stops: each further word of the block changes the content of the small
  counter between the blocks, so there is no cycle with constant count steps. Numerically the outcome depends on the
  digits of m (not bounded content; not decoded digit by digit here, unlike the sibling's counter.py).
* Images of counter levels include shapes outside the 14 types, so even the type list is open-ended.

## Lean (check.sh ALL CHECKED, 46 s)
Rules.lean: drain, split, copy (as before). New Visits.lean (py/visits.py): pour1..pour20, the pour cycle visit by
visit, all a, d. Not in Lean: the level map itself, the feed round, the closure cases.

## Not done
* No mutation test of closure.py for this machine (the engine is the sibling's, unchanged except machine, sample
  state and level-start test).
* Exact b at the levels marked "about" (read mid-rewrite); counter content not decoded.
* Assumption list for closure.py is in its docstring; hsim2's: a jump is taken only after the cycle is re-run with
  counts v + T, v >= 0, and never when a step depends on whether a count is 0.
