# Draft rule table: `1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F02. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A binary counter written twice, mirrored about a fixed cell, counts from 1 to 2^w - 1, then the right end block grows by 4 and it restarts one bit wider; slower counters on the left are driven by its carries. Increment rules proved in Lean; halting open. Accelerated run: no halt in 2.97e10 steps.

**Why a rule table is or is not there yet.** At 10^9 steps the 128 visits to the tape ends show 62 different kinds of change (18 of them first seen in the second half); the 10 most common cover only 58%. A visit often changes the tape far from the end the head came from (42% of visits change a word in the far half; median 4 words changed, 90th percentile 12): the interior is rewritten all the time, as in a gas of moving defects, not only at the ends. The accelerated run (setting 6b, about 10^6 steps) gave too few end visits to compare.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 130 of 130 visits (from step 1). **Verdict: scattered** (many kinds of change, none dominant). Kinds: 62 in 128 consecutive same-side pairs; top 5 cover 48%, top 10 58%, kinds seen 3 or more times 53%. Cells not in repeated words: 5.3%.

Words: `a = 1`, `b = 10`, `c = 1011`, `d = 111111111010`, `e = 111011111111`

Last tape (from the left): `b^6 d^4 b^3 a^13 0 a^49 0 a^101 0100`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 41 | R F→F | N3 a | at N2: `0 b^* 0` → `0100` | x0 at N3 → x0 + 4 | 22 |
| 2 | 10 | R F→F | N4 b, N3 a | at N0: `0100` → `0 b^* 0` | x0 at N4 → x0 − 2; x1 at N3 → x1 + 4; z0 → 2 | 106, 218, 442, … |
| 3 | 4 | L F→B | N5 b | at N0: `a^* 0 b^* a^* 0` → `∅` | x0 at N5 → ? (Δ 10..30) | 50, 110, 170 |
| 4 | 4 | L F→B | N2 b, N3 a | at N0: `a^* 0` → `∅` | x0 at N2 → x0 + 4; x1 at N3 → x1 − 3 | 86, 146, 170 |
| 5 | 3 | L C→B | N2 b, F2 a | at N0: `a^* 0` → `∅` | x0 at N2 → x0 + 2; x1 at F2 → x1 + 4 | 1891, 1840437, 117620757 |
| 6 | 3 | R F→F | F0 a | at N0: `0100` → `0 b^* 0` | x0 at F0 → x0 + 1; z0 → 2 | 3728, 3680820, 235241460 |
| 7 | 3 | L B→F | N0 b, F2 a | at N0: `∅` → `a^* 0` | x0 at N0 → x0 − 1; x1 at F2 → x1 + 4; z0 → 2 | 3755, 3680847, 235241487 |
| 8 | 2 | L F→B | none | at N0: `a^* 0 b^* a^*` → `b^*` | z0 → ? (7..11) | 38, 62 |
| 9 | 2 | R F→F | N1 b | at N0: `0` → `a^* 0100` | x0 at N1 → x0 − 3; z0 → 5 | 22 |
| 10 | 2 | R F→F | N2 b | at N0: `0100` → `0 a^* 0 b^* 0` | x0 at N2 → x0 − 3; z0 → 5; z1 → 2 | 50 |

Accelerated run: too few events (setting 6b, 10^6 steps).

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB` and `python3 tools/ruledraft/deepview.py 1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB`.
