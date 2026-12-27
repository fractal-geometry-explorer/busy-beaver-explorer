# Draft rule table: `1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F07. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A marker 0 drifts left through a long alternating sea while a counter at the left end, written in pieces 1110, counts the sweeps; when the marker reaches the far end the sea is reset, a little longer.

**Why a rule table is or is not there yet.** At 10^9 steps the 1480 visits to the tape ends show 737 different kinds of change (313 of them first seen in the second half); the 10 most common cover only 34%. A visit often changes the tape far from the end the head came from (84% of visits change a word in the far half; median 4 words changed, 90th percentile 13): the interior is rewritten all the time, as in a gas of moving defects, not only at the ends. The number of words on the tape keeps growing (1 → 13 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (rleaccel_rec, setting 2b) reached about 10^9 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 1482 of 1482 visits (from step 1). **Verdict: open-ended** (new kinds of change keep appearing). Kinds: 737 in 1480 consecutive same-side pairs; top 5 cover 25%, top 10 34%, kinds seen 3 or more times 51%. Cells not in repeated words: 0.3%.

Words: `a = 10`, `b = 1`, `c = 1101`, `d = 110101`, `e = 10111010`, `f = 001`, `g = 0`, `h = 1001`

Last tape (from the left): `0 b^3 010 b^3 0 a^5 b^3 0 b^3 0 a^2256 0 a^56`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 110 | L F→F | F2 a, F0 a | at N1: `∅` → `0 b^*` | x0 at F2 → ? (Δ -729..-81); x1 at F0 → ? (Δ 81..729); z0 → 3 | 21464, 36512, 38096, … |
| 2 | 76 | L F→E | none | at N0: `b^* 0 a^*` → `c^* 010` | z0 → 2 | 16 |
| 3 | 63 | L F→F | F2 a, F0 a | at N3: `∅` → `0 b^*` | x0 at F2 → ? (Δ -729..-81); x1 at F0 → ? (Δ 81..729); z0 → 3 | 38588, 53924, 56840, … |
| 4 | 59 | L F→E | N2 a | at N0: `b^*` → `c^*` | x0 at N2 → x0 − 1; z0 → 2 | 16 |
| 5 | 58 | L E→F | N2 a, F2 a, F0 a | at N0: `c^*` → `b^* 010 b^*` | x0 at N2 → x0 + 1; x1 at F2 → ? (Δ -729..-27); x2 at F0 → ? (Δ 27..729); z0 → 3; z1 → 3 | 4127, 9527, 10487, … |
| 6 | 36 | L F→F | F2 a, F0 a | at N2: `∅` → `b^* 0` | x0 at F2 → ? (Δ -729..-243); x1 at F0 → ? (Δ 243..729); z0 → 3 | 233684, 329156, 357020, … |
| 7 | 30 | L E→F | F2 a, F0 a | at N0: `c^* 010 b^* 010` → `b^* 0 e^*` | x0 at F2 → ? (Δ -729..-81); x1 at F0 → ? (Δ 81..729); z0 → 3; z1 → 2 | 141107, 185171, 275567, … |
| 8 | 27 | L F→F | F2 a, F0 a | at N5: `∅` → `0 b^*` | x0 at F2 → ? (Δ -729..-81); x1 at F0 → ? (Δ 81..729); z0 → 3 | 152060, 303044, 480920, … |
| 9 | 23 | L E→F | F2 a, F0 a | at N0: `c^* 0` → `b^* 010 b^* 010` | x0 at F2 → ? (Δ -729..-81); x1 at F0 → ? (Δ 81..729); z0 → 3; z1 → 3 | 103259, 116939, 184835, … |
| 10 | 21 | L F→F | N0 b, N4 a | at N2: `b^* g^*` → `∅` | x0 at N0 → x0 − 1; x1 at N4 → x1 + 5 | 36 |

**Phase level, side L.** 14 phase starts (a change of a kind not seen in the last four), 13 kinds of change between consecutive starts, top 10 cover 77%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1 | L F→B | N0 b, F0 a | at N1: `0 a^* b^* 0 a^* b^*` → `010 b^* 010 b^* 0 a^* b^* 0 a^*` | x0 at N0 → x0 + 2; x1 at F0 → x1 − 63; z0 → 3; z1 → 3; z2 → 12; z3 → 3; z4 → 207 | 1411546 |
| 2 | 1 | L B→E | N6 a, F2 a, F0 a | at N0: `b^* 010 b^*` → `c^*` | x0 at N6 → x0 + 3; x1 at F2 → x1 + 365; x2 at F0 → x2 − 15; z0 → 2 | 18602341 |
| 3 | 1 | L E→F | N4 a, N7 a, F0 a | at N0: `c^* 010` → `b^* 010 b^* 0 b^* 0 a^*` | x0 at N4 → x0 + 13; x1 at N7 → x1 + 25; x2 at F0 → x2 + 63; z0 → 3; z1 → 3; z2 → 3; z3 → 3 | 11032042 |
| 4 | 1 | L F→E | F2 a, F0 a | at N0: `b^* 010 b^* 0 b^* 0 a^* b^* 0 a^*` → `c^* 0 a^* b^* 0 a^* b^* 010` | x0 at F2 → x0 + 381; x1 at F0 → x1 − 21; z0 → 3; z1 → 2; z2 → 3; z3 → 3; z4 → 3 | 68385476 |
| 5 | 1 | L E→F | F2 a, F0 a | at N0: `c^* 0 a^* b^* 0 a^* b^* 010` → `b^* 010 b^* 0 b^* 0 a^*` | x0 at F2 → x0 + 215; x1 at F0 → x1 − 25; z0 → 3; z1 → 3; z2 → 3; z3 → 13 | 59973344 |
| 6 | 1 | L F→F | N0 b, N6 a, F2 a, F0 a | at N1: `010 b^* 0` → `0 a^* b^* 010 b^* 0 a^*` | x0 at N0 → x0 − 1; x1 at N6 → x1 − 9; x2 at F2 → x2 + 152; x3 at F0 → x3 − 17; z0 → 2; z1 → 3; z2 → 3; z3 → 5 | 53986885 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `2b` (block size and back symbol chosen by its probe), 3408845 macro steps, about 10^9 machine steps, ended by budget. Each token is a run of one 2-cell block. 1189 end visits (10^7 to 10^9 steps); 471 kinds of change, top 10 cover 29%.

Blocks: `a = 01`, `b = 11`, `c = 00`, `d = 10`

Last tape: `b^1 d^1 b^1 d^2 b^1 d^6 b^1 d^12 b^1 d^6 b^1 d^2013 a^324`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 77 | L E→B | F1 d, F0 a | at N0: `∅` → `b^*` | x0 at F1 → ? (Δ -2187..-81); x1 at F0 → ? (Δ 81..2187); z0 → 1 | 116938, 127642, 150202, … |
| 2 | 66 | L C→E | none | at N0: `a^*` → `d^* b^*` | z0 → 2; z1 → 1 | 16 |
| 3 | 58 | L B→C | none | at N0: `∅` → `a^*` | z0 → 2 | 16 |
| 4 | 24 | L C→C | N2 a, N4 a, N6 a, F2 a, F0 d | at F1: `∅` → `b^* a^*` | x0 at N2 → x0 − 1; x1 at N4 → 2; x2 at N6 → x1; x3 at F2 → x2; x4 at F0 → ? (Δ 81..729); z0 → 1; z1 → ? (147..2175) | 141200, 168776, 175904, … |
| 5 | 24 | L C→C | N0 a, N2 a, N4 a, N6 a, F4 a, F2 a, F0 d | at F1: `∅` → `b^* a^*` | x0 at N0 → x0 − 1; x1 at N2 → 2; x2 at N4 → x1; x3 at N6 → x2; x4 at F4 → x3; x5 at F2 → x4; x6 at F0 → x6 + 243; z0 → 1; z1 → x5 − 243 | 275568, 311640, 384696, … |
| 6 | 22 | L C→C | N4 a, N6 a, F4 a, F2 a, F0 d | at F1: `∅` → `b^* a^*` | x0 at N4 → x0 − 1; x1 at N6 → 2; x2 at F4 → x1; x3 at F2 → x2; x4 at F0 → ? (Δ 243..729); z0 → 1; z1 → ? (146..1932) | 266144, 348872, 370256, … |
| 7 | 22 | L C→C | N2 a, N4 a, N6 a, F4 a, F2 a, F0 d | at F1: `∅` → `b^* a^*` | x0 at N2 → x0 − 1; x1 at N4 → 2; x2 at N6 → x1; x3 at F4 → x2; x4 at F2 → x3; x5 at F0 → ? (Δ 243..729); z0 → 1; z1 → ? (207..1959) | 329156, 398060, 437516, … |
| 8 | 20 | L B→B | N1 d, N3 d, N5 d, N7 d, F1 d, F0 a | at F0: `∅` → `b^* d^*` | x0 at N1 → x0 − 1; x1 at N3 → 2; x2 at N5 → x1; x3 at N7 → x2; x4 at F1 → x3; x5 at F0 → ? (Δ 243..729); z0 → 1; z1 → ? (105..2013) | 225476, 311156, 466028, … |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB` and `python3 tools/ruledraft/deepview.py 1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB`.
