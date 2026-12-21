# Draft rule table: `1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F06. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A binary counter with two-block digits, one transition away from busycoq's Sk1Class2 TM10 (proved non-halting); carry proved in Lean for every digit list; digits with a short first block act as walls. An accelerated run reaching a halt was refuted by the untrimmed run (the low part restarts at event 62,084). No halt to 2.6e1067 steps.

**Why a rule table is or is not there yet.** At 10^9 steps the 19998 visits to the tape ends show 42 different kinds of change (10 of them first seen in the second half); the 10 most common cover only 100%. Changes stay near the ends (only 2% of visits reach the far half; median 5 words changed). The accelerated run (rleaccel_rec, setting 2b) reached about 10^8 steps; between its phase starts there are 40 kinds of change in 988 phases, a candidate phase map.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 20000 of 44970 visits (from step 390286430). **Verdict: scattered** (many kinds of change, none dominant). Kinds: 42 in 19998 consecutive same-side pairs; top 5 cover 97%, top 10 100%, kinds seen 3 or more times 100%. Cells not in repeated words: 0.0%.

Words: `a = 01`, `b = 0`

Last tape (from the left): `1 b^2 1 b^3 1 a^130 b^3 1 a^360 1 a^36 b^2 1 a^169 1 a^75 b^2 1 a^2607 1 a^217 b^4 1 a^2502 1 a^1460 b^2 1 a^3473 1 a^2667 b^2 1 a^1699 1 a^729 b^4 1 a^6662 1 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 9981 | R C→C | N4 a, N3 b, N1 a |  | x0 at N4 → x0 + 1; x1 at N3 → x1 − 2; x2 at N1 → x2 + 1 | 22, 30, 38, … |
| 2 | 4988 | R C→C | M a, M b, N6 a, N3 b, N1 a |  | x0 at M → x0 + 1; x1 at M → x1 − 2; x2 at N6 → x2 − 1; x3 at N3 → x3 + 2; x4 at N1 → x4 + 1 | 9246, 9270, 9294, … |
| 3 | 2487 | R C→C | M a, M b, M a, M b, N6 a, N3 b, N1 a |  | x0 at M → x0 + 1; x1 at M → x1 − 2; x2 at M → x2 − 1; x3 at M → x3 + 2; x4 at N6 → x4 − 1; x5 at N3 → x5 + 2; x6 at N1 → x6 + 1 | 28742, 28798, 28854, … |
| 4 | 1249 | R C→C | M a, M b, M a, M b, M a, M b, N6 a, N3 b, N1 a |  | x0 at M → x0 + 1; x1 at M → x1 − 2; x2 at M → x2 − 1; x3 at M → x3 + 2; x4 at M → x4 − 1; x5 at M → x5 + 2; x6 at N6 → x6 − 1; x7 at N3 → x7 + 2; x8 at N1 → x8 + 1 | 48678, 48798, 48918, … |
| 5 | 624 | R C→C | M a, M b, M a, M b, M a, M b, M a, M b, N6 a, N3 b, N1 a |  | x0 at M → x0 + 1; x1 at M → x1 − 2; x2 at M → x2 − 1; x3 at M → x3 + 2; x4 at M → x4 − 1; x5 at M → x5 + 2; x6 at M → x6 − 1; x7 at M → x7 + 2; x8 at N6 → x8 − 1; x9 at N3 → x9 + 2; x10 at N1 → x10 + 1 | 77810, 78058, 78306, … |
| 6 | 591 | R C→C | many M a, many M b, many N a, many N b |  |  | 97234, 97738, 98242, … |
| 7 | 11 | R B→C | N7 a, N6 b, N4 a, N2 a, N1 b | at N0: `1` → `11` | x0 at N7 → x0 + 1; x1 at N6 → x1 − 2; x2 at N4 → x2 − 1; x3 at N2 → x3 + 1; x4 at N1 → x4 + 2 | 9227, 11275, 18443, … |
| 8 | 11 | R C→C | N2 a, N1 b | at N0: `11` → `1011` | x0 at N2 → x0 + 1; x1 at N1 → x1 − 2 | 14 |
| 9 | 11 | R C→C | M a, M b, M a, N6 b, N4 a, N1 b | at N0: `1011` → `1 a^* 1` | x0 at M → x0 + 1; x1 at M → x1 − 2; x2 at M → x2 − 1; x3 at N6 → x3 + 2; x4 at N4 → x4 − 1; x5 at N1 → x5 + 2; z0 → 2 | 28686, 45070, 47114, … |
| 10 | 9 | R C→C | many F a, many F b, many M a, many M b, many N a, many N b |  |  | 167558, 178818, 182906, … |

**Phase level, side R.** 4976 phase starts (a change of a kind not seen in the last four), 28 kinds of change between consecutive starts, top 10 cover 100%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 2485 | R C→C | M a, M b, M a, M a, N6 a, N4 a, N1 a |  | x0 at M → x0 + 1; x1 at M → x1 − 2; x2 at M → x2 − 1; x3 at M → x3 + 1; x4 at N6 → x4 − 2; x5 at N4 → x5 + 2; x6 at N1 → x6 + 4 | 38096, 38264, 38432, … |
| 2 | 1237 | R C→C | M a, M b, M a, M b, M a, M a, N6 a, N4 a, N1 a |  | x0 at M → x0 + 1; x1 at M → x1 − 2; x2 at M → x2 − 1; x3 at M → x3 + 2; x4 at M → x4 − 1; x5 at M → x5 + 1; x6 at N6 → x6 − 2; x7 at N4 → x7 + 2; x8 at N1 → x8 + 4 | 67536, 67880, 68224, … |
| 3 | 623 | R C→C | M a, M b, M a, M b, M a, M b, M a, M a, N6 a, N4 a, N1 a |  | x0 at M → x0 + 1; x1 at M → x1 − 2; x2 at M → x2 − 1; x3 at M → x3 + 2; x4 at M → x4 − 1; x5 at M → x5 + 2; x6 at M → x6 − 1; x7 at M → x7 + 1; x8 at N6 → x8 − 2; x9 at N4 → x9 + 2; x10 at N1 → x10 + 4 | 94744, 95440, 95644, … |
| 4 | 591 | R C→C | many M a, many M b, many N a |  |  | 119532, 120180, 120932, … |
| 5 | 9 | R C→C | many F a, many F b, many M a, many M b, many N a |  |  | 201316, 207448, 212572, … |
| 6 | 3 | R C→C | many F a, many F b, many M a, many M b, many N a | at F4: `1` → `b^* 11 a^*` | z0 → 2; z1 → ? (357..359) | 416937, 465965, 508465 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `2b` (block size and back symbol chosen by its probe), 259641 macro steps, about 10^8 machine steps, ended by budget. Each token is a run of one 2-cell block. 4000 end visits (10^8 to 10^8 steps); 51 kinds of change, top 10 cover 96%.

Blocks: `a = 01`, `b = 00`, `c = 10`, `d = 11`

Last tape: `a^1 c^134 a^4 c^357 b^1 a^56 c^163 b^1 a^114 c^807 a^38 c^1775 a^332 c^803 a^152 c^1606 a^1839 c^3343 a^3423 c^1439 a^831`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1358 | R C→C | N2 c, N0 a | at N1: `b^*` → `∅` | x0 at N2 → x0 + 1; x1 at N0 → x1 + 1 | 14, 22, 30, … |
| 2 | 678 | R C→C | N4 c, N0 a | at N3: `b^* a^* c^*` → `a^* c^* b^*` | x0 at N4 → x0 + 1; x1 at N0 → x1 + 1; z0 → y1 − 1; z1 → y2; z2 → 1 | 13342, 13366, 13390, … |
| 3 | 638 | R B→B | N2 a, N1 b, N0 c |  | x0 at N2 → x0 + 1; x1 at N1 → x1 − 1; x2 at N0 → x2 + 1 | 14, 22, 30, … |
| 4 | 339 | R C→C | N6 c, N0 a | at N5: `b^* a^* c^* a^* c^*` → `a^* c^* b^* a^* c^* b^*` | x0 at N6 → x0 + 1; x1 at N0 → x1 + 1; z0 → y1 − 1; z1 → y2; z2 → 1; z3 → y3 − 1; z4 → y4; z5 → 1 | 44522, 44578, 44634, … |
| 5 | 317 | R B→B | N6 a, N5 b, N4 c, N1 b, N0 c |  | x0 at N6 → x0 + 1; x1 at N5 → x1 − 1; x2 at N4 → x2 − 1; x3 at N1 → x3 + 1; x4 at N0 → x4 + 1 | 6174, 6198, 6222, … |
| 6 | 170 | R C→C | M c, N0 a | at N7: `b^* a^* c^* a^* c^* a^* c^*` → `a^* c^* b^* a^* c^* b^* a^* c^* b^*` | x0 at M → x0 + 1; x1 at N0 → x1 + 1; z0 → y1 − 1; z1 → y2; z2 → 1; z3 → y3 − 1; z4 → y4; z5 → 1; z6 → y5 − 1; z7 → y6; z8 → 1 | 50066, 50186, 50306, … |
| 7 | 159 | R B→B | M a, M b, M c, N5 b, N4 c, N1 b, N0 c |  | x0 at M → x0 + 1; x1 at M → x1 − 1; x2 at M → x2 − 1; x3 at N5 → x3 + 1; x4 at N4 → x4 − 1; x5 at N1 → x5 + 1; x6 at N0 → x6 + 1 | 40206, 40262, 40318, … |
| 8 | 81 | R C→C | M c, N0 a | at M: `b^* a^* c^* a^* c^* a^* c^* a^* c^*` → `a^* c^* b^* a^* c^* b^* a^* c^* b^* a^* c^* b^*` | x0 at M → x0 + 1; x1 at N0 → x1 + 1; z0 → y1 − 1; z1 → y2; z2 → 1; z3 → y3 − 1; z4 → y4; z5 → 1; z6 → y5 − 1; z7 → y6; z8 → 1; z9 → y7 − 1; … | 57490, 57738, 57986, … |

**Phase level, side R.** 989 phase starts, 40 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 336 | R C→C | M c, N6 a, N5 c, N3 a, N2 c, N0 a | at N7: `b^*` → `∅` | x0 at M → x0 + 1; x1 at N6 → x1 − 1; x2 at N5 → x2 + 1; x3 at N3 → x3 − 2; x4 at N2 → x4 + 2; x5 at N0 → x5 + 4 | 61132, 61300, 61468, … |
| 2 | 167 | R C→C | M c, N6 a, N5 c, N3 a, N2 c, N0 a | at M: `b^* a^* c^*` → `a^* c^* b^*` | x0 at M → x0 + 1; x1 at N6 → x1 − 1; x2 at N5 → x2 + 1; x3 at N3 → x3 − 2; x4 at N2 → x4 + 2; x5 at N0 → x5 + 4; z0 → y1 − 1; z1 → y2; z2 → 1 | 74948, 75292, 75636, … |
| 3 | 157 | R B→B | M a, M b, M c, N6 a, N4 c, N2 a, N0 c |  | x0 at M → x0 + 1; x1 at M → x1 − 1; x2 at M → x2 − 1; x3 at N6 → x3 + 1; x4 at N4 → x4 − 2; x5 at N2 → x5 + 2; x6 at N0 → x6 + 4 | 46544, 46712, 46880, … |
| 4 | 81 | R C→C | M c, N6 a, N5 c, N3 a, N2 c, N0 a | at M: `b^* a^* c^* a^* c^*` → `a^* c^* b^* a^* c^* b^*` | x0 at M → x0 + 1; x1 at N6 → x1 − 1; x2 at N5 → x2 + 1; x3 at N3 → x3 − 2; x4 at N2 → x4 + 2; x5 at N0 → x5 + 4; z0 → y1 − 1; z1 → y2; z2 → 1; z3 → y3 − 1; z4 → y4; z5 → 1 | 82580, 83276, 83972, … |
| 5 | 78 | R B→B | M a, M b, M c, M b, M c, N6 a, N4 c, N2 a, N0 c |  | x0 at M → x0 + 1; x1 at M → x1 − 1; x2 at M → x2 − 1; x3 at M → x3 + 1; x4 at M → x4 − 1; x5 at N6 → x5 + 1; x6 at N4 → x6 − 2; x7 at N2 → x7 + 2; x8 at N0 → x8 + 4 | 68676, 69020, 69364, … |
| 6 | 40 | R B→B | M a, M b, M c, M b, M c, M b, M c, N6 a, N4 c, N2 a, N0 c |  | x0 at M → x0 + 1; x1 at M → x1 − 1; x2 at M → x2 − 1; x3 at M → x3 + 1; x4 at M → x4 − 1; x5 at M → x5 + 1; x6 at M → x6 − 1; x7 at N6 → x7 + 1; x8 at N4 → x8 − 2; x9 at N2 → x9 + 2; x10 at N0 → x10 + 4 | 73300, 73996, 74692, … |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---` and `python3 tools/ruledraft/deepview.py 1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---`.
