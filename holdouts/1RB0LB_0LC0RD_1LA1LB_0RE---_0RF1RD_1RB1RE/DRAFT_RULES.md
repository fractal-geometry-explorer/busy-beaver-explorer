# Draft rule table: `1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F07. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A stack of counters (01)^n separated by markers 00/10, swept end to end; only the last marker is active. Per sweep its first counter loses one, the counters behind it alternate +1/−1 and the last gains 2; a counter that reaches 3 either becomes a new marker or deletes one. Every kind of sweep is proved in Lean for any number of counters, and every sweep of the first 1e9 steps is one of them; what is left is closure of the gap shapes. Accelerated run: no halt in 1.10e14 steps.

**Why a rule table is or is not there yet.** At 10^9 steps the 19999 visits to the tape ends show 66 different kinds of change (17 of them first seen in the second half); the 10 most common cover only 97%. Changes stay near the ends (only 0% of visits reach the far half; median 3 words changed). The accelerated run (rleaccel_rec, setting 2) reached about 10^9 steps; between its phase starts there are 31 kinds of change in 43 phases.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 20000 of 41361 visits (from step 209872043). **Verdict: scattered** (many kinds of change, none dominant). Kinds: 66 in 19999 consecutive same-side pairs; top 5 cover 89%, top 10 97%, kinds seen 3 or more times 100%. Cells not in repeated words: 0.1%.

Words: `a = 01`

Last tape (from the left): `0010 a^37 00 a^199 0 a^76 0 a^604 0 a^195 0 a^43 0 a^18 0 a^48 0 a^3 0 a^50 10 a^35 0 a^48 00 a^103 0 a^9 10 a^337 0 a^206 0 a^124 0 a^542 0 a^107 0 a^369 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 5746 | R E→E | N3 a, N1 a | at N4: `00` → `10` | x0 at N3 → x0 − 1; x1 at N1 → x1 + 2 | 992, 1004, 1016, … |
| 2 | 5744 | R E→E | N5 a, N1 a | at N4: `10` → `00` | x0 at N5 → x0 − 1; x1 at N1 → x1 + 2 | 998, 1010, 1022, … |
| 3 | 2908 | R E→E | N7 a, N5 a, N3 a, N1 a | at M: `00` → `10` | x0 at N7 → x0 − 1; x1 at N5 → x1 + 1; x2 at N3 → x2 − 1; x3 at N1 → x3 + 2 | 12488, 12500, 12512, … |
| 4 | 2907 | R E→E | M a, N5 a, N3 a, N1 a | at M: `10` → `00` | x0 at M → x0 − 1; x1 at N5 → x1 + 1; x2 at N3 → x2 − 1; x3 at N1 → x3 + 2 | 12494, 12506, 12518, … |
| 5 | 487 | R E→E | M a, M a, M a, M a, N7 a, N5 a, N3 a, N1 a | at M: `00` → `10` | x0 at M → x0 − 1; x1 at M → x1 + 1; x2 at M → x2 − 1; x3 at M → x3 + 1; x4 at N7 → x4 − 1; x5 at N5 → x5 + 1; x6 at N3 → x6 − 1; x7 at N1 → x7 + 2 | 61956, 61968, 61980, … |
| 6 | 486 | R E→E | M a, M a, M a, M a, N7 a, N5 a, N3 a, N1 a | at M: `10` → `00` | x0 at M → x0 − 1; x1 at M → x1 + 1; x2 at M → x2 − 1; x3 at M → x3 + 1; x4 at N7 → x4 − 1; x5 at N5 → x5 + 1; x6 at N3 → x6 − 1; x7 at N1 → x7 + 2 | 61962, 61974, 61986, … |
| 7 | 303 | R E→E | M a, M a, N7 a, N5 a, N3 a, N1 a | at M: `00` → `10` | x0 at M → x0 − 1; x1 at M → x1 + 1; x2 at N7 → x2 − 1; x3 at N5 → x3 + 1; x4 at N3 → x4 − 1; x5 at N1 → x5 + 2 | 54580, 54592, 54604, … |
| 8 | 302 | R E→E | M a, M a, N7 a, N5 a, N3 a, N1 a | at M: `10` → `00` | x0 at M → x0 − 1; x1 at M → x1 + 1; x2 at N7 → x2 − 1; x3 at N5 → x3 + 1; x4 at N3 → x4 − 1; x5 at N1 → x5 + 2 | 54586, 54598, 54610, … |
| 9 | 274 | R E→E | many M a, many N a | at M: `00` → `10` |  | 87008, 87020, 87032, … |
| 10 | 273 | R E→E | many M a, many N a | at M: `10` → `00` |  | 87014, 87026, 87038, … |

**Phase level, side R.** 16 phase starts (a change of a kind not seen in the last four), 13 kinds of change between consecutive starts, top 10 cover 80%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 2 | R E→E | many M a, many N a | at M: `0` → `00` |  | 16292599, 27337939 |
| 2 | 2 | R E→E | M a, N7 a, N5 a, N3 a | at N4: `00` → `0` | x0 at M → ? (Δ -2..-1); x1 at N7 → x1 − 1; x2 at N5 → ? (Δ -839..-731); x3 at N3 → ? (Δ 2205..7574) | 10876505, 294566901 |
| 3 | 1 | R E→E | M a, M a, M a, N7 a, N5 a, N3 a | at M: `00` → `0` | x0 at M → x0 − 2; x1 at M → x1 − 1; x2 at M → x2 + 1216; x3 at N7 → x3 − 474; x4 at N5 → x4 + 3705; x5 at N3 → x5 − 2528 | 89358813 |
| 4 | 1 | R E→E | M a, M a, M a, M a, M a, N7 a, N5 a, N3 a | at M: `00` → `0` | x0 at M → x0 − 2; x1 at M → x1 − 1; x2 at M → x2 − 59; x3 at M → x3 + 2230; x4 at M → x4 − 125; x5 at N7 → x5 + 2401; x6 at N5 → x6 − 1224; x7 at N3 → x7 − 2608 | 34488681 |
| 5 | 1 | R E→E | many M a, many N a | at M: `00` → `0` |  | 63619257 |
| 6 | 1 | R E→E | many M a, many N a | at M: `00 a^* 0 a^* 0` → `10 a^* 0 a^* 00` | z0 → 7; z1 → 299 | 5367439 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `2` (block size and back symbol chosen by its probe), 653106 macro steps, about 10^9 machine steps, ended by budget. Each token is a run of one 2-cell block. 4000 end visits (10^9 to 10^9 steps); 240 kinds of change, top 10 cover 78%.

Blocks: `a = 01`, `b = 00`, `c = 10`, `d = 11`

Last tape: `a^1 b^1 c^148 a^179 b^1 c^501 a^238 b^1 c^66 a^92 b^1 c^406 a^146 b^1 c^184 a^482 b^1 c^167 a^309 b^1 c^269 a^206 b^1 c^1226 a^1132 b^1 c^2201 a^1026 b^1 c^2608 a^2212 b^1 c^4884 a^1431 b^1 c^4179 a^11804 b^1 c^1483 a^2279 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 786 | R E→E | many M a, many M c, many N a, many N c | at M: `∅` → `d^*` | z0 → 1 | 4580, 4876, 4952, … |
| 2 | 702 | R E→E | many M a, many M c, many N a, many N c | at M: `d^*` → `∅` |  | 5402, 5414, 5426, … |
| 3 | 645 | R F→F | many M a, many M c, many N a, many N c | at M: `b^*` → `c^*` | z0 → 1 | 472, 5232, 5244, … |
| 4 | 643 | R F→F | many M a, many M c, many N a, many N c | at M: `c^*` → `b^*` | z0 → 1 | 478, 4602, 4654, … |
| 5 | 84 | R E→E | M a, M c, M a, M c, M a, N7 c, N6 a, N4 c, N3 a, N1 c, N0 a | at M: `d^*` → `∅` | x0 at M → x0 + 1; x1 at M → x1 − 1; x2 at M → x2 + 1; x3 at M → x3 − 1; x4 at M → x4 + 1; x5 at N7 → x5 − 1; x6 at N6 → x6 + 1; x7 at N4 → x7 − 1; x8 at N3 → x8 + 1; x9 at N1 → x9 − 1; x10 at N0 → x10 + 2 | 4586, 4870, 4882, … |
| 6 | 65 | R E→D | N0 a | at N1: `b^*` → `c^*` | x0 at N0 → x0 + 1; z0 → 1 | 18, 50, 58, … |
| 7 | 57 | R F→F | M a, M c, M a, M c, M a, N6 c, N5 a, N3 c, N2 a, N0 c | at M: `b^*` → `c^*` | x0 at M → x0 − 1; x1 at M → x1 + 1; x2 at M → x2 − 1; x3 at M → x3 + 1; x4 at M → x4 − 1; x5 at N6 → x5 + 1; x6 at N5 → x6 − 1; x7 at N3 → x7 + 1; x8 at N2 → x8 − 1; x9 at N0 → x9 + 2; z0 → 1 | 1164, 1176, 1188, … |
| 8 | 54 | R F→F | M a, M c, M a, M c, M a, N6 c, N5 a, N3 c, N2 a, N0 c | at M: `c^*` → `b^*` | x0 at M → x0 − 1; x1 at M → x1 + 1; x2 at M → x2 − 1; x3 at M → x3 + 1; x4 at M → x4 − 1; x5 at N6 → x5 + 1; x6 at N5 → x6 − 1; x7 at N3 → x7 + 1; x8 at N2 → x8 − 1; x9 at N0 → x9 + 2; z0 → 1 | 1170, 1182, 1194, … |

**Phase level, side R.** 44 phase starts, 31 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 6 | R F→F | many M a, many M c, many N a, many N c |  |  | 931132, 1831566, 3829658, … |
| 2 | 4 | R E→E | many M a, many M c, many N a, many N c | at M: `∅` → `d^*` | z0 → 1 | 88894, 1367358, 5742998, … |
| 3 | 3 | R E→E | many M a, many M c, many N a, many N c |  |  | 106496, 991980, 82924848 |
| 4 | 2 | R F→F | M a, M a, M c, M a, M c, M a, N6 c, N5 a, N3 c, N2 a |  | x0 at M → ? (Δ -34..-8); x1 at M → ? (Δ -34..-8); x2 at M → ? (Δ 16..68); x3 at M → ? (Δ -68..-16); x4 at M → ? (Δ 16..68); x5 at M → ? (Δ -68..-16); x6 at N6 → ? (Δ 16..68); x7 at N5 → ? (Δ -68..-16); x8 at N3 → ? (Δ -71..-19); x9 at N2 → ? (Δ 125..489) | 46694, 1161162 |
| 5 | 2 | R E→E | M c, M c, M a, M c, M a, M c, M a, N7 c, N6 a, N4 c, N3 a, N1 c |  | x0 at M → ? (Δ -20..-9); x1 at M → ? (Δ -20..-9); x2 at M → ? (Δ 18..40); x3 at M → ? (Δ -40..-18); x4 at M → ? (Δ -29..40); x5 at M → ? (Δ -40..240); x6 at M → ? (Δ 40..207); x7 at N7 → ? (Δ -40..268); x8 at N6 → ? (Δ 40..691); x9 at N4 → ? (Δ -40..518); x10 at N3 → ? (Δ -43..71); x11 at N1 → ? (Δ 22..293) | 730750, 8013110 |
| 6 | 1 | R E→F | many M a, many M c | at M: `d^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^*` → `a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^*` | z0 → 1097; z1 → 1; z2 → 2236; z3 → 991; z4 → 1; z5 → 2643; z6 → 2177; z7 → 1; z8 → 4919; z9 → 1396; z10 → 1; z11 → 4214; … | 45726762 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE` and `python3 tools/ruledraft/deepview.py 1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE`.
