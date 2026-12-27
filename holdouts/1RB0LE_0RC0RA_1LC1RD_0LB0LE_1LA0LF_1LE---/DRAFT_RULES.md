# Draft rule table: `1RB0LE_0RC0RA_1LC1RD_0LB0LE_1LA0LF_1LE---`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F06. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A list of (01)^n blocks separated by single 0s grows at the left end; markers (00, 10, 110) run through the list and move copies between neighbouring blocks, while the far part of the list freezes; the mirror image of 1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB up to the start state.

**Why a rule table is or is not there yet.** At 10^9 steps the visits to the tape ends follow 174 kinds of change, and the 10 most common cover 94% of them, so the run inside a phase is a short rule table (below). Changes stay near the ends (only 0% of visits reach the far half; median 4 words changed). The accelerated run (rleaccel_rec, setting 2) reached about 10^8 steps; between its phase starts there are 44 kinds of change in 44 phases.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 20000 of 77098 visits (from step 704600480). **Verdict: mostly** (a short table covers most of the run, with rare exceptions). Kinds: 174 in 19998 consecutive same-side pairs; top 5 cover 83%, top 10 94%, kinds seen 3 or more times 99%. Cells not in repeated words: 0.1%.

Words: `a = 10`

Last tape (from the left): `1 a^1135 0 a^429 0 a^8047 0 a^744 0 a^2260 0 a^633 0 a^760 0 a^1344 00 a^416 0 a^2728 01 a^513 0 a^319 00 a^330 0 a^237 01 a^5 0 a^9 0 a^301 0 a^73 0 a^786 0 a^122 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 9878 | L A→A | N1 a, N3 a | at N2: `1` → `0` | x0 at N1 → x0 + 2; x1 at N3 → x1 − 1 | 18, 30, 42, … |
| 2 | 2419 | L A→A | N1 a | at N2: `0 a^* 00` → `1 a^* 01` | x0 at N1 → x0 + 1; z0 → y0 | 64, 84, 100, … |
| 3 | 2399 | L A→A | N1 a, N5 a | at N2: `0 a^* 01` → `1 a^* 00` | x0 at N1 → x0 + 1; x1 at N5 → x1 − 1; z0 → y0 + 1 | 72, 92, 108, … |
| 4 | 930 | L A→A | N1 a | at N2: `0 a^* 0 a^* 0 a^* 00` → `1 a^* 0 a^* 0 a^* 01` | x0 at N1 → x0 + 1; z0 → y0; z1 → y1 + 1; z2 → y2 − 1 | 320, 348, 376, … |
| 5 | 923 | L A→A | N1 a, M a | at N2: `0 a^* 0 a^* 0 a^* 01` → `1 a^* 0 a^* 0 a^* 00` | x0 at N1 → x0 + 1; x1 at M → x1 − 1; z0 → y0; z1 → y1 + 1; z2 → y2 | 332, 360, 388, … |
| 6 | 647 | L A→A | N1 a | at N2: `0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 00` → `1 a^* 0 a^* 0 a^* 0 a^* 0 a^* 01` | x0 at N1 → x0 + 1; z0 → y0; z1 → y1 + 1; z2 → y2 − 1; z3 → y3 + 1; z4 → y4 − 1 | 2256, 2292, 2328, … |
| 7 | 646 | L A→A | N1 a, M a | at N2: `0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 01` → `1 a^* 0 a^* 0 a^* 0 a^* 0 a^* 00` | x0 at N1 → x0 + 1; x1 at M → x1 − 1; z0 → y0; z1 → y1 + 1; z2 → y2 − 1; z3 → y3 + 1; z4 → y4 | 2272, 2308, 2344, … |
| 8 | 286 | L A→A | N1 a | at N2: `0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 00` → `1 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 01` | x0 at N1 → x0 + 1; z0 → y0; z1 → y1 + 1; z2 → y2 − 1; z3 → y3 + 1; z4 → y4 − 1; z5 → y5 + 1; z6 → y6 − 1; z7 → y7 + 1; z8 → y8 − 1 | 11692, 11744, 11796, … |
| 9 | 284 | L A→A | N1 a, M a | at N2: `0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 01` → `1 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 00` | x0 at N1 → x0 + 1; x1 at M → x1 − 1; z0 → y0; z1 → y1 + 1; z2 → y2 − 1; z3 → y3 + 1; z4 → y4 − 1; z5 → y5 + 1; z6 → y6 − 1; z7 → y7 + 1; z8 → y8 | 11716, 11768, 11820, … |
| 10 | 282 | L A→A | N1 a | at N2: `0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 00` → `1 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 01` | x0 at N1 → x0 + 1; z0 → y0; z1 → y1 + 1; z2 → y2 − 1; z3 → y3 + 1; z4 → y4 − 1; z5 → y5 + 1; z6 → y6 − 1; z7 → y7 + 1; z8 → y8 − 1; z9 → y9 + 1; z10 → y10 − 1 | 9452, 9512, 9572, … |

**Phase level, side L.** 58 phase starts (a change of a kind not seen in the last four), 42 kinds of change between consecutive starts, top 10 cover 44%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 5 | L A→A | N3 a, N5 a, N7 a, M a | at N4: `00` → `0` | x0 at N3 → ? (Δ 25..2246); x1 at N5 → ? (Δ -445..9); x2 at N7 → x2 − 1; x3 at M → ? (Δ -2..-1) | 9143, 11703, 213287, … |
| 2 | 3 | L A→A | N3 a, N5 a, N7 a, M a, M a, M a, M a, M a, M a, M a, M a, M a | at M: `0` → `00` | x0 at N3 → ? (Δ -1728..9); x1 at N5 → ? (Δ -229..-57); x2 at N7 → ? (Δ -372..1529); x3 at M → ? (Δ -29..214); x4 at M → ? (Δ -503..-112); x5 at M → ? (Δ 266..809); x6 at M → ? (Δ -244..119); x7 at M → ? (Δ -2625..358); x8 at M → ? (Δ -10..2809); x9 at M → ? (Δ 10..138); x10 at M → ? (Δ -70..-5); x11 at M → ? (Δ -70..-5) | 131537, 193301, 10749029 |
| 3 | 3 | L A→A | N3 a, N5 a, N7 a, M a, M a, M a, M a, M a, M a, M a, M a, M a | at M: `00` → `0` | x0 at N3 → ? (Δ -252..534); x1 at N5 → ? (Δ -368..266); x2 at N7 → ? (Δ -1915..54); x3 at M → ? (Δ -480..2096); x4 at M → ? (Δ -3..323); x5 at M → ? (Δ -221..4); x6 at M → ? (Δ -4..379); x7 at M → ? (Δ -389..40); x8 at M → ? (Δ -4..490); x9 at M → ? (Δ -52..4); x10 at M → ? (Δ -2..-1); x11 at M → ? (Δ -2..-1) | 435531, 2995743, 3449011 |
| 4 | 2 | L A→A | N3 a, N7 a, M a | at N4: `0` → `00` | x0 at N3 → x0 + 14; x1 at N7 → x1 − 1; x2 at M → x2 − 1 | 3201 |
| 5 | 2 | L A→A | many F a, many M a, many N a | at F0: `∅` → `0 a^* 0 a^*` | z0 → ? (226..228); z1 → ? (251..252) | 1389902, 2768850 |
| 6 | 2 | L A→A | N3 a, M a | at N4: `0 a^* 0 a^* 00` → `00 a^* 0 a^* 01` | x0 at N3 → ? (Δ 20..44); x1 at M → ? (Δ -8..-2); z0 → ? (10..280); z1 → ? (48..140) | 2879, 54111 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `2` (block size and back symbol chosen by its probe), 321201 macro steps, about 10^8 machine steps, ended by budget. Each token is a run of one 2-cell block. 4000 end visits (10^8 to 10^8 steps); 221 kinds of change, top 10 cover 75%.

Blocks: `a = 10`, `b = 01`, `c = 00`, `d = 11`

Last tape: `a^48 d^1 b^322 c^1 a^201 b^648 c^1 a^2484 b^467 c^1 a^268 b^521 c^1 a^63 b^532 c^1 a^258 b^16 c^1 d^1 b^5 c^1 a^36 b^19 c^1 a^291 b^83 c^1 a^776 b^132 c^1 a^383 b^23 c^1 a^1672 b^30 c^1 a^786 b^128 c^1 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1240 | L A→A | N0 a | at N1: `d^*` → `∅` | x0 at N0 → x0 + 2 | 18, 30, 42, … |
| 2 | 469 | L E→E | N0 b, N1 a | at N1: `∅` → `c^*` | x0 at N0 → x0 + 1; x1 at N1 → x1 − 1; z0 → 1 | 18, 30, 42, … |
| 3 | 421 | L A→A | N0 a | at N1: `b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* d^*` → `d^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^*` | x0 at N0 → x0 + 1; z0 → 1; z1 → y0 − 1; z2 → 1; z3 → y2 + 1; z4 → y3 − 1; z5 → 1; z6 → y5 + 1; z7 → y6 − 1; z8 → 1; z9 → y8 + 1; z10 → y9 − 1; … | 8320, 8372, 8424, … |
| 4 | 417 | L A→A | N0 a, M b | at N1: `b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^*` → `d^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* d^*` | x0 at N0 → x0 + 1; x1 at M → x1 − 1; z0 → 1; z1 → y0 − 1; z2 → 1; z3 → y2 + 1; z4 → y3 − 1; z5 → 1; z6 → y5 + 1; z7 → y6 − 1; z8 → 1; z9 → y8 + 1; … | 8296, 8348, 8400, … |
| 5 | 96 | L E→E | N0 b | at N1: `c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* c^*` → `a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^*` | x0 at N0 → x0 + 2; z0 → y1; z1 → y2 + 1; z2 → 1; z3 → y4 − 1; z4 → y5 + 1; z5 → 1; z6 → y7 − 1; z7 → y8 + 1; z8 → 1; z9 → y10 − 1; z10 → y11 + 1; … | 6012, 6072, 6532, … |
| 6 | 92 | L E→E | N0 b, M a | at N1: `c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^*` → `a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* c^*` | x0 at N0 → x0 + 2; x1 at M → x1 − 1; z0 → y1; z1 → y2 + 1; z2 → 1; z3 → y4 − 1; z4 → y5 + 1; z5 → 1; z6 → y7 − 1; z7 → y8 + 1; z8 → 1; z9 → y10 − 1; … | 6040, 6560, 6620, … |
| 7 | 67 | L E→E | N0 a | at N0: `∅` → `b^* c^*` | x0 at N0 → x0 − 1; z0 → 1; z1 → 1 | 6 |
| 8 | 67 | L E→E | N0 b, M a | at N1: `c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^*` → `a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* c^*` | x0 at N0 → x0 + 2; x1 at M → x1 − 1; z0 → y1; z1 → y2 + 1; z2 → 1; z3 → y4 − 1; z4 → y5 + 1; z5 → 1; z6 → y7 − 1; z7 → y8 + 1; z8 → 1; z9 → 2·x1 − 441; … | 11664, 11716, 11768, … |

**Phase level, side L.** 40 phase starts, 39 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1 | L A→A | N2 b, N4 a, N5 b, N7 a, M b, M a, M b, M a, M b, M b |  | x0 at N2 → x0 − 13; x1 at N4 → x1 + 926; x2 at N5 → x2 + 840; x3 at N7 → x3 + 169; x4 at M → x4 + 915; x5 at M → x5 − 136; x6 at M → x6 − 36; x7 at M → x7 + 36; x8 at M → x8 − 18; x9 at M → x9 − 18 | 17775404 |
| 2 | 1 | L A→A | N0 a, N2 b, M b | at N4: `a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* d^*` → `d^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* a^* b^* c^*` | x0 at N0 → x0 + 3057; x1 at N2 → x1 − 898; x2 at M → x2 − 26; z0 → 1; z1 → 505; z2 → 1; z3 → 818; z4 → 1219; z5 → 1; z6 → 189; z7 → 1067; z8 → 1; … | 20481268 |
| 3 | 1 | L A→A | N0 a, N2 b, M a, M b, M b | at N4: `d^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^*` → `a^* b^* c^* a^* b^* c^* a^* b^* c^*` | x0 at N0 → x0 − 3057; x1 at N2 → x1 + 439; x2 at M → x2 − 71; x3 at M → x3 − 1; x4 at M → x4 − 1; z0 → 2932; z1 → 647; z2 → 1; z3 → 676; z4 → 1361; z5 → 1; z6 → 47; … | 6325502 |
| 4 | 1 | L A→E | M b, M a, M a | at N0: `a^* d^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^*` → `b^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^*` | x0 at M → x0 − 217; x1 at M → x1 − 1; x2 at M → x2 − 1; z0 → 9; z1 → 1326; z2 → 5; z3 → 1; z4 → 3367; z5 → 212; z6 → 1; z7 → 1111; z8 → 926; … | 23933258 |
| 5 | 1 | L E→A | M b | at N0: `b^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* c^* a^* b^* c^* d^*` → `a^* d^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^*` | x0 at M → x0 − 1; z0 → 6; z1 → 1; z2 → 84; z3 → 1; z4 → 1303; z5 → 27; z6 → 1; z7 → 3345; z8 → 234; z9 → 1; z10 → 1089; … | 1278442 |
| 6 | 1 | L A→A | many M a, many M b, many N a, many N b | at M: `∅` → `d^*` | z0 → 1 | 194631490 |

**Phase level, side R.** 6 phase starts, 5 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1 | R B→D | many F a, many F b, many M a, many M b, many N a, many N b | at N0: `∅` → `c^* a^* b^* c^* a^* b^*` | z0 → 1; z1 → 195; z2 → 217; z3 → 1; z4 → 248; z5 → 10 | 29438828 |
| 2 | 1 | R D→B | many F a, many F b, many M a, many M b, many N a, many N b | at N0: `∅` → `c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^*` | z0 → 1; z1 → 686; z2 → 153; z3 → 1; z4 → 271; z5 → 282; z6 → 1; z7 → 206; z8 → 206; z9 → 1; z10 → 259; z11 → 4 | 7586056 |
| 3 | 1 | R B→A | none | at F0: `a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^*` → `b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^*` | z0 → 6; z1 → 1; z2 → 1; z3 → 10; z4 → 1; z5 → 170; z6 → 16; z7 → 1; z8 → 34; z9 → 22; z10 → 1; z11 → 288; … | 7571534 |
| 4 | 1 | R A→B | many F a, many F b, many M a, many M b, many N a, many N b | at N0: `∅` → `b^* c^* a^* b^*` | z0 → 214; z1 → 1; z2 → 258; z3 → 1 | 24759162 |
| 5 | 1 | R B→B | many F a, many F b, many M a, many M b, many N a, many N b | at N0: `∅` → `c^* a^* b^* c^* a^* b^* c^* a^* b^*` | z0 → 1; z1 → 253; z2 → 300; z3 → 1; z4 → 188; z5 → 224; z6 → 1; z7 → 253; z8 → 1 | 7051424 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0LE_0RC0RA_1LC1RD_0LB0LE_1LA0LF_1LE---` and `python3 tools/ruledraft/deepview.py 1RB0LE_0RC0RA_1LC1RD_0LB0LE_1LA0LF_1LE---`.

## Visit rules proved in Lean

`lean/VisitRules.lean` (generated by `tools/ruledraft/autoprove.py`): 3 rules, each for every value of its variables and any tape beyond its window; together they apply to 9883 of the 19998 observed consecutive visits.

- `visit_L_1` (5037 visits): `0^inf A> 1 (10)^v1+2 1 (10)^v3+2 0 R` → `0^inf A> 1 (10)^v1+4 0 (10)^v3+1 0 R`
- `visit_L_2` (2419 visits): `0^inf A> 1 (10)^v1+2 1 (10)^v3+2 0 1 R` → `0^inf A> 1 (10)^v1+4 0 (10)^v3+1 0 1 R`
- `visit_L_3` (2427 visits): `0^inf A> 1 (10)^v1+2 1 (10)^v3+2 0 0 R` → `0^inf A> 1 (10)^v1+4 0 (10)^v3+1 0 0 R`
