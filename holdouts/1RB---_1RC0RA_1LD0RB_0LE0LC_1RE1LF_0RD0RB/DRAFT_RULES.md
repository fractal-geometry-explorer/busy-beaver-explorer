# Draft rule table: `1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F06. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A list of (01)^n blocks separated by single 0s grows at the right end; markers (00, 10, 110) run through the list and move copies between neighbouring blocks, while the far part of the list freezes; the mirror image of 1RB0LE_0RC0RA_1LC1RD_0LB0LE_1LA0LF_1LE--- up to the start state.

**Why a rule table is or is not there yet.** At 10^9 steps the visits to the tape ends follow 173 kinds of change, and the 10 most common cover 96% of them, so the run inside a phase is a short rule table (below). Changes stay near the ends (only 0% of visits reach the far half; median 4 words changed). The accelerated run (rleaccel_rec, setting 2) reached about 10^8 steps; between its phase starts there are 41 kinds of change in 43 phases.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 20000 of 69290 visits (from step 704566615). **Verdict: mostly** (a short table covers most of the run, with rare exceptions). Kinds: 173 in 19998 consecutive same-side pairs; top 5 cover 90%, top 10 96%, kinds seen 3 or more times 99%. Cells not in repeated words: 0.1%.

Words: `a = 01`

Last tape (from the left): `10 a^125 0 a^413 0 a^328 0 a^181 0 a^33 0 a^1033 0 a^932 0 a^1469 0 a^224 0 a^1043 0 a^439 0 a^1069 0 a^947 0 a^1310 0 a^2640 0 a^3335 0 a^1377 0 a^372 0 a^587 0 a^3370 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 9874 | R C→C | N3 a, N1 a | at N2: `1` → `0` | x0 at N3 → x0 − 1; x1 at N1 → x1 + 2 | 18, 30, 42, … |
| 2 | 2388 | R C→C | N1 a | at N4: `00 a^* 0` → `10 a^* 1` | x0 at N1 → x0 + 1; z0 → y0 | 64, 84, 100, … |
| 3 | 2368 | R C→C | N5 a, N1 a | at N4: `10 a^* 0` → `00 a^* 1` | x0 at N5 → x0 − 1; x1 at N1 → x1 + 1; z0 → y0 + 1 | 72, 92, 108, … |
| 4 | 1735 | R C→C | N1 a | at M: `00 a^* 0 a^* 0 a^* 0` → `10 a^* 0 a^* 0 a^* 1` | x0 at N1 → x0 + 1; z0 → y0 − 1; z1 → y1 + 1; z2 → y2 | 384, 412, 440, … |
| 5 | 1729 | R C→C | M a, N1 a | at M: `10 a^* 0 a^* 0 a^* 0` → `00 a^* 0 a^* 0 a^* 1` | x0 at M → x0 − 1; x1 at N1 → x1 + 1; z0 → y0; z1 → y1 + 1; z2 → y2 | 396, 424, 452, … |
| 6 | 287 | R C→C | M a, N1 a | at M: `10 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0` → `00 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 1` | x0 at M → x0 − 1; x1 at N1 → x1 + 1; z0 → x0 − 20; z1 → y1 + 1; z2 → y2 − 1; z3 → y3 + 1; z4 → y4 − 1; z5 → y5 + 1; z6 → y6 − 1; z7 → y7 + 1; z8 → y8 | 7748, 7800, 7852, … |
| 7 | 286 | R C→C | N1 a | at M: `00 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0` → `10 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 1` | x0 at N1 → x0 + 1; z0 → y0 − 1; z1 → y1 + 1; z2 → y2 − 1; z3 → y3 + 1; z4 → y4 − 1; z5 → y5 + 1; z6 → y6 − 1; z7 → y7 + 1; z8 → y8 | 7724, 7776, 7828, … |
| 8 | 193 | R C→C | N1 a | at M: `00 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0` → `10 a^* 0 a^* 0 a^* 0 a^* 0 a^* 1` | x0 at N1 → x0 + 1; z0 → y0 − 1; z1 → y1 + 1; z2 → y2 − 1; z3 → y3 + 1; z4 → y4 | 2968, 3004, 3040, … |
| 9 | 192 | R C→C | M a, N1 a | at M: `10 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0` → `00 a^* 0 a^* 0 a^* 0 a^* 0 a^* 1` | x0 at M → x0 − 1; x1 at N1 → x1 + 1; z0 → y0; z1 → y1 + 1; z2 → y2 − 1; z3 → y3 + 1; z4 → y4 | 2984, 3020, 3056, … |
| 10 | 192 | R C→C | M a, N1 a | at M: `10 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0` → `00 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 1` | x0 at M → x0 − 1; x1 at N1 → x1 + 1; z0 → y0; z1 → y1 + 1; z2 → y2 − 1; z3 → y3 + 1; z4 → y4 − 1; z5 → y5 + 1; z6 → y6 | 4584, 4628, 4672, … |

**Phase level, side R.** 52 phase starts (a change of a kind not seen in the last four), 32 kinds of change between consecutive starts, top 10 cover 55%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 6 | R C→C | M a, N7 a, N5 a, N3 a | at N4: `00` → `0` | x0 at M → x0 − 2; x1 at N7 → x1 − 1; x2 at N5 → -1·x2 + x3 + 2; x3 at N3 → 6·x2 + 12 | 9143, 85399, 1310855, … |
| 2 | 4 | R C→C | many F a, many M a, many N a | at N4: `∅` → `0 a^* 0 a^*` | z0 → ? (31..48); z1 → ? (6..9) | 1212006, 1225014, 2439554, … |
| 3 | 3 | R C→C | N7 a, N3 a | at N6: `0 a^*` → `∅` | x0 at N7 → x0 − 1; x1 at N3 → x1 + 42 | 4495 |
| 4 | 3 | R C→C | M a, N7 a, N5 a, N3 a | at N4: `0` → `00` | x0 at M → ? (Δ -64..-13); x1 at N7 → ? (Δ -64..-13); x2 at N5 → ? (Δ 24..126); x3 at N3 → 3·x3 + 8 | 22161, 638321, 845685 |
| 5 | 2 | R C→C | M a, N7 a, N3 a | at N4: `0` → `00` | x0 at M → x0 − 1; x1 at N7 → x1 − 1; x2 at N3 → x2 + 14 | 3201 |
| 6 | 2 | R C→C | M a, M a, M a, N7 a, N5 a, N3 a | at M: `0` → `00` | x0 at M → ? (Δ -20..-3); x1 at M → ? (Δ -20..-3); x2 at M → ? (Δ 4..38); x3 at N7 → ? (Δ 36..880); x4 at N5 → ? (Δ -808..-29); x5 at N3 → ? (Δ 15..18) | 20389, 455437 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `2` (block size and back symbol chosen by its probe), 380770 macro steps, about 10^8 machine steps, ended by budget. Each token is a run of one 2-cell block. 4000 end visits (10^8 to 10^8 steps); 228 kinds of change, top 10 cover 71%.

Blocks: `a = 10`, `b = 01`, `c = 00`, `d = 11`

Last tape: `b^1 c^1 a^125 b^413 c^1 a^328 b^181 c^1 a^33 b^1033 c^1 a^932 b^1469 c^1 a^224 b^1043 c^1 a^439 b^1069 c^1 a^947 b^1310 c^1 a^2640 b^3335 c^1 a^1377 b^372 c^1 a^587 b^3370 c^1 a^1517 b^135 c^1 a^2079 b^76 c^1 a^227 b^585 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1311 | R C→C | N0 b | at N1: `d^*` → `∅` | x0 at N0 → x0 + 2 | 18, 30, 42, … |
| 2 | 393 | R B→B | N1 b, N0 a | at N0: `∅` → `c^*` | x0 at N1 → x0 − 1; x1 at N0 → x1 + 1; z0 → 1 | 18, 30, 42, … |
| 3 | 290 | R C→C | N0 b | at M: `d^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^*` → `c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* d^*` | x0 at N0 → x0 + 1; z0 → 1; z1 → y2; z2 → y3 + 1; z3 → 1; z4 → y5 − 1; z5 → y6 + 1; z6 → 1; z7 → y8 − 1; z8 → y9 + 1; z9 → 1; z10 → y11 − 1; … | 7696, 7748, 7800, … |
| 4 | 288 | R C→C | M a, N0 b | at M: `c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^*` → `d^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* d^*` | x0 at M → x0 − 1; x1 at N0 → x1 + 1; z0 → 1; z1 → 1; z2 → x0 − 20; z3 → y2 + 1; z4 → 1; z5 → y4 − 1; z6 → y5 + 1; z7 → 1; z8 → y7 − 1; z9 → y8 + 1; … | 7724, 7776, 7828, … |
| 5 | 120 | R C→C | N0 b | at M: `d^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^*` → `c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* d^*` | x0 at N0 → x0 + 1; z0 → 1; z1 → y2; z2 → -2·y2 + 932; z3 → 1; z4 → 2·y2 + 1032; z5 → -2·y2 + 1369; z6 → 1; z7 → 2·y2 + 324; z8 → -2·y2 + 943; z9 → 1; z10 → 2·y2 + 539; … | 99960, 100044, 100128, … |
| 6 | 120 | R C→C | M a, N0 b | at M: `c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^*` → `d^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* d^*` | x0 at M → x0 − 1; x1 at N0 → x1 + 1; z0 → 1; z1 → 1; z2 → x0 − 136; z3 → -2·x0 + 1203; z4 → 1; z5 → 2·x0 + 761; z6 → -2·x0 + 1640; z7 → 1; z8 → 2·x0 + 53; z9 → -2·x0 + 1214; … | 100004, 100088, 100172, … |
| 7 | 82 | R B→B | N0 a | at M: `c^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^*` → `a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^*` | x0 at N0 → x0 + 2; z0 → 1; z1 → y1 − 1; z2 → 1; z3 → y3 + 1; z4 → y4 − 1; z5 → 1; z6 → y6 + 1; z7 → y7 − 1; z8 → 1; z9 → y9 + 1; z10 → y10 − 1; … | 8952, 9012, 9072, … |
| 8 | 81 | R B→B | M b, N0 a | at M: `a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^*` → `c^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^*` | x0 at M → x0 − 1; x1 at N0 → x1 + 2; z0 → 1; z1 → y1; z2 → 1; z3 → y3 + 1; z4 → y4 − 1; z5 → 1; z6 → y6 + 1; z7 → y7 − 1; z8 → 1; z9 → y9 + 1; … | 8920, 8980, 9040, … |

**Phase level, side L.** 9 phase starts, 7 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 2 | L D→D | many F a, many F b, many M a, many M b, many N a, many N b | at F0: `∅` → `c^* a^* b^* c^* a^* b^* c^* a^* b^*` | z0 → 1; z1 → 22; z2 → 6; z3 → 1; z4 → 32; z5 → 10; z6 → 1; z7 → 1; z8 → 6 | 3163336, 3223936 |
| 2 | 1 | L D→F | many F a, many F b, many M a, many M b, many N a, many N b |  |  | 291400942 |
| 3 | 1 | L F→D | many F a, many F b, many M a, many M b, many N a, many N b | at F0: `∅` → `c^* a^* b^* c^* a^* b^*` | z0 → 1; z1 → 5; z2 → 10; z3 → 1; z4 → 1; z5 → 6 | 3139552 |
| 4 | 1 | L D→C | none | at N0: `a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^*` → `b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^*` | z0 → 140; z1 → 1; z2 → 382; z3 → 359; z4 → 1; z5 → 150; z6 → 64; z7 → 1; z8 → 1002; z9 → 963; z10 → 1; z11 → 1438; … | 5833714 |
| 5 | 1 | L C→D | many F a, many F b, many M a, many M b, many N a, many N b | at N0: `∅` → `a^* b^* c^* a^*` | z0 → 1; z1 → 138; z2 → 1; z3 → 387 | 2661094 |
| 6 | 1 | L D→D | many F a, many F b, many M a, many M b, many N a, many N b | at F0: `∅` → `b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^*` | z0 → 639; z1 → 1; z2 → 296; z3 → 14; z4 → 1; z5 → 41; z6 → 23; z7 → 1; z8 → 5; z9 → 33; z10 → 1; z11 → 9 | 24857824 |

**Phase level, side R.** 36 phase starts, 34 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 2 | R C→C | many F a, many F b, many M a, many M b, many N a, many N b | at N4: `∅` → `b^* c^* a^* b^* c^* a^* b^* c^* a^*` | z0 → 12; z1 → 1; z2 → 43; z3 → 21; z4 → 1; z5 → 7; z6 → 31; z7 → 1; z8 → 3 | 3166030, 3226750 |
| 2 | 1 | R C→B | F3 a | at F4: `d^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* d^* b^*` → `c^* a^* b^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* a^*` | x0 at F3 → x0 − 3; z0 → 1; z1 → 177; z2 → 310; z3 → 1; z4 → 35; z5 → 1; z6 → 397; z7 → 111; z8 → 1; z9 → 225; z10 → 33; … | 1047008 |
| 3 | 1 | R B→C | F6 b | at F7: `a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* a^*` → `c^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* d^* c^* a^* d^* b^*` | x0 at F6 → x0 − 14; z0 → 1; z1 → 22; z2 → 1; z3 → 424; z4 → 84; z5 → 1; z6 → 252; z7 → 6; z8 → 1; z9 → 117; z10 → 692; … | 3304270 |
| 4 | 1 | R C→B | many F b, many M a, many M b, many N a, many N b | at N4: `d^* c^* a^* d^* b^*` → `b^* a^*` | z0 → 535; z1 → 9 | 232932 |
| 5 | 1 | R B→C | F6 b, M b, M a, M b, M a | at M: `b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* a^*` → `d^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* d^* b^*` | x0 at F6 → x0 − 2; x1 at M → x1 − 2; x2 at M → x2 + 4; x3 at M → x3 − 4; x4 at M → x4 + 2; z0 → 1; z1 → 1; z2 → 121; z3 → 689; z4 → 1; z5 → 1275; z6 → 1126; … | 736612 |
| 6 | 1 | R C→C | many M a, many M b, many N a, many N b | at M: `d^*` → `∅` |  | 2586766 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB` and `python3 tools/ruledraft/deepview.py 1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB`.

## Visit rules proved in Lean

`lean/VisitRules.lean` (generated by `tools/ruledraft/autoprove.py`): 3 rules, each for every value of its variables and any tape beyond its window; together they apply to 7490 of the 19998 observed consecutive visits.

- `visit_R_1` (2388 visits): `L 1 0 (01)^v3+2 1 (01)^v1+2 C> 1 0^inf` → `L 1 0 (01)^v3+1 0 (01)^v1+4 C> 1 0^inf`
- `visit_R_2` (15 visits): `L 0 0 0 (01)^v3+2 1 (01)^v1+2 C> 1 0^inf` → `L 0 0 0 (01)^v3+1 0 (01)^v1+4 C> 1 0^inf`
- `visit_R_3` (5087 visits): `L 0 (01)^v3+2 1 (01)^v1+2 C> 1 0^inf` → `L 0 (01)^v3+1 0 (01)^v1+4 C> 1 0^inf`
