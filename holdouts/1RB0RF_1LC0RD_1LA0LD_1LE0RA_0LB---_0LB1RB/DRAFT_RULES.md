# Draft rule table: `1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LB---_0LB1RB`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F07. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A bouncer over a growing pile of segments of the word 10111110 (the head rewrites them to 10011001 going right and back going left), with a slowly growing counter at the right end; its macro rule is not found yet.

**Why a rule table is or is not there yet.** At 10^9 steps the 16551 visits to the tape ends show 344 different kinds of change (74 of them first seen in the second half); the 10 most common cover only 90%. Changes stay near the ends (only 2% of visits reach the far half; median 4 words changed). The number of words on the tape keeps growing (1 → 293 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (rleaccel_rec, setting 6b) reached about 10^7 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 16553 of 16553 visits (from step 1). **Verdict: scattered** (many kinds of change, none dominant). Kinds: 344 in 16551 consecutive same-side pairs; top 5 cover 76%, top 10 90%, kinds seen 3 or more times 98%. Cells not in repeated words: 0.0%.

Words: `a = 11110101`, `b = 111111111010`, `c = 010111110101`, `d = 1`, `e = 01`, `f = 1111101111`

Last tape (from the left): `d^3 0 d^3 e^2 a^154 d^8 e^2 a^174 d^12 e^2 a^169 d^8 e^2 a^164 d^12 e^2 a^161 d^8 e^2 a^158 d^12 e^2 a^151 d^8 e^2 a^150 d^12 e^2 a^143 d^8 e^2 a^138 d^12 e^2 a^134 d^8 e^2 a^129 d^12 e^2 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 3659 | L A→A | N4 a, M d, M a | at M: `d^* 0` → `e^*` | x0 at N4 → x0 + 1; x1 at M → 8; x2 at M → x2 − 1; z0 → ? (2..4) | 674, 720, 728, … |
| 2 | 3503 | L A→A | N4 a, M a, M d | at M: `0` → `∅` | x0 at N4 → x0 + 1; x1 at M → x1 − 1; x2 at M → x2 + 3 | 1126, 1172, 1402, … |
| 3 | 1910 | L A→A | N4 a, M d | at M: `e^*` → `0` | x0 at N4 → x0 + 1; x1 at M → x1 + 1 | 712, 758, 804, … |
| 4 | 1773 | L A→A | N4 a, M e, M a | at M: `∅` → `0 d^*` | x0 at N4 → x0 + 1; x1 at M → x1 − 2; x2 at M → x2 − 1; z0 → 5 | 1080, 1356, 1402, … |
| 5 | 1760 | L A→A | N4 a, M a, M d | at M: `e^*` → `d^* 0` | x0 at N4 → x0 + 1; x1 at M → x1 − 1; x2 at M → x2 + 1; z0 → 4 | 1908, 1954, 2046, … |
| 6 | 1696 | L A→A | N4 a, M a, M a | at M: `∅` → `d^* 0 d^*` | x0 at N4 → x0 + 1; x1 at M → x1 − 1; x2 at M → x2 − 1; z0 → 4; z1 → 5 | 2000, 2092, 2506, … |
| 7 | 170 | L C→A | N0 d, N2 d | at N3: `∅` → `0 d^*` | x0 at N0 → x0 + 1; x1 at N2 → x1 − 2; z0 → 5 | 17 |
| 8 | 170 | L A→A | N5 e, N6 d | at N3: `0 d^*` → `∅` | x0 at N5 → x0 + 2; x1 at N6 → x1 + 4 | 76 |
| 9 | 170 | L A→A | N5 e | at N4: `d^*` → `a^*` | x0 at N5 → x0 − 5; z0 → 2 | 114 |
| 10 | 169 | L A→A | N3 e, N4 d | at N5: `∅` → `0 d^*` | x0 at N3 → x0 − 2; x1 at N4 → x1 − 8; z0 → 13 | 68 |

**Phase level, side L.** 21 phase starts (a change of a kind not seen in the last four), 20 kinds of change between consecutive starts, top 10 cover 50%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1 | L A→A | many M a, many M d, many M e, many N a | at M: `0 d^* e^*` → `e^* d^* e^* d^* e^* d^* e^* d^* 0` | z0 → 2; z1 → 8; z2 → 2; z3 → 8; z4 → 2; z5 → 20; z6 → 2; z7 → 12 | 1442542 |
| 2 | 1 | L A→A | N4 a, N7 a, M a, M a, M a, M a, M a, M a, M e | at M: `e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* 0 d^* e^* d^*` → `d^* e^* a^* d^* e^* a^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* a^*` | x0 at N4 → x0 + 8; x1 at N7 → x1 + 6; x2 at M → x2 + 3; x3 at M → x3 + 2; x4 at M → x4 − 6; x5 at M → x5 − 4; x6 at M → x6 − 2; x7 at M → x7 + 8; x8 at M → x8 − 2; z0 → 8; z1 → 2; z2 → 10; … | 831472 |
| 3 | 1 | L A→A | many M a, many M d, many M e, many N a | at M: `∅` → `d^* e^* a^* e^* d^* e^* d^* e^* d^*` | z0 → 12; z1 → 2; z2 → 4; z3 → 4; z4 → 4; z5 → 2; z6 → 5; z7 → 4; z8 → 8 | 1690672 |
| 4 | 1 | L A→A | many M a, many M d, many M e, many N a | at M: `d^*` → `0 d^* e^* a^*` | z0 → 5; z1 → 2; z2 → 2 | 406730 |
| 5 | 1 | L A→A | N4 a, N7 a, M a, M a, M a, M a, M a, M a, M a, M a, M a | at M: `0 d^* e^* a^* e^* a^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* a^* e^* d^* e^* d^* e^* 1` → `d^* e^* a^* d^* e^* a^* d^* e^* a^* d^* e^* a^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* 0 d^*` | x0 at N4 → x0 + 15; x1 at N7 → x1 + 4; x2 at M → x2 + 3; x3 at M → x3 + 12; x4 at M → x4 + 4; x5 at M → x5 + 6; x6 at M → x6 + 2; x7 at M → x7 + 15; x8 at M → x8 + 14; x9 at M → x9 + 14; x10 at M → x10 + 12; z0 → 8; … | 6082428 |
| 6 | 1 | L A→A | many F d, many M a, many N a | at M: `e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* 0` → `d^* e^* a^* d^* e^* a^* e^* d^* e^* d^* e^* d^* 0 d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* d^* e^* 1 e^*` | z0 → 8; z1 → 2; z2 → 2; z3 → 12; z4 → 2; z5 → 4; z6 → 4; z7 → 5; z8 → 4; z9 → 8; z10 → 2; z11 → 12 | 4935256 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `6b` (block size and back symbol chosen by its probe), 673412 macro steps, about 10^7 machine steps, ended by budget. Each token is a run of one 6-cell block. 263 end visits (10^6 to 10^7 steps); 238 kinds of change, top 10 cover 13%.

Blocks: `a = 101101`, `b = 011111`, `c = 010111`, `d = 110101`, `e = 111101`, `f = 010101`, `g = 101010`, `h = 101111`, `i = 111110`, `j = 111111`, `k = 111010`, `l = 101011`, `m = 110100`, `n = 110111`, `o = 011010`, `p = 111011`, `q = 010110`

Last tape: `n^1 d^1 e^1 b^1 c^1 d^1 e^1 b^1 c^1 d^1 e^1 b^1 c^1 d^1 e^1 b^1 c^1 d^1 e^1 b^1 c^1 d^1 e^1 b^1 c^1 d^1 e^1 b^1 c^1 d^1 e^1 b^1 c^1 d^1 e^1 b^1 c^1 d^1 e^1 b^1 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 5 | L A→A | N3 j | at N0: `d^* b^* c^*` → `n^* d^* e^*` | x0 at N3 → x0 + 1; z0 → 1; z1 → 1; z2 → 1 | 166 |
| 2 | 5 | L A→A | none | at N3: `j^* c^*` → `b^* c^* d^* j^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 1 | 412 |
| 3 | 5 | L B→A | none | at N0: `f^* e^* b^*` → `n^* d^* c^* j^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 1 | 100 |
| 4 | 5 | L A→A | none | at N2: `c^* j^* e^* b^*` → `e^* b^* f^* c^* j^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 1 | 320 |
| 5 | 4 | L D→A | none | at N0: `c^* d^* j^* d^*` → `n^* d^* e^* f^* b^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 2; z4 → 1 | 308 |
| 6 | 2 | L C→A | M b | at N0: `a^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* f^*` → `d^* b^* c^* j^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^*` | x0 at M → x0 + 1; z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 1; z5 → 1; z6 → 1; z7 → 1; z8 → 1; z9 → 1; z10 → 1; … | 2352 |
| 7 | 2 | L A→A | none | at N6: `j^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^*` → `e^* b^* c^* d^* j^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* f^* b^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 1; z5 → 1; z6 → 1; z7 → 1; z8 → 1; z9 → 1; z10 → 1; z11 → 1; … | 7450 |
| 8 | 2 | L A→A | M f | at M: `j^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* f^* b^*` → `e^* b^* c^* d^* j^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* j^*` | x0 at M → x0 − 1; z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 1; z5 → 1; z6 → 1; z7 → 1; z8 → 1; z9 → 1; z10 → 1; … | 9588, 9864 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LB---_0LB1RB` and `python3 tools/ruledraft/deepview.py 1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LB---_0LB1RB`.
