# Draft rule table: `1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F11. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** Every sweep rewrites the tape between two codes: at the left end the numbers are long runs of 0s between short groups of 1s, at the right end they are long runs of 1s between short groups of 0s; the numbers look irregular. Accelerated run: no halt in 1.07e10 steps.

**Why a rule table is or is not there yet.** At 10^9 steps the 10731 visits to the tape ends show 130 different kinds of change (41 of them first seen in the second half); the 10 most common cover only 98%. Changes stay near the ends (only 1% of visits reach the far half; median 3 words changed). The number of words on the tape keeps growing (1137 → 4812 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (rleaccel_rec, setting 6b) reached about 10^6 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 10733 of 23343 visits (from step 21060157). **Verdict: scattered** (many kinds of change, none dominant). Kinds: 130 in 10731 consecutive same-side pairs; top 5 cover 93%, top 10 98%, kinds seen 3 or more times 99%. Cells not in repeated words: 4.1%.

Words: `a = 1`, `b = 01`, `c = 111100101011`, `d = 10101011`, `e = 0`, `f = 101010110000`

Last tape (from the left): `a^12 e^2 a^15 e^2 1 b^12 a^10 e^2 10 a^10 e^2 1 b^8 a^6 e^2 10 a^11 e^2 1 b^12 a^5 e^2 1 b^2 a^9 e^2 1 b^8 a^9 e^2 1 b^2 a^12 e^2 1 b^9 a^16 e^2 1 b^15 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 2658 | R A→B | N3 a, N0 b | at N0: `∅` → `1` | x0 at N3 → x0 + 1; x1 at N0 → x1 − 1 | 22, 46, 82 |
| 2 | 2658 | R B→A | N4 a, N1 b | at N0: `∅` → `e^* 101` | x0 at N4 → x0 + 1; x1 at N1 → x1 − 1; z0 → 2 | 48, 72, 108 |
| 3 | 2658 | R A→B | none | at N2: `1 e^* 101` → `a^* e^* a^*` | z0 → 2; z1 → 2; z2 → 2 | 10 |
| 4 | 1329 | R B→A | N6 a, N3 b, N2 a | at N0: `a^*` → `1 b^*` | x0 at N6 → x0 + 2; x1 at N3 → x1 − 3; x2 at N2 → x2 + 1; z0 → 4 | 156, 228 |
| 5 | 665 | R B→A | M a, N7 b, N6 a, N3 b | at N2: `a^* e^* a^*` → `∅` | x0 at M → x0 + 4; x1 at N7 → x1 − 6; x2 at N6 → x2 + 2; x3 at N3 → x3 + 8 | 542 |
| 6 | 332 | R B→A | M a, M b, M a, M b, M a, N7 b, N6 a, N3 b, N2 a | at N0: `a^*` → `1 b^*` | x0 at M → x0 + 8; x1 at M → x1 − 12; x2 at M → x2 − 16; x3 at M → x3 − 6; x4 at M → x4 − 2; x5 at N7 → x5 − 3; x6 at N6 → x6 + 2; x7 at N3 → x7 + 3; x8 at N2 → x8 + 11; z0 → 19 | 2994 |
| 7 | 93 | R B→A | many M a, many M b, many N a, many N b | at N0: `a^*` → `1 b^* a^* e^* 1 b^*` | z0 → 2; z1 → 13; z2 → 2; z3 → 19 | 25644, 318442 |
| 8 | 83 | R B→A | many M a, many M b, many N a, many N b | at N2: `a^* e^* a^*` → `∅` |  | 25956 |
| 9 | 40 | R B→A | many M a, many M b, many N a, many N b | at N0: `a^*` → `1 b^*` | z0 → 19 | 158324, 434300, 647036, … |
| 10 | 25 | L E→E | N1 e, N2 a | at N2: `∅` → `1 b^*` | x0 at N1 → x0 − 3; x1 at N2 → x1 + 1; z0 → 3 | 75 |

**Phase level, side R.** 2656 phase starts (a change of a kind not seen in the last four), 89 kinds of change between consecutive starts, top 10 cover 97%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1327 | R A→A | N3 a, N0 b | at N0: `∅` → `a^* e^* 1 b^*` | x0 at N3 → x0 + 4; x1 at N0 → x1 − 5; z0 → 3; z1 → 2; z2 → 4 | 284, 428 |
| 2 | 664 | R A→A | N7 a, N4 b, N3 a, N0 b |  | x0 at N7 → x0 + 4; x1 at N4 → x1 − 6; x2 at N3 → x2 + 4; x3 at N0 → x3 + 6 | 622 |
| 3 | 332 | R A→A | M a, M b, M a, M b, N7 a, N4 b, N3 a, N0 b | at N0: `∅` → `a^* e^* 1 b^*` | x0 at M → x0 + 8; x1 at M → x1 − 12; x2 at M → x2 − 16; x3 at M → x3 − 6; x4 at N7 → x4 − 2; x5 at N4 → x5 − 3; x6 at N3 → x6 + 4; x7 at N0 → x7 + 1; z0 → 13; z1 → 2; z2 → 19 | 3074 |
| 4 | 93 | R A→A | many M a, many M b, many N a, many N b | at N0: `∅` → `a^* e^* 1 b^* a^* e^* 1 b^*` | z0 → 5; z1 → 2; z2 → 2; z3 → 13; z4 → 2; z5 → 19 | 25724, 318522 |
| 5 | 83 | R A→A | many M a, many M b, many N a, many N b |  |  | 26036 |
| 6 | 40 | R A→A | many M a, many M b, many N a, many N b | at N0: `∅` → `a^* e^* 1 b^*` | z0 → 13; z1 → 2; z2 → 19 | 158404, 434380, 647116, … |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `6b` (block size and back symbol chosen by its probe), 480920 macro steps, about 10^6 machine steps, ended by budget. Each token is a run of one 6-cell block. 462 end visits (10^5 to 10^6 steps); 76 kinds of change, top 10 cover 74%.

Blocks: `a = 111111`, `b = 111110`, `c = 010101`, `d = 100101`, `e = 011111`, `f = 010111`, `g = 111001`, `h = 001111`, `i = 110010`, `j = 101111`, `k = 001010`, `l = 101010`, `m = 000000`, `n = 110000`, `o = 000010`, `p = 101011`, `q = 111010`, `r = 101110`, `s = 000001`, `t = 101100`, `u = 111100`, `v = 000101`, `w = 010110`, `x = 011000`, `y = 011101`, `z = 110101`

Last tape: `h^1 d^1 f^1 a^1 k^1 p^1 a^1 i^1 j^1 a^1 g^1 c^3 e^1 b^1 f^1 a^1 g^1 c^3 f^1 a^4 g^1 c^2 f^1 b^1 c^2 b^1 c^1 b^1 c^1 a^1 d^1 c^1 e^1 i^1 l^1 p^1 a^1 g^1 c^2 f^1 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 51 | R A→C | none | at N1: `i^* l^*` → `g^* c^* f^* k^*` | z0 → 1; z1 → ? (2..5); z2 → 1; z3 → 1 | 84, 120 |
| 2 | 51 | R C→A | none | at N3: `g^* c^* f^* k^*` → `b^* c^* b^* c^* i^*` | z0 → 1; z1 → ? (2..5); z2 → 1; z3 → 1; z4 → 1 | 234, 306 |
| 3 | 50 | R C→A | N0 l | at N1: `k^*` → `g^* c^* f^* i^*` | x0 at N0 → 1; z0 → 1; z1 → ? (1..4); z2 → 1; z3 → 1 | 258, 366 |
| 4 | 50 | R A→C | none | at N1: `i^* l^*` → `g^* f^* k^*` | z0 → 1; z1 → 1; z2 → 1 | 60 |
| 5 | 26 | R A→C | N3 a | at N2: `b^* c^* i^*` → `d^* c^* e^* k^* l^*` | x0 at N3 → x0 + 1; z0 → 1; z1 → 4; z2 → 1; z3 → 1; z4 → 1 | 252 |
| 6 | 26 | R C→A | N0 l | at N4: `d^* c^* e^* k^*` → `b^* c^* a^* i^*` | x0 at N0 → x0 + 2; z0 → 1; z1 → 3; z2 → 1; z3 → 1 | 644 |
| 7 | 25 | R C→A | N6 a | at N5: `g^* c^* f^* g^* f^* k^*` → `d^* c^* e^* b^* c^* i^*` | x0 at N6 → x0 + 1; z0 → 1; z1 → 2; z2 → 1; z3 → 1; z4 → 3; z5 → 1 | 668 |
| 8 | 25 | R A→C | none | at N2: `b^* c^* i^*` → `a^* d^* c^* e^* k^* l^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 1; z5 → 1 | 180 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---` and `python3 tools/ruledraft/deepview.py 1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---`.
