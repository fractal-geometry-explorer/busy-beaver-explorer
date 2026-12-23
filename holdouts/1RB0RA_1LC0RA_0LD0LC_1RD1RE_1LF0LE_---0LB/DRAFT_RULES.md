# Draft rule table: `1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F11. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** The mirror image of 1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF, started one step later: its run is that machine's run with one extra 1 at the far wall; a halt needs an E-run, which has only happened at the wall. Accelerated run: no halt in 6.28e16 steps.

**Why a rule table is or is not there yet.** At 10^9 steps the 19999 visits to the tape ends show 42 different kinds of change (12 of them first seen in the second half); the 10 most common cover only 99%. Changes stay near the ends (only 2% of visits reach the far half; median 3 words changed). The accelerated run (rleaccel_rec, setting 4b) reached about 10^9 steps; between its phase starts there are 24 kinds of change in 809 phases, a candidate phase map.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 20000 of 32566 visits (from step 177698744). **Verdict: scattered** (many kinds of change, none dominant). Kinds: 42 in 19999 consecutive same-side pairs; top 5 cover 91%, top 10 99%, kinds seen 3 or more times 100%. Cells not in repeated words: 0.3%.

Words: `a = 01`, `b = 1101`, `c = 1`

Last tape (from the left): `c^7 0 c^2 a^2 0 a^28 b^7 00 a^44 0 a^153 c^2 010 a^1042 c^2 010 a^941 00 c^3 010 a^1918 b^3 0 a^624 b^1065 10 c^3 0 c^3 0 c^3 0 c^3 0 c^3 0 c^3 0 c^3 0 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 5000 | R B→B | none | at N2: `0010 a^* 1` → `00 c^* 0100 c^*` | z0 → 3; z1 → 2 | 22 |
| 2 | 5000 | R B→B | none | at N3: `00 c^* 0100 c^*` → `c^* 0100 a^* 1` | z0 → 4; z1 → 2 | 34 |
| 3 | 5000 | R B→B | none | at N2: `0100 a^* 1` → `a^* 10100 c^*` | z0 → 2; z1 → 2 | 22 |
| 4 | 2306 | R B→B | N7 a, N4 a | at N3: `c^* a^* 10100 c^*` → `0010 a^* 1` | x0 at N7 → x0 + 6; x1 at N4 → x1 − 2; z0 → 2 | 172, 212, 252, … |
| 5 | 810 | R B→B | none | at M: `0010 a^* b^* 0 a^* 0 a^* c^* a^* 10100 c^*` → `c^* 0100 a^* b^* 0 a^* 0 a^* 0010 a^* 1` | z0 → 4; z1 → y0 + 2; z2 → 2; z3 → y2 − 2; z4 → y3 + 2; z5 → 2 | 131920, 131960, 132000, … |
| 6 | 532 | R B→B | none | at M: `010 a^* 0 a^* b^* 0 a^* 0 a^* c^* a^* 10100 c^*` → `0 c^* 0 c^* 010 a^* 0 a^* b^* 0 a^* 0 a^* 0010 a^* 1` | z0 → 3; z1 → 3; z2 → y0 − 2; z3 → -1·y0 + 9000; z4 → 2; z5 → y0 + 11708; z6 → -1·y0 + 2141; z7 → 2 | 367100 |
| 7 | 530 | R B→B | M b, M a, M a, M a, N6 a, N4 a | at N3: `c^* a^* 10100 c^*` → `0010 a^* 1` | x0 at M → x0 + 2; x1 at M → x1 − 4; x2 at M → x2 + 2; x3 at M → x3 + 2; x4 at N6 → x4 − 2; x5 at N4 → x5 + 2; z0 → 2 | 367096 |
| 8 | 270 | R B→B | none | at M: `00 c^* 010 a^* b^* 0 a^* 0 a^* c^* 0100 a^* b^* 0 a^* 0 a^* c^* a^* 10100 c^*` → `c^* a^* 1010 a^* b^* 0 a^* 0 a^* 0010 a^* b^* 0 a^* 0 a^* 0010 a^* 1` | z0 → 4; z1 → 2; z2 → y1 + 2; z3 → 2; z4 → -1·y1 + 1915; z5 → y1 + 420; z6 → 2·y1 + 2615; z7 → 2; z8 → -2·y1 + 4249; z9 → 2·y1 + 366; z10 → 2 | 190426, 190546, 190666, … |
| 9 | 172 | R B→B | M a, M a | at M: `c^* a^* 1010 a^* b^* 0 a^* 0 a^* c^* 0100 a^* b^* 0 a^* 0 a^* c^* a^* 10100 c^*` → `00 c^* 010 a^* b^* 0 a^* 0 a^* 0010 a^* b^* 0 a^* 0 a^* 0010 a^* 1` | x0 at M → x0 + 6; x1 at M → x1 − 2; z0 → 3; z1 → ? (no small affine law); z2 → 2; z3 → ? (no small affine law); z4 → ? (no small affine law); z5 → ? (no small affine law); z6 → 2; z7 → ? (no small affine law); z8 → ? (no small affine law); z9 → 2 | 228024, 228104, 228184, … |
| 10 | 102 | R B→B | M a, M a | at M: `c^* 0100 a^* b^* 0 a^* 0 a^* c^* a^* 10100 c^*` → `0010 a^* b^* 0 a^* 0 a^* 0010 a^* 1` | x0 at M → x0 + 6; x1 at M → x1 − 2; z0 → ? (no small affine law); z1 → 2; z2 → ? (no small affine law); z3 → ? (no small affine law); z4 → 2 | 203718 |

**Phase level, side R.** 1633 phase starts (a change of a kind not seen in the last four), 39 kinds of change between consecutive starts, top 10 cover 98%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 809 | R B→B | M a, N5 a, N3 a | at M: `0010` → `c^* 0100` | x0 at M → x0 + 2; x1 at N5 → x1 − 2; x2 at N3 → x2 + 2; z0 → 4 | 132038, 132078, 132118, … |
| 2 | 270 | R B→B | M a, N5 a, N3 a | at M: `00 c^* 010 a^* b^* 0 a^* 0 a^* c^* 0100` → `c^* a^* 1010 a^* b^* 0 a^* 0 a^* 0010` | x0 at M → x0 + 2; x1 at N5 → x1 − 2; x2 at N3 → x2 + 2; z0 → 4; z1 → 2; z2 → ? (no small affine law); z3 → 2; z4 → ? (no small affine law); z5 → ? (no small affine law) | 190504, 190624, 190744, … |
| 3 | 172 | R B→B | M a, M a, M a, N5 a, N3 a | at M: `c^* a^* 1010 a^* b^* 0 a^* 0 a^* c^* 0100` → `00 c^* 010 a^* b^* 0 a^* 0 a^* 0010` | x0 at M → x0 + 6; x1 at M → x1 − 2; x2 at M → x2 + 2; x3 at N5 → x3 − 2; x4 at N3 → x4 + 2; z0 → 3; z1 → ? (no small affine law); z2 → 2; z3 → ? (no small affine law); z4 → ? (no small affine law) | 228102, 228182, 228262, … |
| 4 | 102 | R B→B | M a, M a, M a, N5 a, N3 a | at M: `c^* 0100` → `0010` | x0 at M → x0 + 6; x1 at M → x1 − 2; x2 at M → x2 + 2; x3 at N5 → x3 − 2; x4 at N3 → x4 + 2 | 203796 |
| 5 | 80 | R B→B | M a, N5 a, N3 a | at M: `010 a^* c^* 010 a^* b^* 0 a^* 0 a^* c^* 0100` → `0 c^* 0 c^* 010 a^* c^* 010 a^* b^* 0 a^* 0 a^* 0010` | x0 at M → x0 + 2; x1 at N5 → x1 − 2; x2 at N3 → x2 + 2; z0 → 3; z1 → 3; z2 → ? (no small affine law); z3 → 2; z4 → ? (no small affine law); z5 → 2; z6 → ? (no small affine law); z7 → ? (no small affine law) | 187144, 187184, 187224, … |
| 6 | 80 | R B→B | M a, N5 a, N3 a | at M: `0 c^* 0 c^* 0 c^* 0 c^* 0 c^* 0 c^* a^* c^* 0100` → `a^* 0010` | x0 at M → x0 + 2; x1 at N5 → x1 − 2; x2 at N3 → x2 + 2; z0 → 4·x0 − 35979 | 367738, 368098, 368458, … |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `4b` (block size and back symbol chosen by its probe), 300079 macro steps, about 10^9 machine steps, ended by budget. Each token is a run of one 4-cell block. 4000 end visits (10^8 to 10^9 steps); 40 kinds of change, top 10 cover 99%.

Blocks: `a = 1111`, `b = 1110`, `c = 1101`, `d = 0100`, `e = 1010`, `f = 1011`, `g = 0101`, `h = 0111`, `i = 0110`, `j = 0010`, `k = 1001`, `l = 0001`, `m = 0011`, `n = 1000`

Last tape: `a^1 b^1 c^1 d^1 e^13 f^7 e^1 j^1 e^21 k^1 g^76 c^1 j^1 e^910 b^1 k^1 g^340 m^1 e^1 g^1222 c^2 j^1 e^1248 g^1818 j^1 g^5642 h^2 d^1 e^4711 k^1 g^2212 h^1 c^1 l^1 g^1`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 2000 | R B→B | none | at N2: `d^* k^*` → `h^* c^* l^*` | z0 → 1; z1 → 1; z2 → 1 | 56 |
| 2 | 990 | R B→B | none | at M: `j^* g^* h^* d^* e^* k^* g^* h^* c^* l^*` → `a^* d^* g^* h^* d^* e^* k^* g^* d^* k^*` | z0 → 1; z1 → 1; z2 → y1 + 1; z3 → 2; z4 → 1; z5 → y4 − 1; z6 → 1; z7 → y6 + 1; z8 → 1; z9 → 1 | 127942, 127982, 128022, … |
| 3 | 401 | R B→B | none | at M: `m^* e^* g^* c^* j^* e^* g^* a^* d^* g^* h^* d^* e^* k^* g^* h^* c^* l^*` → `a^* g^* e^* g^* c^* j^* e^* g^* j^* g^* h^* d^* e^* k^* g^* d^* k^*` | z0 → 1; z1 → 1; z2 → 1; z3 → y2 + 1; z4 → 2; z5 → 1; z6 → y5 − 1; z7 → y6 + 1; z8 → 1; z9 → y9 + 1; z10 → 2; z11 → 1; … | 190328, 190448, 190568, … |
| 4 | 302 | R B→B | M e, M g | at M: `a^* g^* e^* g^* c^* j^* e^* g^* a^* d^* g^* h^* d^* e^* k^* g^* h^* c^* l^*` → `m^* e^* g^* c^* j^* e^* g^* j^* g^* h^* d^* e^* k^* g^* d^* k^*` | x0 at M → x0 + 3; x1 at M → x1 − 1; z0 → 1; z1 → 1; z2 → y3 + 1; z3 → 2; z4 → 1; z5 → y6 − 1; z6 → y7 + 1; z7 → 1; z8 → y10 + 1; z9 → 2; … | 228046, 228126, 228206, … |
| 5 | 179 | R B→B | M c, M e, M g, M e, M g | at M: `a^* d^* g^* h^* d^* e^* k^* g^* h^* c^* l^*` → `j^* g^* h^* d^* e^* k^* g^* d^* k^*` | x0 at M → x0 + 2; x1 at M → x1 − 1; x2 at M → x2 + 1; x3 at M → x3 − 1; x4 at M → x4 + 1; z0 → 1; z1 → x0 + 1669; z2 → 2; z3 → 1; z4 → -1·x0 + 1762; z5 → 1; z6 → x0 + 544; … | 183088, 183128, 183168, … |
| 6 | 76 | R B→B | M c, M g | at M: `a^* g^* e^* g^* c^* j^* e^* g^* a^* d^* g^* h^* d^* e^* k^* g^* h^* c^* l^*` → `m^* e^* g^* c^* j^* e^* g^* j^* g^* h^* d^* e^* k^* g^* d^* k^*` | x0 at M → x0 − 6; x1 at M → x1 + 8; z0 → 1; z1 → 1; z2 → -1/3·x0 + 573; z3 → 2; z4 → 1; z5 → 1/3·x0 + 385; z6 → -1/3·x0 + 782; z7 → 1; z8 → -2/3·x0 + 2451; z9 → 2; … | 191008, 191448, 191888, … |
| 7 | 11 | R B→B | M h, M g, M e, M g | at M: `a^* g^* e^* g^* c^* j^* e^* g^* a^* d^* g^* h^* d^* e^* k^* g^* h^* c^* l^*` → `m^* e^* g^* c^* j^* e^* g^* j^* g^* h^* d^* e^* k^* g^* d^* k^*` | x0 at M → x0 − 4; x1 at M → x1 + 6; x2 at M → x2 − 1; x3 at M → x3 + 1; z0 → 1; z1 → 1; z2 → ? (no small affine law); z3 → 2; z4 → 1; z5 → ? (no small affine law); z6 → ? (no small affine law); z7 → 1; … | 226056, 226296, 226536, … |
| 8 | 4 | R B→B | M b, M g, M e, M g, N6 e, N4 g | at N3: `h^* c^* l^*` → `d^* k^*` | x0 at M → ? (Δ 2..1056); x1 at M → ? (Δ -1056..-2); x2 at M → ? (Δ 1..528); x3 at M → ? (Δ 1..528); x4 at N6 → ? (Δ -528..-1); x5 at N4 → ? (Δ 1..528); z0 → 1; z1 → 1 | 367118, 193867816 |

**Phase level, side R.** 810 phase starts, 24 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 400 | R B→B | M g, M e, M g, M g, N5 e, N3 g | at M: `m^*` → `a^* g^*` | x0 at M → x0 + 1; x1 at M → x1 − 1; x2 at M → x2 + 1; x3 at M → x3 + 2; x4 at N5 → x4 − 2; x5 at N3 → x5 + 2; z0 → 1; z1 → 1 | 325622, 325822, 326022, … |
| 2 | 301 | R B→B | M e, M g, M g, M e, M g, M g, N5 e, N3 g | at M: `a^* g^*` → `m^*` | x0 at M → x0 + 3; x1 at M → x1 − 1; x2 at M → x2 + 1; x3 at M → x3 − 1; x4 at M → x4 + 1; x5 at M → x5 + 2; x6 at N5 → x6 − 2; x7 at N3 → x7 + 2; z0 → 1 | 371300, 371460, 371620, … |
| 3 | 76 | R B→B | M c, M g, M g, M e, M g, M g, N5 e, N3 g | at M: `a^* g^*` → `m^*` | x0 at M → x0 − 6; x1 at M → x1 + 8; x2 at M → x2 + 1; x3 at M → x3 − 1; x4 at M → x4 + 1; x5 at M → x5 + 2; x6 at N5 → x6 − 2; x7 at N3 → x7 + 2; z0 → 1 | 326422, 326942, 327462, … |
| 4 | 11 | R B→B | M h, M g, M e, M g, M g, M e, M g, M g, N5 e, N3 g | at M: `a^* g^*` → `m^*` | x0 at M → x0 − 4; x1 at M → x1 + 6; x2 at M → x2 − 1; x3 at M → x3 + 1; x4 at M → x4 + 1; x5 at M → x5 − 1; x6 at M → x6 + 1; x7 at M → x7 + 2; x8 at N5 → x8 − 2; x9 at N3 → x9 + 2; z0 → 1 | 367870, 368190, 368510, … |
| 5 | 2 | R B→B | M f, M e, M g, M e, M g, M g, M e, M g, M g, N5 e, N3 g | at M: `a^* g^*` → `m^*` | x0 at M → x0 − 6; x1 at M → x1 + 7; x2 at M → x2 + 1; x3 at M → x3 − 1; x4 at M → x4 + 1; x5 at M → x5 + 1; x6 at M → x6 − 1; x7 at M → x7 + 1; x8 at M → x8 + 2; x9 at N5 → x9 − 2; x10 at N3 → x10 + 2; z0 → 1 | 371736, 372096 |
| 6 | 1 | R B→B | M c, M g, M e, M g, M g, N5 e, N3 g | at M: `j^* f^*` → `m^*` | x0 at M → x0 + 2; x1 at M → x1 + 1; x2 at M → x2 − 1; x3 at M → x3 + 1; x4 at M → x4 + 2; x5 at N5 → x5 − 2; x6 at N3 → x6 + 2; z0 → 1 | 325542 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB` and `python3 tools/ruledraft/deepview.py 1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB`.
