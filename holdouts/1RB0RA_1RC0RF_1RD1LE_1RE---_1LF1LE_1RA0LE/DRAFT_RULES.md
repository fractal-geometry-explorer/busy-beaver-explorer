# Draft rule table: `1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F08. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A tape of hundreds of blocks of pairs 10 separated by short separators (0, 000, 110, 11 110). A few large blocks at the left roughly halve in size from one to the next (26719, 6670, 6669, 3334, 1683, 823, ...); hundreds of small ones fill the right. The width grows like the square root of the step count. Counter-like, not understood; halting open. Accelerated run: no halt in 1.73e13 steps. Driver: the first five blocks are exactly periodic (64 sweeps) through 1e10 steps; halting needs a rightward sweep to enter a run of three 0s, never seen.

**Why a rule table is or is not there yet.** At 10^9 steps the 17358 visits to the tape ends show 1687 different kinds of change (640 of them first seen in the second half); the 10 most common cover only 72%. Changes stay near the ends (only 3% of visits reach the far half; median 13 words changed). The number of words on the tape keeps growing (1 → 431 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (rleaccel_rec, setting 6) reached about 10^7 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 17360 of 17360 visits (from step 1). **Verdict: open-ended** (new kinds of change keep appearing). Kinds: 1687 in 17358 consecutive same-side pairs; top 5 cover 42%, top 10 72%, kinds seen 3 or more times 91%. Cells not in repeated words: 0.7%.

Words: `a = 10`, `b = 10101010101`, `c = 101010101`, `d = 1`, `e = 1010101`, `f = 010101010`, `g = 10101010111`

Last tape (from the left): `a^6 d^2 0 a^8466 d^4 0 a^2 d^4 0 a^7 0 a^2105 d^2 0 a^11 d^2 0 a^2103 d^4 0 a^5 0 a^18 0 a^1052 d^4 0 b^2 0 a^39 0 a^543 d^2 0 a^16 0 a^36 0 a^8 0 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 2103 | L E→E | N0 a, N4 a | at N1: `0 a^* f^*` → `d^* 0 a^* d^* 0 a^* d^* 0` | x0 at N0 → x0 − 1; x1 at N4 → x1 + 3; z0 → 2; z1 → y0; z2 → 4; z3 → 2; z4 → 4 | 792, 840, 888, … |
| 2 | 2098 | L E→E | N0 a, N6 a | at N1: `0 a^* f^* e^*` → `d^* 0 a^* d^* 0 a^* d^* 0 a^* d^*` | x0 at N0 → x0 − 1; x1 at N6 → x1 + 3; z0 → 2; z1 → y0; z2 → 4; z3 → 2; z4 → 4; z5 → 6; z6 → 2 | 864, 960, 1056, … |
| 3 | 1051 | L E→E | N0 a, M a | at N1: `d^* 0 a^* d^* 0 e^* 0 e^* 0 a^*` → `0 a^* f^* e^* 0 a^* d^*` | x0 at N0 → x0 + 1; x1 at M → x1 − 1; z0 → y1 + 1; z1 → 2; z2 → 2; z3 → 1/4·y1 − 55/4; z4 → 4 | 696, 768, 840, … |
| 4 | 1050 | L E→E | N0 a, M a, M a, M d | at N1: `d^* 0 a^* d^* 0 a^* d^*` → `0 a^* d^* 0 e^*` | x0 at N0 → x0 + 1; x1 at M → x1 − 2; x2 at M → x2 + 1; x3 at M → x3 − 2; z0 → 4·x2 + 47; z1 → 2; z2 → 2 | 760, 832, 904, … |
| 5 | 1049 | L E→E | N0 a, M a, M a, M d | at N1: `0 a^* d^* 0 e^* 0 c^*` → `d^* 0 a^* d^* 0 e^* 0 a^* d^*` | x0 at N0 → x0 − 1; x1 at M → x1 + 4; x2 at M → x2 + 1; x3 at M → x3 − 2; z0 → 2; z1 → 4·x1 + 65; z2 → 2; z3 → 2; z4 → 4; z5 → 4 | 1218, 1442, 1554, … |
| 6 | 1049 | L E→E | N0 a | at N1: `d^* 0 a^* d^* 0 a^* d^* 0 a^* d^* 0 a^* d^*` → `0 a^* d^* 0 e^* 0 c^* 0 a^*` | x0 at N0 → x0 + 1; z0 → y1 + 1; z1 → 2; z2 → 2; z3 → 2; z4 → 1/4·y1 − 16 | 808, 880, 952, … |
| 7 | 1049 | L E→E | N0 a, M a | at N1: `0 a^* d^* 0 e^* 0 c^* 0 a^* 0 a^*` → `d^* 0 a^* d^* 0 e^* 0 a^* d^* 0 a^* 0 a^* d^*` | x0 at N0 → x0 − 1; x1 at M → x1 − 1; z0 → 2; z1 → 4·x1 + 45; z2 → 2; z3 → 2; z4 → 4; z5 → 4; z6 → x1 − 1; z7 → 11; z8 → 4 | 1274, 1386, 1498, … |
| 8 | 1048 | L E→E | N0 a, M d | at N1: `0 a^* d^* 0 e^* 0 a^* 0 a^* d^* 0 a^* 0 a^*` → `d^* 0 a^* d^* 0 e^* 0 e^* 0 a^* d^* 0 a^* d^* 0 a^* d^*` | x0 at N0 → x0 − 1; x1 at M → x1 − 2; z0 → 2; z1 → y0; z2 → 2; z3 → 2; z4 → 2; z5 → 1/4·y0 − 59/4; z6 → 2; z7 → 11; z8 → 2; z9 → 1/4·y0 − 47/4; … | 1800, 1968, 2136, … |
| 9 | 1046 | L E→E | N0 a, M a, M a, M d | at N1: `d^* 0 a^* d^* 0 e^* 0 e^* 0 a^* d^* 0 a^* d^* 0 a^* d^*` → `0 a^* f^* e^* 0 a^* d^* 0 a^* 0 a^*` | x0 at N0 → x0 + 1; x1 at M → x1 + 1; x2 at M → x2 + 1; x3 at M → x3 − 2; z0 → y1 + 1; z1 → 2; z2 → 2; z3 → 1/4·y1 − 63/4; z4 → 2; z5 → 12; z6 → 1/4·y1 − 43/4 | 1356, 1444, 1532, … |
| 10 | 1046 | L E→E | N0 a, M a | at N1: `d^* 0 a^* d^* 0 a^* d^* 0 a^* d^* 0 a^* d^* 0 a^* 0 a^* d^* 0 c^* 0 a^*` → `0 a^* d^* 0 e^* 0 c^* 0 a^* d^* 0 a^* d^* 0 a^* d^* 0 b^* 0 a^* d^*` | x0 at N0 → x0 + 1; x1 at M → x1 − 1; z0 → 8·x1 + 49; z1 → 2; z2 → 2; z3 → 2; z4 → 2·x1 − 4; z5 → 2; z6 → 10; z7 → 4; z8 → 2·x1 − 1; z9 → 2; … | 1388, 1468, 1548, … |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `6` (block size and back symbol chosen by its probe), 830448 macro steps, about 10^7 machine steps, ended by budget. Each token is a run of one 6-cell block. 1567 end visits (10^6 to 10^7 steps); 587 kinds of change, top 10 cover 44%.

Blocks: `a = 101010`, `b = 100101`, `c = 010101`, `d = 001010`, `e = 101001`, `f = 011010`, `g = 101011`, `h = 110101`, `i = 010010`, `j = 010110`, `k = 111010`, `l = 011110`, `m = 110111`, `n = 010100`, `o = 101101`, `p = 111101`, `q = 010111`, `r = 101111`, `s = 001011`, `t = 000010`, `u = 000101`, `v = 100001`, `w = 010000`, `x = 110100`, `y = 101000`, `z = 011111`

Last tape: `a^2 h^1 c^825 q^1 a^1 p^1 c^2 d^1 a^202 p^1 c^3 a^203 p^1 c^1 j^1 a^6 c^101 f^1 a^1 g^1 c^14 n^1 a^56 o^1 c^4 i^1 a^12 p^1 c^3 k^1 a^22 h^1 c^13 f^1 a^20 g^1 h^1 c^7 n^1 a^13 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 90 | L E→E | M c | at N1: `b^* c^* d^* e^* c^* f^* a^* g^* h^* c^* i^* a^* g^* c^* j^* a^*` → `h^* c^* j^* a^* h^* c^* k^* a^* o^* c^* j^* a^* o^* c^* j^* a^* g^* h^*` | x0 at M → x0 − 1; z0 → 1; z1 → 8·x0 + 18; z2 → 1; z3 → 1; z4 → 1; z5 → 2; z6 → 1; z7 → 2·x0; z8 → 1; z9 → 3; z10 → 1; … | 12174, 13038, 13902, … |
| 2 | 90 | L E→E | none | at N1: `b^* c^* f^* g^* c^* n^* a^* g^* c^* d^* a^* c^* l^* a^* r^*` → `h^* c^* q^* a^* p^* c^* a^* h^* c^* i^* a^* c^* j^* a^* g^*` | z0 → 1; z1 → y1; z2 → 1; z3 → 1; z4 → 1; z5 → 2; z6 → 1/4·y1 − 15/4; z7 → 1; z8 → 3; z9 → 1; z10 → 1/4·y1 − 15/4; z11 → 2; … | 14644, 15700, 16756, … |
| 3 | 90 | L E→E | none | at N1: `h^* c^* j^* a^* h^* c^* j^* a^* c^* i^* a^* o^* c^* f^* a^* e^*` → `b^* c^* f^* g^* c^* j^* a^* o^* c^* l^* a^* h^* c^* f^* a^* r^*` | z0 → 1; z1 → y1 + 1; z2 → 1; z3 → 1; z4 → 2; z5 → 1; z6 → 1/4·y1 − 4; z7 → 1; z8 → 3; z9 → 1; z10 → 1/4·y1 − 4; z11 → 1; … | 10732, 11476, 12220, … |
| 4 | 90 | L E→E | none | at N1: `h^* c^* q^* a^* p^* c^* d^* a^* h^* c^* f^* a^* g^* h^* c^* d^* a^* b^*` → `b^* c^* d^* e^* c^* f^* a^* h^* c^* i^* a^* e^* c^* f^* a^* o^*` | z0 → 1; z1 → y1 + 1; z2 → 1; z3 → 1; z4 → 2; z5 → 1; z6 → 1/4·y1 − 17/4; z7 → 1; z8 → 3; z9 → 1; z10 → 1/4·y1 − 17/4; z11 → 1; … | 14836, 15868, 16900, … |
| 5 | 90 | L E→E | none | at N1: `b^* c^* d^* e^* c^* f^* a^* h^* c^* i^*` → `h^* c^* j^* a^* h^* c^* k^* a^* b^* c^* l^*` | z0 → 1; z1 → y1; z2 → 1; z3 → 1; z4 → 1; z5 → 2; z6 → 1; z7 → 1/4·y1 − 9/2; z8 → 1; z9 → 3; z10 → 1 | 12050, 12890, 13730, … |
| 6 | 90 | L E→E | M c | at N1: `b^* c^* d^* e^* c^* i^* a^* h^* c^* f^* a^* r^* c^* n^* a^*` → `h^* c^* j^* a^* h^* c^* j^* a^* o^* c^* j^* a^* o^* c^* a^* g^* h^*` | x0 at M → x0 − 1; z0 → 1; z1 → 8·x0 + 16; z2 → 1; z3 → 1; z4 → 1; z5 → 1; z6 → 1; z7 → 2·x0; z8 → 1; z9 → 3; z10 → 1; … | 15336, 16392, 17448, … |
| 7 | 90 | L E→E | none | at N1: `h^* c^* j^* a^* h^* c^* j^* a^* o^* c^* j^* a^* o^* c^* a^* g^*` → `b^* c^* f^* g^* c^* j^* a^* b^* c^* i^* a^* b^* c^* a^*` | z0 → 1; z1 → y1 + 1; z2 → 1; z3 → 1; z4 → 2; z5 → 1; z6 → 1/4·y1 − 4; z7 → 1; z8 → 3; z9 → 1; z10 → 1/4·y1 − 4; z11 → 1; … | 11356, 12124, 12892, … |
| 8 | 21 | L E→E | none | at N1: `h^* c^* q^* a^* p^* c^* a^* g^* h^* c^* i^* a^* h^* c^* a^* b^* c^* i^* a^* h^* c^* k^* a^* c^* n^*` → `b^* c^* d^* e^* c^* i^* a^* h^* c^* f^* a^* r^* c^* n^* a^* c^* l^* a^* g^* c^* n^* a^* g^* h^* c^* q^*` | z0 → 1; z1 → y1 + 1; z2 → 1; z3 → 1; z4 → 2; z5 → 1; z6 → 1/4·y1 − 15/4; z7 → 1; z8 → 3; z9 → 1; z10 → 1/4·y1 − 19/4; z11 → 1; … | 20708, 24572, 28436, … |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE` and `python3 tools/ruledraft/deepview.py 1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE`.
