# Draft rule table: `1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F11. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** The tape is a row of blocks of 10s; every sweep adds one 1 to the last block (a sweep counter n) and makes one small change further left whose place is set by the binary digits of n, like a binary counter whose digits are pairs of blocks; open. Accelerated run: no halt in 2.08e13 steps.

**Why a rule table is or is not there yet.** At 10^9 steps the 19998 visits to the tape ends show 489 different kinds of change (137 of them first seen in the second half); the 10 most common cover only 58%. Changes stay near the ends (only 8% of visits reach the far half; median 4 words changed). The accelerated run (rleaccel_rec, setting 6b) reached about 10^7 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 20000 of 21984 visits (from step 9912265). **Verdict: scattered** (many kinds of change, none dominant). Kinds: 489 in 19998 consecutive same-side pairs; top 5 cover 50%, top 10 58%, kinds seen 3 or more times 98%. Cells not in repeated words: 0.1%.

Words: `a = 01`, `b = 0101010`, `c = 01010`, `d = 010101010`, `e = 01010101010`

Last tape (from the left): `1 c^2 10 a^4 0 b^3 c^2 1010 b^5 1 a^3 0 c^2 1010 c^2 1 c^2 1 a^10 0 a^9 0 d^2 1 a^28 0 e^2 1 d^2 1 a^6 0 c^2 1 a^6 0 a^25 0 a^13 0 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 4996 | R B→B | N5 a | at N3: `b^*` → `d^*` | x0 at N5 → x0 − 1; z0 → 2 | 7780, 7796, 7812, … |
| 2 | 2498 | R B→B | N7 a, N5 a, N1 a | at N3: `d^*` → `b^*` | x0 at N7 → x0 − 1; x1 at N5 → x1 + 2; x2 at N1 → x2 + 2; z0 → 2 | 7896, 7928, 7960, … |
| 3 | 1367 | R B→B | M a, N7 a, N1 a |  | x0 at M → x0 − 1; x1 at N7 → x1 + 1; x2 at N1 → x2 + 1 | 8216, 8232, 8344, … |
| 4 | 664 | R B→B | M a, N7 a, N1 a | at N3: `d^*` → `b^*` | x0 at M → x0 − 1; x1 at N7 → x1 + 2; x2 at N1 → x2 + 2; z0 → 2 | 8116, 8244, 8308, … |
| 5 | 396 | R B→B | M a, M a, N7 a, N1 a |  | x0 at M → x0 − 1; x1 at M → x1 + 2; x2 at N7 → x2 − 1; x3 at N1 → x3 + 1 | 8812, 8828, 9324, … |
| 6 | 351 | R B→B | N7 a, N1 a | at M: `b^* 1 c^*` → `c^* 1 e^*` | x0 at N7 → x0 − 4; x1 at N1 → x1 + 1; z0 → 2; z1 → 2 | 8516, 8644, 8772, … |
| 7 | 324 | R B→B | M a, N7 a, N1 a | at M: `0010` → `00` | x0 at M → x0 + 2; x1 at N7 → x1 − 1; x2 at N1 → x2 + 1 | 8276, 8532, 8788, … |
| 8 | 323 | R B→B | M a, M a, N7 a, N1 a | at M: `00` → `0 c^* 1` | x0 at M → x0 − 1; x1 at M → x1 − 3; x2 at N7 → x2 − 1; x3 at N1 → x3 + 1; z0 → 2 | 8352, 8608, 8864, … |
| 9 | 316 | R B→B | M a, N1 a | at M: `00` → `0010` | x0 at M → x0 − 1; x1 at N1 → x1 + 1 | 8984, 9240, 9496, … |
| 10 | 312 | R B→B | N7 a, N1 a | at M: `1 c^* 1` → `1010` | x0 at N7 → x0 + 4; x1 at N1 → x1 + 1 | 8424, 8680, 8936, … |

**Phase level, side R.** 793 phase starts (a change of a kind not seen in the last four), 607 kinds of change between consecutive starts, top 10 cover 12%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 10 | R B→B | M a, N7 a, N1 a | at M: `c^* 1 a^* 0 b^* 1 a^* 0 a^* 0 b^* 1 e^* 1` → `b^* 1 a^* 0 d^* 1 a^* 0 a^* 0010 a^* 0` | x0 at M → x0 − 1; x1 at N7 → x1 + 7; x2 at N1 → x2 + 24; z0 → 2; z1 → 31; z2 → 2; z3 → 6; z4 → 10; z5 → 10 | 324844, 521452, 718060, … |
| 2 | 10 | R B→B | M a, N7 a, N1 a | at M: `c^* 1 a^* 0 a^* 0 a^* 0 a^* 0 b^* 1 e^* 1` → `d^* 1 a^* 0 a^* 0 a^* 0 a^* 0010 a^* 0` | x0 at M → x0 − 1; x1 at N7 → x1 + 7; x2 at N1 → x2 + 24; z0 → 2; z1 → 27; z2 → 7; z3 → 10; z4 → 10; z5 → 10 | 336788, 533396, 730004, … |
| 3 | 10 | R B→B | M a, N7 a, N1 a | at M: `b^* 1 a^* 0 d^* 1 a^* 0 a^* 0 b^* 1 e^* 1` → `d^* 1 a^* 0 e^* 1 e^* 1 a^* 0010 a^* 0` | x0 at M → x0 − 1; x1 at N7 → x1 + 7; x2 at N1 → x2 + 24; z0 → 2; z1 → 28; z2 → 2; z3 → 2; z4 → 4; z5 → 10 | 349452, 546060, 742668, … |
| 4 | 10 | R B→B | M a, M a, N1 a | at M: `b^* 1 a^* 0 a^* 0 a^* 0 a^* 0010` → `d^* 1 a^* 0 a^* 0 a^* 0 a^* 0 c^* 1` | x0 at M → x0 − 1; x1 at M → x1 − 3; x2 at N1 → x2 + 32; z0 → 2; z1 → ? (26..29); z2 → ? (6..7); z3 → 11; z4 → 7; z5 → 2 | 515496, 679320, 1039784, … |
| 5 | 9 | R B→B | N7 a, N1 a | at M: `d^* 1 a^* 0 a^* 0 a^* 0 a^* 0 b^* 1 e^* 1` → `b^* 1 a^* 0 a^* 0 a^* 0 a^* 0010 a^* 0` | x0 at N7 → x0 + 7; x1 at N1 → x1 + 24; z0 → 2; z1 → 27; z2 → 7; z3 → 10; z4 → 10; z5 → 10 | 385896, 582504, 779112, … |
| 6 | 9 | R B→B | M a, N7 a, N1 a | at M: `c^* 1 a^* 0 d^* 1 a^* 0 a^* 0 b^* 1 e^* 1` → `b^* 1 a^* 0 e^* 1 e^* 1 a^* 0010 a^* 0` | x0 at M → x0 − 1; x1 at N7 → x1 + 7; x2 at N1 → x2 + 24; z0 → 2; z1 → 28; z2 → 2; z3 → 2; z4 → 4; z5 → 10 | 398572, 595180, 791788, … |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `6b` (block size and back symbol chosen by its probe), 720032 macro steps, about 10^7 machine steps, ended by budget. Each token is a run of one 6-cell block. 1595 end visits (10^6 to 10^7 steps); 531 kinds of change, top 10 cover 26%.

Blocks: `a = 000001`, `b = 010101`, `c = 001010`, `d = 100101`, `e = 010010`, `f = 101001`, `g = 010100`, `h = 101010`, `i = 101000`, `j = 100100`, `k = 001001`, `l = 000101`, `m = 110101`, `n = 011010`, `o = 101101`, `p = 010110`, `q = 101011`, `r = 101100`, `s = 010000`, `t = 110110`, `u = 100010`, `v = 011011`, `w = 010001`

Last tape: `l^1 g^1 h^1 b^1 c^1 d^1 e^1 d^1 e^1 f^1 g^1 h^1 b^2 g^1 f^1 b^1 g^1 d^1 b^1 c^1 h^3 d^1 b^2 g^1 f^1 b^11 c^1 h^1 d^1 b^3 c^1 h^2 d^1 e^1 h^2 f^1 b^8 c^1 h^3 f^1 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 99 | R A→A | N6 h, N3 h, N0 h | at N5: `b^* g^*` → `d^* b^* c^*` | x0 at N6 → x0 − 1; x1 at N3 → x1 − 1; x2 at N0 → x2 + 1; z0 → 1; z1 → 8; z2 → 1 | 7808, 8384, 8960, … |
| 2 | 98 | R A→A | N3 h, N0 h | at N6: `d^* b^* c^*` → `b^* g^*` | x0 at N3 → x0 + 1; x1 at N0 → x1 + 1; z0 → 8; z1 → 1 | 8036, 8612, 9188, … |
| 3 | 49 | R A→A | N3 h, N0 h | at N7: `g^* h^* b^* g^*` → `c^* h^* f^* b^* c^*` | x0 at N3 → x0 − 1; x1 at N0 → x1 + 1; z0 → 1; z1 → 2; z2 → 1; z3 → 8; z4 → 1 | 8824, 9976, 11128, … |
| 4 | 25 | R A→A | N3 h, N0 h | at M: `f^* c^* h^* f^* b^* c^*` → `i^* h^* b^* g^*` | x0 at N3 → x0 + 1; x1 at N0 → x1 + 1; z0 → 1; z1 → 4; z2 → 7; z3 → 1 | 7824, 10128, 12432, … |
| 5 | 25 | R A→A | N0 h | at N7: `i^* h^* b^* g^* h^* f^*` → `j^* h^* f^* b^* g^* h^* d^*` | x0 at N0 → x0 + 1; z0 → 1; z1 → 3; z2 → 1; z3 → 7; z4 → 1; z5 → 4; z6 → 1 | 8868, 11172, 13476, … |
| 6 | 25 | R A→A | N3 h, N0 h | at N7: `i^* h^* b^* g^*` → `b^* e^* h^* f^* b^* c^*` | x0 at N3 → x0 − 1; x1 at N0 → x1 + 1; z0 → 1; z1 → 1; z2 → 2; z3 → 1; z4 → 8; z5 → 1 | 8304, 10608, 12912, … |
| 7 | 25 | R A→A | M h, N0 h | at M: `b^* g^* h^* b^* g^* h^* f^*` → `f^* b^* e^* h^* d^* b^* g^* h^* d^*` | x0 at M → x0 − 1; x1 at N0 → x1 + 1; z0 → 1; z1 → 1; z2 → 1; z3 → 2; z4 → 1; z5 → 7; z6 → 1; z7 → 4; z8 → 1 | 9264, 11568, 13872, … |
| 8 | 25 | R A→A | M h, N3 h, N0 h | at N7: `g^* h^* b^* c^*` → `f^* g^* h^* b^* g^*` | x0 at M → x0 − 1; x1 at N3 → x1 + 1; x2 at N0 → x2 + 1; z0 → 1; z1 → 1; z2 → 3; z3 → 8; z4 → 1 | 9076, 11380, 13684, … |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE` and `python3 tools/ruledraft/deepview.py 1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE`.
