# Draft rule table: `1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F11. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A bouncer whose first block grows by one cell per sweep; behind it a region of defects in the 1010... background, moved one cell at a time by a zig-zagging head, grows about logarithmically and looks irregular. Accelerated run: no halt in 5.18e13 steps.

**Why a rule table is or is not there yet.** At 10^9 steps the 19998 visits to the tape ends show 322 different kinds of change (91 of them first seen in the second half); the 10 most common cover only 67%. Changes stay near the ends (only 10% of visits reach the far half; median 4 words changed). The accelerated run (rleaccel_rec, setting 4b) reached about 10^8 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 20000 of 21978 visits (from step 9907056). **Verdict: scattered** (many kinds of change, none dominant). Kinds: 322 in 19998 consecutive same-side pairs; top 5 cover 58%, top 10 67%, kinds seen 3 or more times 99%. Cells not in repeated words: 0.1%.

Words: `a = 10`, `b = 0101010`, `c = 01010`, `d = 010101010`, `e = 01010101010`

Last tape (from the left): `1 a^21909 0 a^8 0 a^13 0 a^24 0 a^11 0100 a^10 0 a^12 e^2 a^28 c^2 a^8 0 a^13 0 a^5 c^2 a^2 c^2 a^5 b^5 10 c^2 10 b^3 100 a^3 0 a^2 1`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 4996 | L F→F | N1 a, N3 a, N5 a |  | x0 at N1 → x0 + 1; x1 at N3 → x1 + 1; x2 at N5 → x2 − 1 | 7780, 7796, 7812, … |
| 2 | 2498 | L F→F | N1 a, N7 a, M a |  | x0 at N1 → x0 + 1; x1 at N7 → x1 + 1; x2 at M → x2 − 1 | 8200, 8248, 8264, … |
| 3 | 2498 | L F→F | N1 a, N3 a, N5 a, N7 a |  | x0 at N1 → x0 + 1; x1 at N3 → x1 − 1; x2 at N5 → x2 + 2; x3 at N7 → x3 − 1 | 7896, 7928, 7960, … |
| 4 | 1248 | L F→F | N1 a, N3 a, N7 a, M a |  | x0 at N1 → x0 + 1; x1 at N3 → x1 − 1; x2 at N7 → x2 + 2; x3 at M → x3 − 1 | 8148, 8212, 8276, … |
| 5 | 400 | L F→F | N1 a, N7 a, M a, M a |  | x0 at N1 → x0 + 1; x1 at N7 → x1 − 1; x2 at M → x2 + 2; x3 at M → x3 − 1 | 8844, 8860, 9356, … |
| 6 | 362 | L F→F | N1 a, N7 a, M a, M a | at M: `b^*` → `c^*` | x0 at N1 → x0 + 1; x1 at N7 → x1 − 1; x2 at M → x2 + 2; x3 at M → x3 + 1; z0 → 2 | 8292, 8548, 8804, … |
| 7 | 360 | L F→F | N1 a, N7 a, M a, M a | at M: `0 a^* 0` → `e^*` | x0 at N1 → x0 + 1; x1 at N7 → x1 − 1; x2 at M → x2 + 2; x3 at M → x3 − 5; z0 → 2 | 8420, 8676, 8932, … |
| 8 | 348 | L F→F | N1 a, M a, M a | at M: `0 a^* 0` → `e^*` | x0 at N1 → x0 + 1; x1 at M → ? (Δ -3..1); x2 at M → ? (Δ -5..-1); z0 → 2 | 9396, 9908, 10024, … |
| 9 | 325 | L F→F | N1 a, N7 a, M a | at M: `0100` → `00` | x0 at N1 → x0 + 1; x1 at N7 → x1 − 1; x2 at M → x2 + 2 | 8308, 8564, 8820, … |
| 10 | 325 | L F→F | N1 a, M a | at M: `00` → `0100` | x0 at N1 → x0 + 1; x1 at M → x1 − 1 | 9016, 9272, 9528, … |

**Phase level, side L.** 1486 phase starts (a change of a kind not seen in the last four), 683 kinds of change between consecutive starts, top 10 cover 15%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 38 | L F→F | N1 a, N7 a, M a, M a | at M: `b^* a^* 0 a^* 0 a^* 0` → `d^* a^* 0 a^* e^*` | x0 at N1 → x0 + 8; x1 at N7 → x1 + 1; x2 at M → x2 − 2; x3 at M → x3 − 5; z0 → 2; z1 → 7; z2 → 9; z3 → 2 | 70744, 87128, 119896, … |
| 2 | 38 | L F→F | N1 a, N7 a, M a, M a | at M: `b^*` → `d^*` | x0 at N1 → x0 + 8; x1 at N7 → x1 + 1; x2 at M → x2 − 2; x3 at M → x3 − 1; z0 → 2 | 78936, 95320, 128088, … |
| 3 | 37 | L F→F | N1 a, N7 a, M a, M a | at M: `b^* a^* 0 a^* d^*` → `d^* a^* 0 a^* 0 a^* 0` | x0 at N1 → x0 + 8; x1 at N7 → x1 + 1; x2 at M → x2 − 2; x3 at M → x3 + 3; z0 → 2; z1 → 7; z2 → 10; z3 → 6 | 83092, 132244, 148628, … |
| 4 | 27 | L F→F | N1 a, N7 a, M a, M a, M a | at M: `d^*` → `0100` | x0 at N1 → x0 + 7; x1 at N7 → x1 − 1; x2 at M → x2 + 3; x3 at M → x3 + 6; x4 at M → x4 − 1 | 109200, 112784, 148624, … |
| 5 | 19 | L F→F | N1 a, M a, M a, M a, M a | at M: `0100 a^* 0 a^* d^*` → `e^* a^* 0 a^* e^*` | x0 at N1 → x0 + 16; x1 at M → x1 − 3; x2 at M → x2 − 2; x3 at M → x3 + 1; x4 at M → x4 − 1; z0 → 2; z1 → 4; z2 → 10; z3 → 2 | 247536, 313088, 345888, … |
| 6 | 17 | L F→F | N1 a, M a, M a, M a, M a | at M: `0100 a^* 0 a^* d^*` → `e^* a^* 0 a^* 0 a^* 0` | x0 at N1 → x0 + 15; x1 at M → x1 − 3; x2 at M → x2 + 3; x3 at M → x3 + 1; x4 at M → x4 − 1; z0 → 2; z1 → 3; z2 → 12; z3 → 6 | 311592, 373032, 403784, … |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `4b` (block size and back symbol chosen by its probe), 1136659 macro steps, about 10^8 machine steps, ended by budget. Each token is a run of one 4-cell block. 4000 end visits (10^6 to 10^8 steps); 481 kinds of change, top 10 cover 51%.

Blocks: `a = 0101`, `b = 0010`, `c = 1010`, `d = 1001`, `e = 0100`, `f = 0001`, `g = 0110`, `h = 1101`, `i = 1011`, `j = 0011`, `k = 1000`

Last tape: `a^4383 b^1 c^3 a^6 e^1 c^12 d^1 a^4 b^1 c^1 a^4 e^1 c^6 a^1 e^1 c^17 a^2 b^1 c^4 a^7 e^1 c^2 b^1 c^2 d^1 a^1 b^1 c^2 d^1 a^1 b^1 c^1 a^2 b^1 c^1 a^1 b^1 c^1 a^2 b^1 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 498 | L E→E | N0 a, N6 c, N7 a | at N3: `d^* a^* b^*` → `a^* e^*` | x0 at N0 → x0 + 1; x1 at N6 → x1 + 2; x2 at N7 → x2 − 1; z0 → 6; z1 → 1 | 7308, 7436, 7564, … |
| 2 | 498 | L E→E | N0 a, N7 a | at N3: `d^* a^* e^* c^*` → `a^* b^* c^* d^*` | x0 at N0 → x0 + 1; x1 at N7 → x1 − 1; z0 → 7; z1 → 1; z2 → 12; z3 → 1 | 7136, 7264, 7392, … |
| 3 | 188 | L E→E | N0 a, M a, M c | at N3: `d^* a^* b^*` → `a^* e^*` | x0 at N0 → x0 + 1; x1 at M → x1 + 2; x2 at M → x2 − 1; z0 → 6; z1 → 1 | 7524, 8036, 8372, … |
| 4 | 125 | L E→E | N0 a | at N3: `d^* a^* e^* c^* d^* a^* b^* c^* d^*` → `a^* b^* c^* a^* e^* c^*` | x0 at N0 → x0 + 1; z0 → 7; z1 → 1; z2 → 11; z3 → 4; z4 → 1; z5 → 3 | 7176, 7688, 8200, … |
| 5 | 125 | L E→E | N0 a | at N3: `a^* b^* c^* d^* a^* e^* c^* d^*` → `d^* a^* b^* c^* d^* a^* e^* c^*` | x0 at N0 → x0 + 1; z0 → 1; z1 → 6; z2 → 1; z3 → 12; z4 → 1; z5 → 2; z6 → 1; z7 → 3 | 7852, 8364, 8876, … |
| 6 | 125 | L E→E | N0 a, M c | at N3: `d^* a^* e^* c^* d^* a^* e^*` → `a^* b^* c^* a^* b^*` | x0 at N0 → x0 + 1; x1 at M → x1 − 1; z0 → 7; z1 → 1; z2 → 11; z3 → 6; z4 → 1 | 7276, 7788, 8300, … |
| 7 | 125 | L E→E | N0 a | at N3: `a^* b^* c^* d^* a^* b^* d^*` → `d^* a^* b^* c^* d^* a^* b^* c^*` | x0 at N0 → x0 + 1; z0 → 1; z1 → 6; z2 → 1; z3 → 12; z4 → 1; z5 → 4; z6 → 1; z7 → 1 | 7996, 8508, 9020, … |
| 8 | 124 | L E→E | N0 a | at N3: `a^* b^* c^* a^* e^* c^* d^*` → `d^* a^* b^* c^* a^* e^* c^*` | x0 at N0 → x0 + 1; z0 → 1; z1 → 6; z2 → 1; z3 → 11; z4 → 4; z5 → 1; z6 → 2 | 7996, 8508, 9020, … |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE` and `python3 tools/ruledraft/deepview.py 1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE`.
