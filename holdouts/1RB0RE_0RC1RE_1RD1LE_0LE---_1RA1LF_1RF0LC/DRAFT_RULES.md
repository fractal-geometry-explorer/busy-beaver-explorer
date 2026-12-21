# Draft rule table: `1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F06. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** Decoded: a binary counter whose digits are domain walls (00 = 1, 11 = 0) in the 10 background; each visit to the left end is one increment, and the gap behind a digit shrinks by one each time it goes 0 to 1, so walls drift together and annihilate or form 000 pairs that add a new low digit. Halting needs three 00 walls in a row.

**Why a rule table is or is not there yet.** At 10^9 steps the 19998 visits to the tape ends show 38 different kinds of change (9 of them first seen in the second half); the 10 most common cover only 99%. Changes stay near the ends (only 3% of visits reach the far half; median 3 words changed). The accelerated run (rleaccel_rec, setting 4b) reached about 10^8 steps; between its phase starts there are 65 kinds of change in 959 phases, a candidate phase map.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 20000 of 42485 visits (from step 270328109). **Verdict: scattered** (many kinds of change, none dominant). Kinds: 38 in 19998 consecutive same-side pairs; top 5 cover 97%, top 10 99%, kinds seen 3 or more times 100%. Cells not in repeated words: 0.0%.

Words: `a = 10`

Last tape (from the left): `1 a^7676 0 a^4254 0 a^1574 0 a^7116 0 a^5154 0 a^124 0 a^890 0 a^5338 0 a^5571 1 a^3769 0 a^282 0 a^510 0 a^261 1100`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 9993 | L E→E | N1 a, N3 a | at N2: `1` → `0` | x0 at N1 → x0 + 2; x1 at N3 → x1 − 1 | 28, 52, 76, … |
| 2 | 4987 | L E→E | N1 a, N5 a | at N2: `0 a^* 1` → `1 a^* 0` | x0 at N1 → x0 + 2; x1 at N5 → x1 − 1; z0 → y0 | 7618, 7654, 7690, … |
| 3 | 2491 | L E→E | N1 a, N7 a | at N2: `0 a^* 0 a^* 1` → `1 a^* 1 a^* 0` | x0 at N1 → x0 + 2; x1 at N7 → x1 − 1; z0 → y0; z1 → y1 | 18442, 18502, 18562, … |
| 4 | 1246 | L E→E | N1 a, M a | at N2: `0 a^* 0 a^* 0 a^* 1` → `1 a^* 1 a^* 1 a^* 0` | x0 at N1 → x0 + 2; x1 at M → x1 − 1; z0 → y0; z1 → y1; z2 → y2 | 27310, 27418, 27526, … |
| 5 | 624 | L E→E | N1 a, M a | at N2: `0 a^* 0 a^* 0 a^* 0 a^* 1` → `1 a^* 1 a^* 1 a^* 1 a^* 0` | x0 at N1 → x0 + 2; x1 at M → x1 − 1; z0 → y0; z1 → y1; z2 → y2; z3 → y3 | 36778, 36982, 37186, … |
| 6 | 312 | L E→E | N1 a, M a | at N2: `0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 1` → `1 a^* 1 a^* 1 a^* 1 a^* 1 a^* 0` | x0 at N1 → x0 + 2; x1 at M → x1 − 1; z0 → y0; z1 → y1; z2 → y2; z3 → y3; z4 → y4 | 47878, 48274, 48670, … |
| 7 | 119 | L E→E | N1 a, M a | at N2: `0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 1` → `1 a^* 1 a^* 1 a^* 1 a^* 1 a^* 1 a^* 0` | x0 at N1 → x0 + 2; x1 at M → x1 − 1; z0 → y0; z1 → y1; z2 → y2; z3 → y3; z4 → y4; z5 → y5 | 81814, 82594, 83374, … |
| 8 | 36 | L E→E | N1 a, F7 a | at N2: `0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 1` → `1 a^* 1 a^* 1 a^* 1 a^* 1 a^* 1 a^* 0` | x0 at N1 → x0 + 2; x1 at F7 → x1 − 1; z0 → y0; z1 → y1; z2 → 16·x1 − 60180; z3 → 8·x1 − 29262; z4 → 4·x1 − 9738; z5 → 2·x1 − 1967 | 105970, 106750, 107530, … |
| 9 | 36 | L E→E | N1 a, F7 a | at N2: `0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 1` → `1 a^* 1 a^* 1 a^* 1 a^* 1 a^* 1 a^* 1 a^* 0` | x0 at N1 → x0 + 2; x1 at F7 → x1 − 1; z0 → y0; z1 → y1; z2 → y2; z3 → 16·x1 − 60180; z4 → 8·x1 − 29262; z5 → 4·x1 − 9738; z6 → 2·x1 − 1967 | 116482, 118030, 130918, … |
| 10 | 23 | L E→E | N1 a, M a | at N2: `0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 1` → `1 a^* 1 a^* 1 a^* 1 a^* 1 a^* 1 a^* 1 a^* 0` | x0 at N1 → x0 + 2; x1 at M → x1 − 1; z0 → y0; z1 → y1; z2 → y2; z3 → 16·x1 − 83990; z4 → 8·x1 − 44448; z5 → 4·x1 − 21396; z6 → 2·x1 − 5805 | 139186, 140734, 142282, … |

**Phase level, side L.** 4977 phase starts (a change of a kind not seen in the last four), 27 kinds of change between consecutive starts, top 10 cover 99%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 2485 | L E→E | N1 a, N3 a, N5 a, N7 a | at N6: `1` → `0` | x0 at N1 → x0 + 8; x1 at N3 → x1 − 2; x2 at N5 → x2 − 1; x3 at N7 → x3 − 1 | 36724, 37048, 37372, … |
| 2 | 1240 | L E→E | N1 a, N3 a, N5 a, M a | at N6: `0 a^* 1` → `1 a^* 0` | x0 at N1 → x0 + 8; x1 at N3 → x1 − 2; x2 at N5 → x2 − 1; x3 at M → x3 − 1; z0 → y0 | 45772, 46408, 47044, … |
| 3 | 621 | L E→E | N1 a, N3 a, N5 a, M a | at N6: `0 a^* 0 a^* 1` → `1 a^* 1 a^* 0` | x0 at N1 → x0 + 8; x1 at N3 → x1 − 2; x2 at N5 → x2 − 1; x3 at M → x3 − 1; z0 → y0; z1 → y1 | 54868, 56128, 57388, … |
| 4 | 312 | L E→E | N1 a, N3 a, N5 a, M a | at N6: `0 a^* 0 a^* 0 a^* 1` → `1 a^* 1 a^* 1 a^* 0` | x0 at N1 → x0 + 8; x1 at N3 → x1 − 2; x2 at N5 → x2 − 1; x3 at M → x3 − 1; z0 → y0; z1 → y1; z2 → y2 | 73408, 75916, 78424, … |
| 5 | 119 | L E→E | N1 a, N3 a, N5 a, M a | at N6: `0 a^* 0 a^* 0 a^* 0 a^* 1` → `1 a^* 1 a^* 1 a^* 1 a^* 0` | x0 at N1 → x0 + 8; x1 at N3 → x1 − 2; x2 at N5 → x2 − 1; x3 at M → x3 − 1; z0 → y0; z1 → y1; z2 → y2; z3 → y3 | 108400, 113404, 118408, … |
| 6 | 36 | L E→E | N1 a, N3 a, N5 a, F7 a | at N6: `0 a^* 0 a^* 0 a^* 0 a^* 1` → `1 a^* 1 a^* 1 a^* 1 a^* 0` | x0 at N1 → x0 + 8; x1 at N3 → x1 − 2; x2 at N5 → x2 − 1; x3 at F7 → x3 − 1; z0 → 16·x3 − 60180; z1 → 8·x3 − 29262; z2 → 4·x3 − 9738; z3 → 2·x3 − 1967 | 127756, 132640, 132760, … |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `4b` (block size and back symbol chosen by its probe), 232381 macro steps, about 10^8 machine steps, ended by budget. Each token is a run of one 4-cell block. 4000 end visits (10^8 to 10^8 steps); 118 kinds of change, top 10 cover 81%.

Blocks: `a = 1101`, `b = 0101`, `c = 0010`, `d = 1010`, `e = 1001`, `f = 0100`, `g = 1011`, `h = 0110`, `i = 1000`, `j = 0001`, `k = 0011`, `l = 0111`, `m = 1110`, `n = 1111`, `o = 1100`

Last tape: `d^1797 g^1 b^141 c^1 d^513 e^1 b^649 h^1 d^738 g^1 b^2816 d^2859 a^1 b^1920 h^1 d^159 b^264 c^1 d^134 i^1`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 616 | L E→E | N0 d, N2 b, N3 d | at N3: `∅` → `c^*` | x0 at N0 → x0 + 2; x1 at N2 → x1 − 1; x2 at N3 → x2 − 1; z0 → 1 | 662, 746, 830, … |
| 2 | 525 | L E→E | N0 d, N2 b | at N3: `h^*` → `f^*` | x0 at N0 → x0 + 2; x1 at N2 → x1 − 1; z0 → 1 | 224, 2126, 2210, … |
| 3 | 434 | L F→F | N1 b | at N4: `g^*` → `∅` | x0 at N1 → x0 + 2 | 134, 2360, 2486, … |
| 4 | 393 | L F→F | N1 b, N3 d | at N4: `a^*` → `e^*` | x0 at N1 → x0 + 2; x1 at N3 → x1 − 1; z0 → 1 | 302, 386, 470, … |
| 5 | 307 | L E→E | N0 d | at N3: `c^* d^* a^*` → `d^* e^*` | x0 at N0 → x0 + 2; z0 → y1; z1 → 1 | 6602, 6758, 6914, … |
| 6 | 262 | L E→E | N0 d | at N3: `f^* d^* g^*` → `h^* d^*` | x0 at N0 → x0 + 2; z0 → 1; z1 → y1 | 3938, 4094, 4250, … |
| 7 | 209 | L F→F | N1 b, N3 d, N5 d | at N4: `b^*` → `g^* b^* c^*` | x0 at N1 → x0 + 2; x1 at N3 → x1 − 1; x2 at N5 → x2 − 1; z0 → 1; z1 → y0 − 1; z2 → 1 | 6806, 6962, 7118, … |
| 8 | 197 | L F→F | N1 b | at N4: `e^* b^* h^*` → `a^* b^* f^*` | x0 at N1 → x0 + 2; z0 → 1; z1 → y1 − 1; z2 → 1 | 7106, 7262, 7418, … |

**Phase level, side L.** 960 phase starts, 65 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 148 | L E→E | N0 d, N2 b, N3 d, N5 b | at N6: `h^*` → `f^*` | x0 at N0 → x0 + 8; x1 at N2 → x1 − 2; x2 at N3 → x2 − 1; x3 at N5 → x3 − 1; z0 → 1 | 53132, 54416, 55700, … |
| 2 | 127 | L E→E | N0 d, N2 b, N4 d, N6 b, N7 d | at N7: `∅` → `c^*` | x0 at N0 → x0 + 8; x1 at N2 → x1 − 2; x2 at N4 → x2 − 1; x3 at N6 → x3 − 1; x4 at N7 → x4 − 1; z0 → 1 | 50516, 51800, 53084, … |
| 3 | 101 | L F→F | N1 b, N3 d, N5 b, N6 d | at N7: `a^*` → `e^*` | x0 at N1 → x0 + 8; x1 at N3 → x1 − 2; x2 at N5 → x2 − 1; x3 at N6 → x3 − 1; z0 → 1 | 33704, 34988, 36272, … |
| 4 | 75 | L E→E | N0 d, N2 b, N3 d | at N6: `f^* d^* g^*` → `h^* d^*` | x0 at N0 → x0 + 8; x1 at N2 → x1 − 2; x2 at N3 → x2 − 1; z0 → 1; z1 → y1 | 65708, 68264, 70820, … |
| 5 | 73 | L F→F | N1 b, N3 d, N5 b | at M: `g^*` → `∅` | x0 at N1 → x0 + 8; x1 at N3 → x1 − 2; x2 at N5 → x2 − 1 | 35612, 36896, 38180, … |
| 6 | 65 | L E→E | N0 d, N2 b, N4 d | at N7: `c^* d^* a^*` → `d^* e^*` | x0 at N0 → x0 + 8; x1 at N2 → x1 − 2; x2 at N4 → x2 − 1; z0 → y1; z1 → 1 | 64184, 66740, 69296, … |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC` and `python3 tools/ruledraft/deepview.py 1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC`.

## Visit rules proved in Lean

`lean/VisitRules.lean` (generated by `tools/ruledraft/autoprove.py`): 3 rules, each for every value of its variables and any tape beyond its window; together they apply to 9987 of the 19998 observed consecutive visits.

- `visit_L_1` (4989 visits): `0^inf E> 1 (10)^v1+2 1 (10)^v3+2 1 R` → `0^inf E> 1 (10)^v1+4 0 (10)^v3+1 1 R`
- `visit_L_2` (4995 visits): `0^inf E> 1 (10)^v1+2 1 (10)^v3+2 0 R` → `0^inf E> 1 (10)^v1+4 0 (10)^v3+1 0 R`
- `visit_L_3` (3 visits): `0^inf E> 1 (10)^v1+2 1 (10)^v3+2 1 1 0 0 R` → `0^inf E> 1 (10)^v1+4 0 (10)^v3+1 1 1 0 0 R`
