# Draft rule table: `1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F10. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** Words b = 1^6 0 and c = 1^5 0. In each round one b at the end of a run b^k becomes ten 1s of the block 1^m to its right (proved in Lean); when the run is empty the block 1^m is cut back into about m/6 copies of c and those into b's and 1s again, through several gadgets at the left end; the phase lengths grow irregularly.

**Why a rule table is or is not there yet.** At 10^9 steps the 19998 visits to the tape ends show 57 different kinds of change (12 of them first seen in the second half); the 10 most common cover only 90%. Changes stay near the ends (only 11% of visits reach the far half; median 3 words changed). The accelerated run (rleaccel_rec, setting 6b) reached about 10^7 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 20000 of 25621 visits (from step 45122978). **Verdict: scattered** (many kinds of change, none dominant). Kinds: 57 in 19998 consecutive same-side pairs; top 5 cover 74%, top 10 90%, kinds seen 3 or more times 100%. Cells not in repeated words: 0.0%.

Words: `a = 1`, `b = 1111110`, `c = 111110`, `d = 0`

Last tape (from the left): `a^11 0 a^5 0 b^1075 d^2 a^29465 0 a^6 0 a^15 0 a^6 d^3 a^5`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 6571 | L A→F | N2 a | at N0: `1 d^*` → `∅` | x0 at N2 → x0 + 5 | 12 |
| 2 | 3574 | L F→A | N0 a, N4 b, N6 a | at N0: `∅` → `1 d^*` | x0 at N0 → x0 − 5; x1 at N4 → x1 − 1; x2 at N6 → x2 + 10; z0 → 2 | 375, 455, 535, … |
| 3 | 2279 | L A→F | N1 d | at N0: `1` → `a^*` | x0 at N1 → x0 − 2; z0 → 5 | 12 |
| 4 | 1141 | L F→C | N4 a | at N0: `a^* 0 a^* d^*` → `10 a^* 0 a^* 0` | x0 at N4 → x0 + 6; z0 → 6; z1 → 5 | 113 |
| 5 | 1141 | L F→A | none | at N0: `a^* d^*` → `1 d^* a^* 0` | z0 → 2; z1 → 6 | 27 |
| 6 | 1069 | L F→A | N0 a, N4 b, M b, F6 a | at N0: `∅` → `1 d^*` | x0 at N0 → x0 − 5; x1 at N4 → x1 + 1; x2 at M → x2 − 2; x3 at F6 → x3 + 10; z0 → 2 | 86487, 86567, 86647, … |
| 7 | 579 | L F→A | N0 a, N4 b, M b, M a | at N0: `∅` → `1 d^*` | x0 at N0 → x0 − 5; x1 at N4 → x1 + 1; x2 at M → x2 − 2; x3 at M → x3 + 10; z0 → 2 | 47607, 47687, 47767, … |
| 8 | 570 | L F→C | N2 a | at N0: `a^* d^*` → `10 a^* 0` | x0 at N2 → x0 − 1; z0 → 6 | 41 |
| 9 | 567 | L F→C | N3 d | at N0: `a^* d^* b^*` → `10 a^* 0 a^* 0 a^*` | x0 at N3 → x0 + 1; z0 → 6; z1 → 5; z2 → 6 | 41 |
| 10 | 567 | L C→A | N5 a, N7 a | at N0: `10 a^* 0 a^* 0` → `1 d^*` | x0 at N5 → x0 − 1; x1 at N7 → x1 + 10; z0 → 6 | 189 |

**Phase level, side L.** 8 phase starts (a change of a kind not seen in the last four), 7 kinds of change between consecutive starts, top 10 cover 100%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1 | L A→A | N1 d, N4 a, F4 a | at N6: `b^* d^* a^* 0 a^* 0 c^* b^*` → `a^* 0 a^* d^* a^* 0 c^*` | x0 at N1 → x0 + 2; x1 at N4 → x1 + 4; x2 at F4 → x2 + 5; z0 → 5; z1 → 6; z2 → 3; z3 → 8; z4 → 2338 | 49919904 |
| 2 | 1 | L A→A | F7 a | at F6: `0 c^*` → `d^* a^* 0 b^* d^* a^* 0 a^* 0` | x0 at F7 → x0 − 3; z0 → 3; z1 → 5; z2 → 1171; z3 → 2; z4 → 5855; z5 → 6 | 28107799 |
| 3 | 1 | L A→A | N1 d, N4 a, M a, M b, M a | at N6: `a^* 0 a^* d^* a^* d^*` → `b^* a^* 0 b^*` | x0 at N1 → x0 − 2; x1 at N4 → x1 − 4; x2 at M → x2 − 1; x3 at M → x3 − 13; x4 at M → x4 + 85; z0 → 3; z1 → 4; z2 → 7 | 800175 |
| 4 | 1 | L A→A | N6 b, F4 a | at N7: `a^* 0 b^* a^* 0 b^* d^* a^* 0 a^* 0` → `d^* a^* 0 b^* d^* a^* 0 c^* d^* a^* d^*` | x0 at N6 → x0 + 580; x1 at F4 → x1 − 10; z0 → 2; z1 → 20; z2 → 979; z3 → 2; z4 → 4928; z5 → 2; z6 → 2; z7 → 5; z8 → 3 | 60795559 |
| 5 | 1 | L A→A | N6 b, F6 a, F4 a | at N7: `d^* a^* 0 b^* d^* a^* 0 c^*` → `a^* 0 b^* a^* 0 b^*` | x0 at N6 → x0 − 580; x1 at F6 → x1 + 10710; x2 at F4 → x2 + 5; z0 → 4; z1 → 2; z2 → 4; z3 → 2139 | 238196754 |
| 6 | 1 | L A→A | N6 b, F4 a | at N7: `a^* 0 b^* a^* 0 b^* d^* a^* d^*` → `d^* a^* 0 b^* d^* a^* 0 a^* 0` | x0 at N6 → x0 + 1067; x1 at F4 → x1 + 5; z0 → 2; z1 → 15; z2 → 1787; z3 → 2; z4 → 8940; z5 → 6 | 203462890 |

**Phase level, side R.** 5 phase starts (a change of a kind not seen in the last four), 4 kinds of change between consecutive starts, top 10 cover 100%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1 | R C→C | F0 a, N5 a, N3 a | at F2: `a^* 0 a^* 0 a^* 0 a^* 0 c^* b^* a^* 0` → `b^* a^* 0 a^* 0 a^* 0 c^* b^*` | x0 at F0 → x0 + 1; x1 at N5 → x1 + 9; x2 at N3 → x2 + 2; z0 → 585; z1 → 7; z2 → 41; z3 → 6; z4 → 1952; z5 → 2 | 70084847 |
| 2 | 1 | R C→C | N3 a | at F0: `a^* 0 b^* a^* 0 a^* 0 a^* 0 c^* b^* a^* 0` → `10 a^* 0 a^* 0 a^* 0 b^* a^* 0 c^* b^*` | x0 at N3 → x0 − 2; z0 → 7; z1 → 6; z2 → 4; z3 → 2; z4 → 4; z5 → 4276; z6 → 6 | 165435955 |
| 3 | 1 | R C→C | N3 a | at F0: `10 a^* 0 a^* 0 a^* 0 b^* a^* 0 c^* b^*` → `a^* 0 b^* a^* 0 a^* 0 a^* 0 c^* b^* a^* 0` | x0 at N3 → x0 + 2; z0 → 12; z1 → 1073; z2 → 4; z3 → 11; z4 → 8; z5 → 3565; z6 → 2; z7 → 10 | 230687771 |
| 4 | 1 | R C→C | N7 c, N6 b, N5 a, N1 a | at N0: `∅` → `0 a^*` | x0 at N7 → x0 − 10; x1 at N6 → x1 + 10; x2 at N5 → x2 − 6; x3 at N1 → x3 − 11; z0 → 15 | 2477 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `6b` (block size and back symbol chosen by its probe), 1127616 macro steps, about 10^7 machine steps, ended by budget. Each token is a run of one 6-cell block. 506 end visits (10^6 to 10^7 steps); 227 kinds of change, top 10 cover 49%.

Blocks: `a = 000011`, `b = 111101`, `c = 111100`, `d = 011111`, `e = 101111`, `f = 110111`, `g = 111011`, `h = 111110`, `i = 111111`, `j = 111000`, `k = 000111`, `l = 110000`, `m = 001111`, `n = 100000`, `o = 100011`, `p = 000000`, `q = 100001`, `r = 110001`, `s = 100111`, `t = 000001`, `u = 011110`

Last tape: `m^1 f^2 i^114 b^1 g^228 b^1 h^1 i^1 d^1 e^1 f^1 g^1 b^1 h^1 i^1 d^1 e^1 f^1 g^1 b^1 h^1 i^1 d^1 e^1 f^1 g^1 b^1 h^1 i^1 d^1 e^1 f^1 g^1 b^1 h^1 i^1 d^1 e^1 f^1 g^1 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 41 | L A→A | F7 i | at M: `g^* b^* h^* m^*` → `j^*` | x0 at F7 → x0 + 4; z0 → 1 | 2294, 3254, 4214, … |
| 2 | 41 | L A→A | F7 i | at M: `e^* f^* j^*` → `o^*` | x0 at F7 → x0 + 3; z0 → 1 | 1974, 2934, 3894, … |
| 3 | 41 | L A→A | F7 i | at M: `i^* d^* o^*` → `m^*` | x0 at F7 → x0 + 3; z0 → 1 | 1654, 2614, 3574, … |
| 4 | 26 | L B→B | M i | at M: `d^* e^* r^*` → `k^*` | x0 at M → x0 + 3; z0 → 1 | 1654, 2614, 3574, … |
| 5 | 25 | L B→B | M i | at M: `b^* h^* i^* k^*` → `c^* d^*` | x0 at M → x0 + 3; z0 → 1; z1 → 1 | 2294, 3254, 4214, … |
| 6 | 25 | L B→B | M i | at M: `f^* g^* c^* d^*` → `r^*` | x0 at M → x0 + 4; z0 → 1 | 1974, 2934, 3894, … |
| 7 | 13 | L A→B | none | at N0: `m^* f^* j^*` → `i^* h^* m^* i^*` | z0 → 1; z1 → 2; z2 → 1; z3 → 1 | 240 |
| 8 | 12 | L D→A | none | at N0: `n^* d^* k^*` → `m^* f^* i^*` | z0 → 1; z1 → 2; z2 → 1 | 164 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB` and `python3 tools/ruledraft/deepview.py 1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB`.

## Visit rules proved in Lean

`lean/VisitRules.lean` (generated by `tools/ruledraft/autoprove.py`): 2 rules, each for every value of its variables and any tape beyond its window; together they apply to 8850 of the 19998 observed consecutive visits.

- `visit_L_1` (8282 visits): `0^inf A> 1 (0)^v1+2 (1)^v2+2 R` → `0^inf F> 1 1 1 1 1 (0)^v1 (1)^v2+2 R`
- `visit_L_2` (568 visits): `0^inf A> 1 (0)^v1+2 (1111110)^v2+2 R` → `0^inf F> 1 1 1 1 1 (0)^v1 (1111110)^v2+2 R`
