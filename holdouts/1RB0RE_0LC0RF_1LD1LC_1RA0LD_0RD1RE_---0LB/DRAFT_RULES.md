# Draft rule table: `1RB0RE_0LC0RF_1LD1LC_1RA0LD_0RD1RE_---0LB`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F01. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** Works in levels: a block (10111)^b is moved word by word to the left end, drained, and recycled as the next block, 2 to 6.6 times as long. For the four short tails the level map is exact (b' = (9b+c)/2 with the next tail chosen by b mod 4; proved visit by visit in Lean, composed symbolically for all b). Other levels count in binary between the blocks, and the next level then depends on the digits. No growth cycle; no halt in 5.6e15 steps (12 levels); open.

**Why a rule table is or is not there yet.** At 10^9 steps the 19113 visits to the tape ends show 406 different kinds of change (16 of them first seen in the second half); the 10 most common cover only 67%. A visit often changes the tape far from the end the head came from (83% of visits change a word in the far half; median 3 words changed, 90th percentile 6): the interior is rewritten all the time, as in a gas of moving defects, not only at the ends. The accelerated run (rleaccel_rec, setting 5b) reached about 10^7 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 19115 of 19115 visits (from step 1). **Verdict: scattered** (many kinds of change, none dominant). Kinds: 406 in 19113 consecutive same-side pairs; top 5 cover 55%, top 10 67%, kinds seen 3 or more times 98%. Cells not in repeated words: 0.0%.

Words: `a = 11100`, `b = 100`, `c = 10110`, `d = 11110`, `e = 111100`, `f = 111010`, `g = 1`, `h = 0`, `i = 01`, `j = 110`

Last tape (from the left): `c^7241 10 g^3 0 b^3557 g^2 0 f^922 g^2 0`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 6884 | L D→D | N2 a, N5 b, N7 d |  | x0 at N2 → x0 + 1; x1 at N5 → x1 + 1; x2 at N7 → x2 − 1 | 139, 167, 195, … |
| 2 | 921 | R A→E | N2 b | at N1: `10 f^*` → `g^* 0 f^* g^* 0` | x0 at N2 → x0 − 1; z0 → 2; z1 → -1/2·x0 + 2701; z2 → 2 | 41, 57, 73, … |
| 3 | 920 | L D→D | N2 a, N5 b | at N6: `∅` → `10 g^* h^*` | x0 at N2 → x0 + 1; x1 at N5 → x1 − 3; z0 → 7; z1 → 2 | 151347, 151405, 151463, … |
| 4 | 920 | L D→D | N2 a, N5 b, F1 e | at N6: `10 g^* h^*` → `∅` | x0 at N2 → x0 + 1; x1 at N5 → x1 + 1; x2 at F1 → x2 + 1 | 151211, 151219, 151227, … |
| 5 | 920 | R E→A | F0 c, N5 b | at N4: `g^* 0 f^* g^* 0` → `10 f^*` | x0 at F0 → x0 + 2; x1 at N5 → x1 − 1; z0 → ? (no small affine law) | 302527, 302577, 302627, … |
| 6 | 762 | L D→D | N2 a, N5 b, N7 g | at N6: `10` → `∅` | x0 at N2 → x0 + 1; x1 at N5 → x1 + 1; x2 at N7 → x2 − 3 | 567, 619, 655, … |
| 7 | 385 | L D→D | N2 a | at F2: `0 g^* 0` → `h^*` | x0 at N2 → x0 + 1; z0 → 3 | 213, 681, 719, … |
| 8 | 366 | R E→E | none | at N1: `0 b^*` → `01 h^* j^*` | z0 → 2; z1 → 2 | 11 |
| 9 | 363 | L D→D | N2 a | at F2: `10 g^* 0` → `1 h^*` | x0 at N2 → x0 + 1; z0 → 3 | 4805, 4981, 5157, … |
| 10 | 362 | R E→A | F0 c | at N2: `01 h^* j^*` → `i^* g^* 010` | x0 at F0 → x0 + 2; z0 → 2; z1 → 2 | 539, 9799, 10151, … |

**Phase level, side L.** 11 phase starts (a change of a kind not seen in the last four), 10 kinds of change between consecutive starts, top 10 cover 100%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1 | L D→D | N2 a, N5 b | at N7: `d^* 0 d^* 0 d^*` → `g^* h^* g^* h^* g^*` | x0 at N2 → x0 + 26; x1 at N5 → x1 + 6; z0 → 6; z1 → 2; z2 → 2; z3 → 2; z4 → 4 | 12596 |
| 2 | 1 | L D→D | N2 a, N5 b, F5 g | at N7: `g^* h^*` → `d^* 0 g^* 0` | x0 at N2 → x0 − 26; x1 at N5 → x1 − 6; x2 at F5 → x2 + 3; z0 → 73; z1 → 4 | 48392 |
| 3 | 1 | L D→D | N7 d, F7 g, F3 g | at F6: `0 g^* h^*` → `h^* g^* h^* b^* g^* h^* e^* g^* 0` | x0 at N7 → x0 + 6; x1 at F7 → x1 + 1; x2 at F3 → x2 + 1; z0 → 3; z1 → 3; z2 → 2; z3 → 71; z4 → 2; z5 → 2; z6 → 3; z7 → 4 | 103738 |
| 4 | 1 | L D→D | N2 a, N5 b | at N7: `d^* 0 g^* h^* g^* h^* b^* g^* h^* e^* g^* 0` → `g^* h^* g^* h^*` | x0 at N2 → x0 + 397; x1 at N5 → x1 + 70; z0 → 6; z1 → 2; z2 → 2; z3 → 2 | 1810293 |
| 5 | 1 | L D→D | N2 a, N5 b | at N7: `g^* h^* g^* h^*` → `d^* 0 g^* 0` | x0 at N2 → x0 − 397; x1 at N5 → x1 − 70; z0 → 666; z1 → 4 | 2454976 |
| 6 | 1 | L D→D | N7 d, F5 g | at F4: `∅` → `h^* g^* h^* b^* g^* h^* g^* h^* g^*` | x0 at N7 → x0 + 4; x1 at F5 → x1 + 1; z0 → 3; z1 → 3; z2 → 2; z3 → 666; z4 → 2; z5 → 2; z6 → 4; z7 → 2; z8 → 4 | 6417307 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `5b` (block size and back symbol chosen by its probe), 915445 macro steps, about 10^7 machine steps, ended by budget. Each token is a run of one 5-cell block. 671 end visits (10^6 to 10^7 steps); 190 kinds of change, top 10 cover 73%.

Blocks: `a = 01111`, `b = 10011`, `c = 11001`, `d = 00100`, `e = 10010`, `f = 01001`, `g = 11110`, `h = 10111`, `i = 11100`, `j = 10110`, `k = 01110`, `l = 10101`, `m = 01101`, `n = 11010`, `o = 11101`, `p = 11111`, `q = 00001`, `r = 00101`, `s = 01011`, `t = 11011`, `u = 00111`, `v = 00110`, `w = 11000`, `x = 00010`, `y = 01010`, `z = 01100`

Last tape: `x^1 n^853 o^1 d^1 e^1 f^1 d^1 e^1 f^1 d^1 e^1 f^1 d^1 e^1 f^1 d^1 e^1 f^1 d^1 e^1 f^1 d^1 e^1 f^1 d^1 e^1 f^1 d^1 e^1 f^1 d^1 e^1 f^1 d^1 e^1 f^1 d^1 e^1 f^1 d^1 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 133 | L D→D | M t | at N0: `a^* b^* c^*` → `i^* g^* f^*` | x0 at M → x0 − 1; z0 → -1·x0 + 675; z1 → 1; z2 → 1 | 315, 455, 595, … |
| 2 | 133 | L D→C | M t | at N0: `i^* g^*` → `c^* i^* e^*` | x0 at M → x0 − 2; z0 → -1·x0 + 676; z1 → 1; z2 → 1 | 697, 977, 1257, … |
| 3 | 132 | L C→D | M t | at N0: `c^* i^*` → `a^* b^* c^* d^*` | x0 at M → x0 − 2; z0 → 1; z1 → -1·x0 + 675; z2 → 1; z3 → 1 | 803, 1083, 1363, … |
| 4 | 29 | L D→D | F2 g | at N0: `a^* b^* c^*` → `i^* g^* f^*` | x0 at F2 → x0 − 1; z0 → -1·x0 + 672; z1 → 1; z2 → 1 | 14847, 14987, 15127, … |
| 5 | 28 | L D→C | F2 g | at N0: `i^* g^*` → `c^* i^* e^*` | x0 at F2 → x0 − 2; z0 → -1·x0 + 673; z1 → 1; z2 → 1 | 29761, 30041, 30321, … |
| 6 | 28 | L C→D | F2 g | at N0: `c^* i^*` → `a^* b^* c^* d^*` | x0 at F2 → x0 − 2; z0 → 1; z1 → -1·x0 + 672; z2 → 1; z3 → 1 | 29867, 30147, 30427, … |
| 7 | 2 | R E→B | F0 s | at N2: `e^* n^* s^*` → `j^* b^*` | x0 at F0 → x0 + 5; z0 → 1; z1 → 1 | 139863, 144263 |
| 8 | 2 | R B→D | F0 s | at N2: `d^* j^* b^*` → `m^* d^*` | x0 at F0 → x0 + 5; z0 → 1; z1 → 1 | 140149, 144549 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0RE_0LC0RF_1LD1LC_1RA0LD_0RD1RE_---0LB` and `python3 tools/ruledraft/deepview.py 1RB0RE_0LC0RF_1LD1LC_1RA0LD_0RD1RE_---0LB`.

## Visit rules proved in Lean

`lean/VisitRules.lean` (generated by `tools/ruledraft/autoprove.py`): 2 rules, each for every value of its variables and any tape beyond its window; together they apply to 377 of the 19113 observed consecutive visits.

- `visit_L_1` (7 visits): `0^inf C> (1)^v0+2 0 (11110)^v2+2 0 R` → `0^inf D> (1)^v0+6 0 0 1 0 (11110)^v2+1 0 R`
- `visit_R_2` (370 visits): `L 0 (100)^v0 1 0 0 1 0 E> 0 0^inf` → `L 0 (100)^v0 1 0 0 1 1 0 1 1 E> 0 0^inf`
