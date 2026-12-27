# Draft rule table: `1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family R15. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** Words p = 10110, q = 10000, S = 1011, r = 1000. The tape is two blocks of p, then a stack of q-blocks separated by r (or S). Each round turns one q of the first q-block into a p and adds a p to the first p-block (proved in Lean); when the first q-block is used up an epoch ends, and a new, larger first block is built from the whole stack; the sizes follow a Collatz-like rule. Deepest run so far: no halt in 10^78 steps (proved in Lean, checked accelerated simulator).

**Why a rule table is or is not there yet.** At 10^9 steps the 19998 visits to the tape ends show 49 different kinds of change (31 of them first seen in the second half); the 10 most common cover only 100%. Changes stay near the ends (only 0% of visits reach the far half; median 3 words changed). The accelerated run (rleaccel_rec, setting 5b) reached about 10^9 steps; between its phase starts there are 16 kinds of change in 16 phases.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 20000 of 35814 visits (from step 203697179). **Verdict: open-ended** (new kinds of change keep appearing). Kinds: 49 in 19998 consecutive same-side pairs; top 5 cover 96%, top 10 100%, kinds seen 3 or more times 100%. Cells not in repeated words: 0.1%.

Words: `a = 10000`, `b = 01011`, `c = 0`, `d = 1`

Last tape (from the left): `d^2 0 d^2 b^2298 10 d^2 b^2299 a^2679 1 c^3 a^832 1 c^3 a^417 1 c^3 a^309 1 c^3 a^53 1 c^3 a^28 1 c^3 a^12 1 c^3 a^6 1 c^3 a^4 1 c^3 a^5 1 c^3 10 d^3 c^4 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 4998 | L F→D | none | at N0: `01` → `d^* 0 d^*` | z0 → 2; z1 → 2 | 17 |
| 2 | 4998 | L C→D | N0 c | at N0: `∅` → `d^* 0 d^*` | x0 at N0 → x0 − 3; z0 → 2; z1 → 2 | 14 |
| 3 | 4996 | L D→F | N6 b | at N0: `d^* 0 d^* c^* 10 d^*` → `01` | x0 at N6 → x0 + 2 | 18 |
| 4 | 3123 | L D→C | N3 b, N6 b, N7 a | at N0: `d^* 0` → `c^* 10` | x0 at N3 → x0 − 1; x1 at N6 → x1 + 1; x2 at N7 → x2 − 1; z0 → 6 | 438, 538, 638, … |
| 5 | 1039 | L D→C | N4 a | at N0: `d^* 0` → `c^* 10` | x0 at N4 → x0 − 1; z0 → 6 | 61894, 61994, 62094, … |
| 6 | 801 | L D→C | N3 b, M b, M a | at N0: `d^* 0` → `c^* 10` | x0 at N3 → x0 − 1; x1 at M → x1 + 1; x2 at M → x2 − 1; z0 → 6 | 249482, 249582, 249682, … |
| 7 | 1 | L D→C | none | at N0: `d^* 0 d^* b^* a^*` → `c^* 10 d^* b^* 1 c^*` | z0 → 6; z1 → 2; z2 → 3315; z3 → 4 | 165794 |
| 8 | 1 | L D→C | none | at N0: `d^* 0 d^* b^* 1 c^*` → `c^* 10 d^* b^*` | z0 → 6; z1 → 2; z2 → 3317 | 165894 |
| 9 | 1 | L D→C | N7 a | at N0: `d^* 0 d^* b^* 10` → `c^* 10 d^* b^* 10 d^* 010` | x0 at N7 → x0 − 1; z0 → 6; z1 → 2; z2 → 3318; z3 → 2 | 166038 |
| 10 | 1 | L D→C | none | at N0: `d^* 0 d^* b^* 10 d^* 010 d^* c^*` → `c^* 10 d^* b^* 10 d^* b^*` | z0 → 6; z1 → 2; z2 → 3319; z3 → 2; z4 → 2 | 166138 |

**Phase level, side L.** 40 phase starts (a change of a kind not seen in the last four), 14 kinds of change between consecutive starts, top 10 cover 90%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 6 | L C→C | N3 b, M d, M a | at M: `∅` → `010 d^*` | x0 at N3 → x0 + 1; x1 at M → x1 − 1; x2 at M → x2 − 1; z0 → 3 | 249331, 291075, 322019, … |
| 2 | 6 | L C→C | N3 b | at M: `010 d^* c^*` → `b^*` | x0 at N3 → x0 + 1; z0 → 2 | 249431, 291175, 322119, … |
| 3 | 6 | L C→C | N3 b, M b, M a |  | x0 at N3 → x0 + 1; x1 at M → x1 + 1; x2 at M → x2 − 1 | 249531, 291275, 322219, … |
| 4 | 6 | L C→C | N3 b, M b | at M: `a^*` → `1 c^*` | x0 at N3 → x0 + y0 − 1; x1 at M → y0 + 2; z0 → 4 | 663602, 2646856, 7891512, … |
| 5 | 6 | L C→C | N3 b, M b | at M: `1 c^*` → `∅` | x0 at N3 → x0 + 1; x1 at M → x1 + 1 | 290931, 321875, 327219, … |
| 6 | 1 | L C→C | N3 b | at N4: `1 c^*` → `∅` | x0 at N3 → x0 + 2 | 165943 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `5b` (block size and back symbol chosen by its probe), 128377 macro steps, about 10^9 machine steps, ended by budget. Each token is a run of one 5-cell block. 4000 end visits (10^7 to 10^9 steps); 94 kinds of change, top 10 cover 96%.

Blocks: `a = 10000`, `b = 01011`, `c = 10110`, `d = 10111`, `e = 01101`, `f = 01110`, `g = 11010`, `h = 11101`, `i = 10101`, `j = 11011`, `k = 10001`, `l = 00001`, `m = 00010`, `n = 00100`, `o = 00101`, `p = 01000`, `q = 11100`, `r = 11000`, `s = 01100`, `t = 00000`, `u = 10100`

Last tape: `i^5916 j^1 b^4978 c^832 d^1 e^107 f^1 m^310 n^310 p^54 a^28 k^1 l^12 m^7 n^5 p^6 d^1 l^3 m^1 q^1 b^1`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 943 | L E→F | N2 i | at N0: `p^* o^*` → `∅` | x0 at N2 → x0 + 2 | 30 |
| 2 | 829 | L C→C | N1 g, N3 i, N5 p |  | x0 at N1 → x0 + 1; x1 at N3 → x1 + 1; x2 at N5 → x2 − 1 | 166187, 166287, 166387, … |
| 3 | 829 | L F→E | N0 i, N3 c, N5 l | at N0: `∅` → `p^* o^*` | x0 at N0 → x0 − 1; x1 at N3 → x1 + 1; x2 at N5 → x2 − 1; z0 → 1; z1 → 1 | 498101, 498201, 498301, … |
| 4 | 415 | L C→C | N1 g, N5 b, N6 a |  | x0 at N1 → x0 + 1; x1 at N5 → x1 + 1; x2 at N6 → x2 − 1 | 249431, 249531, 249631, … |
| 5 | 307 | L C→C | N1 g, N6 c, M l |  | x0 at N1 → x0 + 1; x1 at N6 → x1 + 1; x2 at M → x2 − 1 | 291175, 291275, 291375, … |
| 6 | 306 | L C→C | N1 c, N7 i, M p |  | x0 at N1 → x0 + 1; x1 at N7 → x1 + 1; x2 at M → x2 − 1 | 125275, 125375, 125475, … |
| 7 | 105 | L F→E | N0 i, N5 e, N7 m | at N0: `∅` → `p^* o^*` | x0 at N0 → x0 − 1; x1 at N5 → x1 + 1; x2 at N7 → x2 − 1; z0 → 1; z1 → 1 | 581345, 581445, 581545, … |
| 8 | 51 | L C→C | N1 g, M e, M m |  | x0 at N1 → x0 + 1; x1 at M → x1 + 1; x2 at M → x2 − 1 | 322119, 322219, 322319, … |

**Phase level, side L.** 17 phase starts, 16 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1 | L D→C | none | at N0: `a^* b^* c^* d^* e^* f^* g^* h^* i^* j^* b^* c^* d^* l^* m^* n^* b^* a^* k^* f^* o^* a^*` → `t^* c^* d^* e^* f^* g^* q^* n^* p^* a^* k^* l^* m^* n^* p^* k^* f^* m^* o^* r^* p^* d^* s^*` | z0 → 1; z1 → 832; z2 → 1; z3 → 832; z4 → 1; z5 → 3; z6 → 1; z7 → 414; z8 → 310; z9 → 53; z10 → 1; z11 → 28; … | 35840650 |
| 2 | 1 | L C→C | N1 c, N5 g, M p | at N6: `q^* n^*` → `h^* i^* r^*` | x0 at N1 → x0 + 417; x1 at N5 → x1 + 414; x2 at M → x2 − 4; z0 → 1; z1 → 3; z2 → 1 | 43547857 |
| 3 | 1 | L C→C | N1 c, N7 i, M a | at M: `r^* p^*` → `j^* b^*` | x0 at N1 → x0 + 309; x1 at N7 → x1 + 306; x2 at M → x2 − 3; z0 → 1; z1 → 3 | 43499605 |
| 4 | 1 | L C→C | N1 c, M b, M l | at M: `a^* k^*` → `c^* d^*` | x0 at N1 → x0 + 53; x1 at M → x1 + 50; x2 at M → x2 − 3; z0 → 3; z1 → 1 | 8422837 |
| 5 | 1 | L C→C | N1 c, M c, M m | at M: `l^*` → `e^* f^*` | x0 at N1 → x0 + 28; x1 at M → x1 + 25; x2 at M → x2 − 4; z0 → 3; z1 → 1 | 4564494 |
| 6 | 1 | L C→C | N1 c, M e, M n | at M: `m^*` → `g^* q^*` | x0 at N1 → x0 + 12; x1 at M → x1 + 9; x2 at M → x2 − 4; z0 → 3; z1 → 1 | 1980814 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---` and `python3 tools/ruledraft/deepview.py 1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---`.
