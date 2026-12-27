# Draft rule table: `1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F11. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** An irregular region of ones-runs (mostly 2, 6 and 10 long) that is rewritten by signals of every range, beside a tail of 10s that the head zigzags across once per tick; both grow linearly in the number of ticks. Accelerated run: no halt in 4.14e10 steps.

**Why a rule table is or is not there yet.** At 10^9 steps the 19999 visits to the tape ends show 9656 different kinds of change (4961 of them first seen in the second half); the 10 most common cover only 48%. Changes stay near the ends (only 20% of visits reach the far half; median 8 words changed). The accelerated run (rleaccel_rec, setting 6) reached about 10^7 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 20000 of 35263 visits (from step 172697448). **Verdict: open-ended** (new kinds of change keep appearing). Kinds: 9656 in 19999 consecutive same-side pairs; top 5 cover 39%, top 10 48%, kinds seen 3 or more times 52%. Cells not in repeated words: 3.7%.

Words: `a = 1111110`, `b = 10`, `c = 1`, `d = 110`, `e = 11111101111`

Last tape (from the left): `c^8 0 c^10 0 d^3 c^4 0 c^3 0 c^2 0 c^6 0 c^2 00 c^7 0 c^2 00 c^3 0 c^10 0 d^2 0 c^5 0 c^7 0 c^2 00 c^3 0 c^2 0 c^10 0 c^2 0 c^10 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 4553 | R A→A | N3 c | at N2: `00` → `0` | x0 at N3 → x0 + 2 | 15087, 15093, 15099, … |
| 2 | 890 | R A→A | N3 d | at N2: `∅` → `c^*` | x0 at N3 → x0 − 1; z0 → 4 | 15081, 15105, 15129, … |
| 3 | 786 | R A→A | M c | at M: `00 c^* 0 c^* 0 c^*` → `∅` | x0 at M → x0 + 14 | 15117, 15141, 15165, … |
| 4 | 779 | R A→A | N5 d, N3 c | at N4: `∅` → `c^* 0 c^*` | x0 at N5 → x0 − 1; x1 at N3 → x1 − 5; z0 → 6; z1 → 2 | 15117, 15141, 15165, … |
| 5 | 779 | R A→A | N3 a | at N2: `∅` → `c^*` | x0 at N3 → x0 − 1; z0 → 8 | 15099, 15123, 15147, … |
| 6 | 775 | R A→A | M a, N1 b | at N7: `c^* 00 c^* 0 c^*` → `∅` | x0 at M → x0 + 2; x1 at N1 → x1 + 1 | 15129, 15153, 15177, … |
| 7 | 767 | R A→A | M a, N6 c, N1 b | at N4: `d^* c^* 0` → `c^* 00` | x0 at M → x0 + 1; x1 at N6 → x1 − 2; x2 at N1 → x2 + 1; z0 → 3 | 15143, 15167, 15191, … |
| 8 | 192 | R A→A | none | at N3: `a^*` → `c^* 0 c^*` | z0 → 6; z1 → 8 | 15495, 18039, 19875, … |
| 9 | 93 | R A→A | N7 c, N1 b | at N6: `00 c^* 0 c^*` → `0 d^*` | x0 at N7 → x0 + 8; x1 at N1 → x1 + 1; z0 → 4 | 19845, 19929, 19947, … |
| 10 | 93 | R A→A | N1 b | at N7: `d^* 0 c^* 0 c^* 0` → `c^* 0 c^* 0 c^* 00 c^* 00` | x0 at N1 → x0 + 1; z0 → 2; z1 → 6; z2 → 2; z3 → 3 | 19899, 19923, 19941, … |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `6` (block size and back symbol chosen by its probe), 604747 macro steps, about 10^7 machine steps, ended by budget. Each token is a run of one 6-cell block. 918 end visits (10^6 to 10^7 steps); 760 kinds of change, top 10 cover 13%.

Blocks: `a = 111111`, `b = 110111`, `c = 101101`, `d = 111011`, `e = 111110`, `f = 110011`, `g = 101111`, `h = 011011`, `i = 001111`, `j = 001110`, `k = 011001`, `l = 011110`, `m = 101110`, `n = 111101`, `o = 011111`, `p = 110110`, `q = 011101`, `r = 101100`, `s = 010101`, `t = 110010`, `u = 101010`, `v = 110101`, `w = 111010`, `x = 100111`, `y = 011100`, `z = 111100`

Last tape: `a^1 b^1 a^1 c^2 d^1 c^1 e^1 f^1 e^1 f^1 g^1 a^1 h^1 i^1 g^1 d^1 j^1 b^1 a^1 c^1 a^1 d^1 k^1 a^1 h^1 l^1 d^1 a^1 b^1 d^1 h^1 a^1 b^1 m^1 b^1 d^1 n^1 a^1 d^1 j^1 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 27 | R B→A | none | at N1: `w27^* s^*` → `w^* u^*` | z0 → 1; z1 → y1 | 2192, 2210, 2354, … |
| 2 | 19 | R B→A | none | at N1: `w28^* s^*` → `e^* u^*` | z0 → 1; z1 → y1 | 2348, 2492, 2510, … |
| 3 | 16 | R B→A | none | at N1: `e^* s^*` → `a^* u^*` | z0 → 1; z1 → y1 | 2342, 2504, 2720, … |
| 4 | 13 | R B→A | none | at N2: `k^* n^* s^*` → `o^* g^* t^* u^*` | z0 → 1; z1 → 1; z2 → 1; z3 → y2 | 3212, 3284, 3356, … |
| 5 | 11 | R B→A | none | at N4: `i^* d^* h^* v^* s^*` → `n^* x^* b^* w26^* u^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → y4 | 3202, 3274, 3346, … |
| 6 | 10 | R B→A | N1 p | at N0: `s^*` → `b^* u^*` | x0 at N1 → x0 − 1; z0 → 1; z1 → y0 | 2378, 2756, 4322, … |
| 7 | 8 | R B→A | none | at N3: `x^* b^* v^* s^*` → `e^* a^* w26^* u^*` | z0 → 1; z1 → 1; z2 → 1; z3 → y3 | 2210, 2300, 2624, … |
| 8 | 6 | R B→A | none | at N4: `r^* a^* c^* g^* s^*` → `g^* p^* o^* y^* u^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → y4 | 2200, 2470, 2614, … |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB` and `python3 tools/ruledraft/deepview.py 1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB`.
