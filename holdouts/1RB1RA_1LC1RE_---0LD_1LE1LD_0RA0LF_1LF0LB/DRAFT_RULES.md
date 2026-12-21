# Draft rule table: `1RB1RA_1LC1RE_---0LD_1LE1LD_0RA0LF_1LF0LB`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F08. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** Mirror image of 1RB1RA_0LC0RF_1LD1LC_1RE1LB_---0RA_1RF0RD started in another state (tables: exact). It halts iff the chaotic word W eats the whole run of 1s (Lean); no halt in 3·10^9 visits (8.6·10^18 steps), W eats at most 18 cells in a visit. Accelerated run: no halt in 5.15e13 steps.

**Why a rule table is or is not there yet.** At 10^9 steps the 19999 visits to the tape ends show 8111 different kinds of change (3691 of them first seen in the second half); the 10 most common cover only 28%. Changes stay near the ends (only 0% of visits reach the far half; median 6 words changed). The number of words on the tape keeps growing (224 → 594 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (rleaccel_rec, setting 6) reached about 10^7 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 20000 of 32427 visits (from step 147679015). **Verdict: open-ended** (new kinds of change keep appearing). Kinds: 8111 in 19999 consecutive same-side pairs; top 5 cover 19%, top 10 28%, kinds seen 3 or more times 60%. Cells not in repeated words: 1.6%.

Words: `a = 1`, `b = 01`, `c = 101`, `d = 1101`, `e = 10101`, `f = 10111`, `g = 1010101`, `h = 10100`, `i = 10100111`, `j = 101010101101`

Last tape (from the left): `0 a^30400 b^4 100 a^3 010 b^4 1 b^2 00 a^2 0 a^5 0100 a^2 0 a^4 0100 a^2 010 b^2 0 b^2 00 a^2 0 a^2 0 a^2 b^3 e^2 b^2 1 b^3 100 a^3 b^4 100 a^3 010 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1855 | L D→D | N1 a, N4 a | at N3: `00` → `∅` | x0 at N1 → x0 + 2; x1 at N4 → x1 + 1 | 23601, 23609, 23643, … |
| 2 | 546 | L D→D | N1 a, N5 a | at N3: `00 d^*` → `a^* 0 a^* 0` | x0 at N1 → x0 + 2; x1 at N5 → x1 + 1; z0 → 3; z1 → 3 | 23677, 23861, 23895, … |
| 3 | 506 | L D→D | N1 a | at N3: `a^* 0 a^* 0100` → `00 d^*` | x0 at N1 → x0 + 2; z0 → 2 | 23711, 23895, 23929, … |
| 4 | 499 | L D→D | N1 a | at N3: `00 d^* 00` → `a^* 0 a^* 0100` | x0 at N1 → x0 + 2; z0 → 3; z1 → 3 | 23853, 23887, 23953, … |
| 5 | 464 | L D→D | N5 b | at N3: `a^* 010` → `d^* 1` | x0 at N5 → x0 − 1; z0 → 2 | 23649, 23871, 23887, … |
| 6 | 428 | L D→D | N1 a, N5 a, N7 a | at N6: `0100` → `0` | x0 at N1 → x0 + 1; x1 at N5 → x1 + 2; x2 at N7 → x2 + 1 | 23845, 23899, 24057, … |
| 7 | 405 | L D→D | N1 a | at N2: `0100 a^* 010` → `b^* 10` | x0 at N1 → x0 + 2; z0 → 4 | 23575, 23617, 23655, … |
| 8 | 349 | L D→D | none | at N3: `a^* 010 b^* 1 b^* 00` → `d^* c^* 0100` | z0 → 2; z1 → 2 | 23929, 24043, 24143, … |
| 9 | 259 | L D→D | M a | at N3: `a^* 010 b^* 1 b^*` → `d^* c^* 0` | x0 at M → x0 + 1; z0 → 2; z1 → 2 | 23579, 23765, 23829, … |
| 10 | 192 | L D→D | N1 a, N5 a, N7 b | at N6: `010` → `0 a^* 0 a^*` | x0 at N1 → x0 + 1; x1 at N5 → x1 − 2; x2 at N7 → x2 − 1; z0 → 3; z1 → 2 | 23963, 24245, 24555, … |

**Phase level, side L.** 64 phase starts (a change of a kind not seen in the last four), 62 kinds of change between consecutive starts, top 10 cover 18%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 2 | L D→D | N1 a, M a, M a | at M: `0 a^* 0100 a^* 0100` → `b^* a^* 0` | x0 at N1 → x0 + 5; x1 at M → x1 + 1; x2 at M → x2 + 1; z0 → 4; z1 → 3 | 126491, 159947 |
| 2 | 1 | L D→D | N1 a | at N4: `d^* 00 a^* 010 b^* 00 a^* 0100 a^* 010 b^* a^* 0 a^* b^* 100 a^* 010 b^* 1 b^* 00 a^* b^* 00 a^* 0 a^* 010 b^* 1 b^* a^* 0100 d^* c^* 0 a^* 0100 d^* 10100 a^* 010 b^* a^* 0100 a^* 0 a^* 010 b^* a^* 0 a^* b^* 1 b^* 00` → `a^* 0 a^* 0100 a^* 0 a^* 0 a^* 010 b^* 0 b^* 00 d^* 1 b^* 100 a^* 010 b^* 1 b^* 100 a^* b^* 00 d^* 1 b^* 1 b^* a^* 0 a^* 010 b^* 00 a^* 010 b^* 1 b^* 10 b^* a^* 0 a^* b^* 00 a^* 010 b^* a^* 0 a^* b^* 10100` | x0 at N1 → x0 + 48; z0 → 2; z1 → 5; z2 → 2; z3 → 4; z4 → 4; z5 → 5; z6 → 2; z7 → 3; z8 → 4; z9 → 3; z10 → 2; … | 1367592 |
| 3 | 1 | L D→D | N1 a, M a | at M: `0 a^* 0 a^* 010 b^* 0 b^* 00` → `b^* a^* b^* a^* 0100` | x0 at N1 → x0 + 5; x1 at M → x1 + 1; z0 → 4; z1 → 5; z2 → 4; z3 → 2 | 72469 |
| 4 | 1 | L D→D | N1 a, M a, M a | at M: `b^* a^* b^* a^* 0100 d^* 1 b^* 100 a^* 010 b^* 1 b^* 100 a^* b^* 00 d^* 1 b^* 1 b^* a^* 0 a^* 010 b^* 00 a^* 010 b^* 1 b^* 10 b^* a^* 0 a^* b^* 00 a^* 010 b^* a^* 0 a^* b^* 10100 d^* a^* 010 b^* 1 b^* 0 b^* 1 b^* 100 d^* 1 b^* 10 a^* b^* 1 b^* a^* 0100 a^* 010 b^* 1 b^* 100` → `0100 d^* 1 b^* 100 a^* 010 b^* 00 a^* 0 a^* b^* 1 b^* a^* 0 a^* 0100 a^* 0 a^* 0100 a^* 0 a^* 0100 a^* 010 b^* 00 a^* 010 b^* 1 b^* 0 b^* 00 a^* b^* 1 b^* 100 a^* b^* 100 a^* b^* 1 b^* 10 b^* e^* b^* a^* 0 a^* 010 b^* 10 b^* a^* 0 a^* 010 b^* 00 d^* 1 b^* a^* 010 b^* 1 b^* a^* b^* a^* 010 b^* a^* 0 a^* 0 a^* b^* 00 a^* 0 a^* 0 a^* b^* 10 b^* 100 a^* b^* 100 a^* 0` | x0 at N1 → x0 + 67; x1 at M → x1 − 1; x2 at M → x2 + 1; z0 → 2; z1 → 7; z2 → 3; z3 → 2; z4 → 2; z5 → 2; z6 → 4; z7 → 3; z8 → 3; … | 3117579 |
| 5 | 1 | L D→D | N1 a | at M: `0100 d^* 1 b^* 100 a^* 010 b^* 00 a^* 0 a^* b^* 1 b^* a^* 0 a^* 0100 a^* 0 a^* 0100 a^* 0 a^* 0100 a^* 010 b^* 00 a^* 010 b^* 1 b^* 0 b^* 00 a^* b^* 1 b^* 100 a^* b^* 100 a^* b^* 1 b^* 10 b^* e^* b^* a^* 0 a^* 010 b^* 10 b^* a^* 0 a^* 010 b^* 00 d^* 1 b^* a^* 010 b^* 1 b^* a^* b^* a^* 010 b^* a^* 0 a^* 0 a^* b^* 00 a^* 0 a^* 0 a^* b^* 10 b^* 100 a^* b^* 100 a^* 0 a^* 0 a^* 010 b^* a^* 010 b^* 10` → `0 a^* 0 a^* b^* h^* a^* 0 a^* 010 b^* 10 a^* b^* a^* 0 a^* b^* 100 a^* 010 b^* 10 a^* 010 b^* 1 b^* 1 b^* a^* 0 a^* 0100 a^* 0 a^* 0 a^* b^* 100 a^* 0 a^* b^* 00 d^* 0 b^* 00 d^* 10100 d^* b^* 1 b^* 00 a^* 0 a^* 0 a^* 0 a^* b^* 1 b^* 100 d^* c^* 0 a^* 0 a^* 010 b^* 1 b^* 100 a^* 0100 a^* 0 a^* 010 b^* 10 a^* 0 a^* 010 b^* 00 a^* 010 b^* a^* 010 b^* 1 b^* a^* b^* a^* 0100 a^* 010 b^*` | x0 at N1 → x0 + 841; z0 → 4; z1 → 4; z2 → 3; z3 → 2; z4 → 2; z5 → 5; z6 → 2; z7 → 6; z8 → 4; z9 → 2; z10 → 2; … | 21323309 |
| 6 | 1 | L D→D | N1 a, M a, M a | at M: `0 a^* 0 a^* b^* h^* a^* 0` → `b^* 1 b^* 100 d^*` | x0 at N1 → x0 + 5; x1 at M → x1 + 2; x2 at M → x2 − 1; z0 → 4; z1 → 3; z2 → 2 | 77923 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `6` (block size and back symbol chosen by its probe), 598980 macro steps, about 10^7 machine steps, ended by budget. Each token is a run of one 6-cell block. 2538 end visits (10^6 to 10^7 steps); 2033 kinds of change, top 10 cover 11%.

Blocks: `a = 111111`, `b = 101001`, `c = 101111`, `d = 010010`, `e = 101110`, `f = 101010`, `g = 110101`, `h = 010011`, `i = 011111`, `j = 111101`, `k = 010101`, `l = 001101`, `m = 101101`, `n = 011001`, `o = 010111`, `p = 110111`, `q = 011110`, `r = 100111`, `s = 100101`, `t = 111010`, `u = 011011`, `v = 011010`, `w = 111011`, `x = 010100`, `y = 110110`, `z = 110010`

Last tape: `a^1342 g^1 o^1 c^1 w33^1 y^1 r^1 q^1 j^1 w37^1 k^1 a^1 k^1 q^1 j^1 p^1 b^1 k^1 q^1 s^1 w34^1 j^1 l^1 m^1 w31^1 w34^1 a^1 k^1 i^1 t^1 w33^1 w30^1 f^1 u^1 v^1 w35^1 t^1 x^1 b^1 c^1 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 47 | L E→D | N0 a | at N1: `w27^* f^* w26^*` → `k^* q^*` | x0 at N0 → x0 + 1; z0 → 1; z1 → 1 | 1856, 1892, 2156, … |
| 2 | 47 | L E→D | none | at N1: `f^* b^*` → `g^* o^*` | z0 → 1; z1 → 1 | 2220, 2292, 2580, … |
| 3 | 36 | L E→D | none | at N1: `k^* h^*` → `f^* c^*` | z0 → 1; z1 → 1 | 1894, 2086, 2206, … |
| 4 | 35 | L E→D | none | at N1: `g^* x^*` → `t^* w34^*` | z0 → 1; z1 → 1 | 2282, 2762, 2786, … |
| 5 | 30 | L E→D | none | at N1: `t^* f^* u^*` → `j^* k^* w^*` | z0 → 1; z1 → 1; z2 → 1 | 2068, 3724, 3832, … |
| 6 | 28 | L E→D | none | at N1: `j^* k^* l^*` → `w27^* f^* j^*` | z0 → 1; z1 → 1; z2 → 1 | 2706, 4350, 4590, … |
| 7 | 16 | L E→D | none | at N1: `b^* w29^*` → `h^* w33^*` | z0 → 1; z1 → 1 | 2082, 2346, 3942, … |
| 8 | 16 | L E→D | N0 a | at N1: `h^* b^*` → `w27^* w26^* w^*` | x0 at N0 → x0 − 1; z0 → 1; z1 → 1; z2 → 1 | 2548, 3652, 4756, … |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB1RA_1LC1RE_---0LD_1LE1LD_0RA0LF_1LF0LB` and `python3 tools/ruledraft/deepview.py 1RB1RA_1LC1RE_---0LD_1LE1LD_0RA0LF_1LF0LB`.
