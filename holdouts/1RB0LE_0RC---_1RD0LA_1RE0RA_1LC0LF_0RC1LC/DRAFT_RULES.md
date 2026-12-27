# Draft rule table: `1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F07. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** The tape settles into a background of 0011 words carrying sparse defects, with a counter of 4-cell digits at its fixed left end; the head bounces between the growing right end and the defects. No macro machine yet; only bounded runs are proved.

**Why a rule table is or is not there yet.** At 10^9 steps the 16462 visits to the tape ends show 474 different kinds of change (75 of them first seen in the second half); the 10 most common cover only 85%. Changes stay near the ends (only 22% of visits reach the far half; median 3 words changed). The number of words on the tape keeps growing (1 → 222 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (rleaccel_rec, setting 6b) reached about 10^7 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 16464 of 16464 visits (from step 1). **Verdict: scattered** (many kinds of change, none dominant). Kinds: 474 in 16462 consecutive same-side pairs; top 5 cover 53%, top 10 85%, kinds seen 3 or more times 97%. Cells not in repeated words: 0.7%.

Words: `a = 11111010`, `b = 111110101111`, `c = 101010101111`, `d = 1`, `e = 10`

Last tape (from the left): `10 a^7 c^5 a^4 d^9 010 d^9 010 d^17 010 d^9 010 d^9 010 d^21 010 d^13 010 d^9 010 d^9 010 d^9 010 d^9 010 d^9 010 d^9 010 d^9 010 d^9 010 d^9 010 d^9 010 d^9 010 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1770 | R E→E | N3 a | at M: `e^*` → `∅` | x0 at N3 → x0 + 1 | 2368, 2736, 3058, … |
| 2 | 1766 | R E→E | N3 a | at M: `e^*` → `10` | x0 at N3 → x0 + 1 | 1954, 2092, 2138, … |
| 3 | 1749 | R E→E | M e, N3 a |  | x0 at M → x0 − 3; x1 at N3 → x1 + 1 | 2414, 2782, 3104, … |
| 4 | 1727 | R E→E | M a, M a, N3 a | at M: `10` → `d^* 010` | x0 at M → x0 − 1; x1 at M → x1 − 1; x2 at N3 → x2 + 1; z0 → 9 | 2138, 2184, 2322, … |
| 5 | 1694 | R E→E | M a, N3 a | at M: `e^*` → `d^* 0` | x0 at M → x0 − 1; x1 at N3 → x1 + 1; z0 → 5 | 2690, 3012, 3288, … |
| 6 | 1689 | R E→E | M d, M a, N3 a | at M: `0 e^*` → `010` | x0 at M → x0 + 4; x1 at M → x1 − 1; x2 at N3 → x2 + 1 | 2828, 3150, 3242, … |
| 7 | 1667 | R E→E | M a, M d, M a, N3 a | at M: `∅` → `e^*` | x0 at M → x0 − 1; x1 at M → x1 + 4; x2 at M → x2 − 1; x3 at N3 → x3 + 1; z0 → 3 | 3066, 3342, 3848, … |
| 8 | 1645 | R E→E | M a, M a, N3 a | at M: `∅` → `e^*` | x0 at M → x0 − 1; x1 at M → x1 − 1; x2 at N3 → x2 + 1; z0 → 5 | 3120, 3396, 3902, … |
| 9 | 166 | R D→E | N0 d | at N0: `∅` → `0 d^*` | x0 at N0 → x0 + 1; z0 → 3 | 17 |
| 10 | 166 | R E→E | N6 d | at N5: `010 d^* 0` → `0 e^*` | x0 at N6 → x0 + 4; z0 → 3 | 76 |

**Phase level, side R.** 12 phase starts (a change of a kind not seen in the last four), 11 kinds of change between consecutive starts, top 10 cover 91%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1 | R E→E | many F a, many M a, many N a | at F2: `d^* 0 e^* d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 a^* d^* 010 d^* 0 e^* d^* 010 d^* 0 e^*` → `e^* d^* 0 e^* d^* 0 e^* d^* 0 e^* d^* 0 e^* a^* c^* b^* d^* 0 e^* d^* 010 a^* e^* a^* d^* 010 a^* d^* 010 a^* d^* 010` | z0 → 6; z1 → 5; z2 → 3; z3 → 5; z4 → 3; z5 → 5; z6 → 3; z7 → 5; z8 → 5; z9 → 3; z10 → 2; z11 → 5 | 15359534 |
| 2 | 1 | R E→E | many M a, many M d, many N a | at M: `c^* b^*` → `e^* d^* 0 d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 010` | z0 → 4; z1 → 5; z2 → 9; z3 → 9; z4 → 9; z5 → 9; z6 → 9; z7 → 9 | 1954410 |
| 3 | 1 | R E→E | many F a, many M a, many N a | at F2: `e^* d^* 0 e^* d^* 0 e^* d^* 0 e^* d^* 0 e^* a^* e^* d^* 0 d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 0 e^* d^* 010 a^* e^*` → `c^* e^* d^* 0 e^* d^* 0 e^* d^* 0 e^* d^* 0 e^* d^* 0 e^* d^* 0 e^* d^* 0 e^* d^* 0 e^* d^* 0 e^* d^* 0 e^* d^* 0 e^* a^* d^* 0 a^* c^* d^* 0 e^* a^* d^* 010 a^* d^* 010 a^* d^* 010 a^* d^* 010 a^* d^* 010 a^* d^* 010` | z0 → 9; z1 → 10; z2 → 5; z3 → 3; z4 → 5; z5 → 3; z6 → 5; z7 → 3; z8 → 5; z9 → 3; z10 → 5; z11 → 3 | 60210842 |
| 4 | 1 | R E→E | many M a, many M d, many N a | at M: `0 e^* d^* 0 e^* d^* 0 e^* a^* d^* 0 a^* c^* d^* 0 e^*` → `010 d^* 010 d^* 010 d^* 010 d^* 010 a^* d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 0 e^* d^* 010 d^* 0 e^* a^* d^* 010 a^* d^* 010` | z0 → 9; z1 → 9; z2 → 9; z3 → 13; z4 → 2; z5 → 9; z6 → 9; z7 → 17; z8 → 9; z9 → 9; z10 → 9; z11 → 17 | 73624316 |
| 5 | 1 | R E→E | many M a, many M d, many N a | at M: `e^* d^* 0 e^* d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 a^* d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 0 e^* d^* 010 d^* 0 e^*` → `d^* 010 d^* 010 d^* 010 d^* 010 a^* d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 0 e^* d^* 0 e^* a^* d^* 010 a^* d^* 010 a^* d^* 010 a^* d^* 010` | z0 → 9; z1 → 9; z2 → 9; z3 → 13; z4 → 2; z5 → 9; z6 → 9; z7 → 17; z8 → 9; z9 → 9; z10 → 21; z11 → 13 | 90743072 |
| 6 | 1 | R E→E | many M a, many N a | at M: `0 e^* d^* 0 e^* d^* 0 d^* 010 d^* 010 d^* 010 d^* 010 a^* d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 0 e^* d^* 0 e^*` → `010 d^* 0 b^* d^* 010 a^* d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 010 d^* 0 d^* 010 d^* 0 e^* d^* 010 d^* 0 e^* a^* d^* 010 a^* d^* 010` | z0 → 5; z1 → 2; z2 → 9; z3 → 2; z4 → 9; z5 → 9; z6 → 17; z7 → 9; z8 → 9; z9 → 21; z10 → 13; z11 → 9 | 52106558 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `6b` (block size and back symbol chosen by its probe), 962901 macro steps, about 10^7 machine steps, ended by budget. Each token is a run of one 6-cell block. 353 end visits (10^6 to 10^7 steps); 317 kinds of change, top 10 cover 12%.

Blocks: `a = 000001`, `b = 011111`, `c = 010111`, `d = 110101`, `e = 111101`, `f = 011010`, `g = 111110`, `h = 101111`, `i = 101011`, `j = 111010`, `k = 101010`, `l = 111111`, `m = 111011`, `n = 000101`, `o = 101101`, `p = 100110`, `q = 011001`, `r = 011000`, `s = 100111`, `t = 001100`, `u = 110011`, `v = 000100`, `w = 110001`, `x = 010011`, `y = 010001`, `z = 100000`

Last tape: `c^1 d^1 e^1 b^1 c^1 d^1 l^1 d^1 b^1 e^1 b^1 e^1 b^1 e^1 b^1 e^1 b^1 l^1 d^1 e^1 b^1 c^1 l^1 c^1 l^1 w26^1 b^1 i^1 j^1 k^1 h^1 i^1 j^1 g^1 h^1 i^1 j^1 k^1 h^1 i^1 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 7 | R E→E | N3 l | at N2: `j^* g^* i^*` → `h^* i^* m^*` | x0 at N3 → x0 + 1; z0 → 1; z1 → 1; z2 → 1 | 166 |
| 2 | 7 | R E→E | none | at N4: `j^* l^*` → `l^* i^* j^* g^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 1 | 412 |
| 3 | 7 | R C→E | none | at N2: `g^* h^* k^*` → `l^* j^* i^* m^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 1 | 100 |
| 4 | 7 | R E→E | none | at N5: `g^* h^* l^* j^*` → `l^* j^* k^* g^* h^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 1 | 320 |
| 5 | 3 | R D→E | none | at M: `j^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* o^*` → `m^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* l^* j^* g^* i^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 1; z5 → 1; z6 → 1; z7 → 1; z8 → 1; z9 → 1; z10 → 1; z11 → 1; … | 2812 |
| 6 | 3 | R E→E | none | at M: `g^* h^* i^* m^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* l^*` → `l^* j^* k^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* l^* i^* j^* g^* h^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 1; z5 → 1; z6 → 1; z7 → 1; z8 → 1; z9 → 1; z10 → 1; z11 → 1; … | 8830 |
| 7 | 3 | R A→E | none | at N3: `i^* l^* i^* j^*` → `g^* k^* h^* i^* m^*` | z0 → 1; z1 → 2; z2 → 1; z3 → 1; z4 → 1 | 308 |
| 8 | 2 | R E→E | none | at M: `g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* l^* j^* k^*` → `l^* m^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* g^* h^* i^* j^* l^* j^* g^* h^* i^* j^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 1; z5 → 1; z6 → 1; z7 → 1; z8 → 1; z9 → 1; z10 → 1; z11 → 1; … | 5088 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC` and `python3 tools/ruledraft/deepview.py 1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC`.
