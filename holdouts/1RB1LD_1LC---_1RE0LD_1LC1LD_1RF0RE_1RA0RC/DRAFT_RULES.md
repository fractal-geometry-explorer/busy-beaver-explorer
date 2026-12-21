# Draft rule table: `1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F08. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** Decoded: the head is a ray among walls (pairs of equal cells) in alternating tape; the low levels of the resulting counter repeat every 2, 8 and 32 sweeps, the high part is chaotic. A halt needs a turn on 1100 that comes back in the wrong phase; random model about 0.05 per doubling of the sweeps. No halt in 3.17*10^15 steps; the hunt slows as the walls multiply.

**Why a rule table is or is not there yet.** At 10^9 steps the 16973 visits to the tape ends show 4102 different kinds of change (1722 of them first seen in the second half); the 10 most common cover only 66%. Changes stay near the ends (only 8% of visits reach the far half; median 14 words changed). The number of words on the tape keeps growing (1 → 240 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (rleaccel_rec, setting 6b) reached about 10^7 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 16975 of 16975 visits (from step 1). **Verdict: open-ended** (new kinds of change keep appearing). Kinds: 4102 in 16973 consecutive same-side pairs; top 5 cover 42%, top 10 66%, kinds seen 3 or more times 76%. Cells not in repeated words: 0.6%.

Words: `a = 10`, `b = 1010111`, `c = 101011010110`, `d = 10101`, `e = 1`, `f = 101010101`, `g = 101101010101`, `h = 01010`, `i = 010101010`, `j = 1010101`

Last tape (from the left): `e^2 0 e^2 i^2 a^8205 e^2 0 a^3 e^2 h^2 a^2065 e^2 0 j^2 0 a^10 e^2 0 a^10 0 a^3353 e^4 0 a^50 e^2 0 a^1075 e^2 0 a^40 0 a^707 e^4 0 a^20 e^2 0 a^136 e^4 0 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 2045 | L C→C | none | at N3: `i^* a^* 0 a^* 010` → `0 j^* 0 a^* e^* 0 a^* e^* 0` | z0 → 2; z1 → y1 + 1; z2 → 4; z3 → 2; z4 → 4 | 448, 496, 544, … |
| 2 | 2043 | L C→C | M a | at N3: `i^* a^* 0 a^* h^*` → `0 j^* 0 a^* e^* 0 a^* e^* 0100` | x0 at M → x0 + 2; z0 → 2; z1 → y1 + 1; z2 → 4; z3 → 2; z4 → 4 | 520, 616, 664, … |
| 3 | 1022 | L C→C | M a, M e | at N3: `0 j^* 0 a^* e^* 0 a^* e^* 0100` → `i^* a^* e^* 0 a^* e^* h^*` | x0 at M → x0 − 1; x1 at M → x1 − 2; z0 → 2; z1 → y1; z2 → 2; z3 → 3; z4 → 2; z5 → 2 | 496, 568, 640, … |
| 4 | 1021 | L C→C | none | at N3: `0 j^* 0 a^* e^* 0 a^* e^* 0 e^* 0 a^* e^*` → `i^* a^* e^* 0 a^* e^* 010 e^* 0 a^*` | z0 → 2; z1 → y1; z2 → 2; z3 → 3; z4 → 2; z5 → 2; z6 → y6 + 1 | 544, 616, 688, … |
| 5 | 1018 | L C→C | M a | at N3: `i^* a^* e^* 0 a^* e^* 010 e^* 0 a^* 0 a^*` → `0 j^* 0 a^* e^* 0 a^* e^* 010 e^* 0 a^* 0 a^* e^*` | x0 at M → x0 − 1; z0 → 2; z1 → y1 + 1; z2 → 2; z3 → 3; z4 → 2; z5 → 4; z6 → 1/4·y1 + 57/4; z7 → 5; z8 → 4 | 1290, 1402, 1514, … |
| 6 | 1017 | L C→C | M a | at N3: `0 j^* 0 a^* e^* 0 a^* e^* 0 e^* 0 a^* i^*` → `i^* a^* 0 a^* 010 e^* 0 a^* e^* 0 a^* 0` | x0 at M → x0 + 4; z0 → 2; z1 → y1; z2 → 4; z3 → 2; z4 → 1/4·y1 + 31/2; z5 → 4; z6 → 3 | 832, 904, 976, … |
| 7 | 1017 | L C→C | M a | at N3: `0 j^* 0 a^* e^* 0 a^* e^* 0 e^* 0 a^* e^* 0 a^* 0 a^*` → `i^* a^* e^* 0 a^* e^* 010 e^* 0 a^* e^* 0 a^* e^* 0 a^* e^*` | x0 at M → x0 − 1; z0 → 2; z1 → y1; z2 → 2; z3 → 3; z4 → 2; z5 → 2; z6 → 1/4·y1 + 57/4; z7 → 2; z8 → 4; z9 → 4; z10 → 12; … | 964, 1036, 1108, … |
| 8 | 1017 | L C→C | N4 a, M e, M a, M e | at N3: `i^*` → `0 j^* 0` | x0 at N4 → x0 + 1; x1 at M → x1 + 2; x2 at M → x2 + 1; x3 at M → x3 − 2; z0 → 2 | 1346, 1458, 1570, … |
| 9 | 508 | L C→C | M a | at N3: `0 j^* 0 a^* e^* 0 a^* e^* 0100 a^* e^* 0 a^* e^* 0 a^* e^* 0 a^*` → `i^* a^* e^* 0 a^* e^* h^* a^* e^* 0 a^* 0 a^* e^* 0 a^* e^*` | x0 at M → x0 − 1; z0 → 2; z1 → y1; z2 → 2; z3 → 3; z4 → 2; z5 → 2; z6 → 1/4·y1 + 47/4; z7 → 2; z8 → 6; z9 → 13; z10 → 2; … | 1138, 1282, 1426, … |
| 10 | 508 | L C→C | M a | at N3: `0 j^* 0 a^* e^* 0 a^* e^* 0 e^* 0 a^* e^* 0 a^* e^* 0 a^* e^* 0 a^*` → `i^* a^* 0 a^* 010 e^* 0 a^* e^* 0 a^* 0 a^* e^* 0 a^* e^*` | x0 at M → x0 − 1; z0 → 2; z1 → y1; z2 → 4; z3 → 2; z4 → 1/4·y1 + 27/2; z5 → 2; z6 → 6; z7 → 13; z8 → 2; z9 → 9; z10 → 4 | 1138, 1282, 1426, … |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `6b` (block size and back symbol chosen by its probe), 1039293 macro steps, about 10^7 machine steps, ended by budget. Each token is a run of one 6-cell block. 1592 end visits (10^6 to 10^7 steps); 1122 kinds of change, top 10 cover 24%.

Blocks: `a = 010110`, `b = 101010`, `c = 110101`, `d = 010101`, `e = 011110`, `f = 101011`, `g = 110100`, `h = 101101`, `i = 010100`, `j = 001010`, `k = 011010`, `l = 100101`, `m = 001011`, `n = 101111`, `o = 010111`, `p = 110110`, `q = 111010`, `r = 111011`, `s = 101000`, `t = 010010`, `u = 000010`, `v = 100001`, `w = 101001`, `x = 000101`, `y = 011011`, `z = 111101`

Last tape: `u^1 w^1 d^1 j^1 b^809 l^1 a^1 h^1 d^206 i^1 b^1 f^1 d^4 a^1 b^3 d^198 i^1 b^5 f^1 d^85 t^1 b^7 h^1 d^136 i^1 b^8 w^1 d^14 b^11 v^1 d^30 k^1 b^11 l^1 d^14 b^6 c^1 d^30 k^1 b^3 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 89 | L D→D | none | at N2: `l^* d^* i^* b^* l^* b^* h^* d^* i^*` → `c^* d^* k^* f^* o^* b^* w^* d^* o^*` | z0 → 1; z1 → y1 + 1; z2 → 1; z3 → 1; z4 → 1; z5 → 1/4·y1 + 9/2; z6 → 1; z7 → 1; z8 → 1 | 11418, 12258, 13098, … |
| 2 | 88 | L D→D | none | at N2: `l^* d^* i^* b^* l^* b^* z^* i^* b^* w^*` → `c^* d^* k^* f^* o^* b^* f^* d^* b^* n^*` | z0 → 1; z1 → y1 + 1; z2 → 1; z3 → 1; z4 → 1; z5 → 1/4·y1 + 9/2; z6 → 1; z7 → 2; z8 → 4; z9 → 1 | 11966, 12806, 13646, … |
| 3 | 88 | L D→D | none | at N2: `c^* d^* k^* f^* k^* b^* l^* i^* b^* w^*` → `l^* d^* b^* h^* k^* b^* f^* d^* o^* b^* n^*` | z0 → 1; z1 → y1 + 1; z2 → 1; z3 → 1; z4 → 1; z5 → 1/4·y1 + 15/4; z6 → 1; z7 → 1; z8 → 1; z9 → 4; z10 → 1 | 10452, 11172, 11892, … |
| 4 | 44 | L D→D | none | at N2: `c^* d^* k^* f^* k^* b^* f^* d^* b^* h^* d^* j^*` → `l^* d^* b^* h^* k^* b^* w^* d^* i^* b^* h^* d^* q^*` | z0 → 1; z1 → y1 + 1; z2 → 1; z3 → 1; z4 → 1; z5 → 1/4·y1 + 15/4; z6 → 1; z7 → 1; z8 → 1; z9 → 4; z10 → 1; z11 → 3; … | 10882, 12322, 13762, … |
| 5 | 18 | L D→D | none | at N2: `l^* d^* b^* h^* k^* b^* w^* d^* i^* b^* h^* d^* a^* b^* l^*` → `c^* d^* e^* f^* g^* b^* n^* d^* k^* b^* c^* d^* i^* b^* z^*` | z0 → 1; z1 → y1; z2 → 1; z3 → 1; z4 → 1; z5 → 1/4·y1 + 9/2; z6 → 1; z7 → 1; z8 → 1; z9 → 4; z10 → 1; z11 → 2; … | 14844, 18444, 22044, … |
| 6 | 18 | L D→D | none | at N2: `c^* d^* e^* f^* p^* b^* h^* d^* i^* b^* h^* d^* a^* b^* w^*` → `l^* d^* i^* b^* l^* j^* b^* n^* d^* k^* b^* c^* d^* i^* b^* n^*` | z0 → 1; z1 → y1; z2 → 1; z3 → 1; z4 → 1; z5 → 1; z6 → 1/4·y1 + 4; z7 → 1; z8 → 1; z9 → 1; z10 → 4; z11 → 1; … | 14908, 18220, 21532, … |
| 7 | 16 | L D→D | M d | at N2: `c^* d^* k^* f^* o^* b^* w^* d^* o^* b^* h^* d^* a^* b^*` → `l^* d^* b^* h^* t^* b^* f^* d^* k^* b^* c^* d^* i^* b^* f^* c^*` | x0 at M → x0 − 1; z0 → 1; z1 → y1 + 1; z2 → 1; z3 → 1; z4 → 1; z5 → 1/4·y1 + 17/4; z6 → 1; z7 → 1; z8 → 1; z9 → 4; z10 → 1; … | 11858, 14978, 18098, … |
| 8 | 8 | L D→D | none | at N2: `c^* d^* e^* f^* p^* b^* h^* d^* i^* b^* h^* d^* q^* b^* w^* d^* i^*` → `l^* d^* i^* b^* l^* j^* b^* n^* d^* k^* b^* c^* d^* a^* b^* f^* d^* o^*` | z0 → 1; z1 → y1; z2 → 1; z3 → 1; z4 → 1; z5 → 1; z6 → 1/4·y1 + 4; z7 → 1; z8 → 1; z9 → 1; z10 → 4; z11 → 1; … | 13208, 20096, 26984, … |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC` and `python3 tools/ruledraft/deepview.py 1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC`.
