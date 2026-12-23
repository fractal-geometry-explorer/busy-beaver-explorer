# Draft rule table: `1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_---0RC`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F07. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A cousin of 1RB0RF_0LC---_1LD1LC_...: the same multi-level bouncer of (6k+3)-cell words, dense 1^(6k+1) 00 on one side of the head and sparse 011 (01)^(3k) on the other, ending in a staircase of 1^(3m) 011011(01)^j blocks on the right.

**Why a rule table is or is not there yet.** At 10^9 steps the 10107 visits to the tape ends show 257 different kinds of change (26 of them first seen in the second half); the 10 most common cover only 96%. A visit often changes the tape far from the end the head came from (86% of visits change a word in the far half; median 2 words changed, 90th percentile 9): the interior is rewritten all the time, as in a gas of moving defects, not only at the ends. The number of words on the tape keeps growing (1 → 7531 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (rleaccel_rec, setting 6b) reached about 10^7 steps; between its phase starts there are 22 kinds of change in 22 phases.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 10109 of 10109 visits (from step 1). **Verdict: scattered** (many kinds of change, none dominant). Kinds: 257 in 10107 consecutive same-side pairs; top 5 cover 95%, top 10 96%, kinds seen 3 or more times 98%. Cells not in repeated words: 5.6%.

Words: `a = 10`, `b = 011010101`, `c = 101`, `d = 1`, `e = 111001111`, `f = 100`

Last tape (from the left): `c^15 0 c^2 0 a^2 d^2 0 a^3 d^2 0 a^3 d^2 0 a^3 d^2 0 a^3 d^2 0 a^3 d^2 0 a^3 d^2 0 a^3 d^2 0 a^3 d^2 0 a^3 d^2 0 a^3 d^2 0 a^3 d^2 0 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 5112 | L C→C | N0 c, M d |  | x0 at N0 → x0 + 2; x1 at M → x1 − 3 | 919, 943, 1135, … |
| 2 | 1754 | L C→C | N0 c, M a | at M: `0 d^* 0 d^* 0 a^* d^*` → `d^* 0 a^*` | x0 at N0 → x0 + 2; x1 at M → x1 + 1; z0 → 2; z1 → y2 + 1 | 437, 449, 485, … |
| 3 | 1275 | L C→C | N0 c | at M: `d^*` → `∅` | x0 at N0 → x0 + 2 | 967, 1039, 1219, … |
| 4 | 1238 | L C→C | N0 c, M a, M a, M d | at M: `0 d^* 0` → `∅` | x0 at N0 → x0 + 2; x1 at M → x1 + 1; x2 at M → x2 + 1; x3 at M → x3 − 3 | 905, 1157, 1181, … |
| 5 | 184 | L C→C | N0 c, F1 d |  | x0 at N0 → x0 + 2; x1 at F1 → x1 − 3 | 355, 379, 403, … |
| 6 | 58 | L C→C | N0 c, M a, M d | at M: `d^* 0` → `∅` | x0 at N0 → x0 + 2; x1 at M → x1 + 1; x2 at M → x2 − 2 | 1183, 1867, 1891, … |
| 7 | 41 | R D→D | none | at N2: `00 d^* 0010` → `0100 d^* 0` | z0 → y0 + 4 | 59, 71, 83, … |
| 8 | 29 | L C→C | N0 c, M a, M d | at M: `0 d^* 0 d^* 010` → `d^* 0 a^*` | x0 at N0 → x0 + 2; x1 at M → x1 + 1; x2 at M → x2 − 3; z0 → 2; z1 → 2 | 1121, 1829, 2501, … |
| 9 | 27 | L C→C | N0 c, F6 d |  | x0 at N0 → x0 + 2; x1 at F6 → x1 − 3 | 37855, 37879, 37903, … |
| 10 | 23 | L B→C | none | at N0: `d^* 0` → `10 d^* 00` | z0 → 2 | 16 |

**Phase level, side L.** 1083 phase starts (a change of a kind not seen in the last four), 110 kinds of change between consecutive starts, top 10 cover 90%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 909 | L C→C | N0 c, M a, M d, M a, M d | at M: `d^* 0 d^* 0` → `∅` | x0 at N0 → x0 + 2/3·x2 + 2; x1 at M → x1 + 1; x2 at M → 2; x3 at M → x3 + 1; x4 at M → x4 − 3 | 10761, 21441, 22821, … |
| 2 | 33 | L C→C | N0 c, M a, M d | at M: `d^* 0` → `∅` | x0 at N0 → x0 + 2/3·x2 − 2/3; x1 at M → x1 + 1; x2 at M → 2 | 5601, 20015, 21873, … |
| 3 | 8 | L C→C | N0 c, M a, M d, M d | at M: `d^* 0 d^* 0 a^* d^* 0 d^* 0 d^* 010` → `a^* d^* 0 a^*` | x0 at N0 → x0 + 2/3·x2 + 4; x1 at M → x1 + 1; x2 at M → 2; x3 at M → x3 − 3; z0 → y2 + 2; z1 → 2; z2 → 2 | 241190, 381710, 605860, … |
| 4 | 7 | L C→C | N0 c, M a, M d, M d | at M: `d^* 0 d^* 010` → `a^*` | x0 at N0 → x0 + 2/3·x2 + 2; x1 at M → x1 + 1; x2 at M → 2; x3 at M → x3 − 3; z0 → 2 | 12033, 193713, 213234, … |
| 5 | 7 | L C→C | N0 c | at M: `010 d^* 0` → `0 a^*` | x0 at N0 → x0 + 2/3·y0 − 2/3; z0 → 2 | 34221, 43415, 199990, … |
| 6 | 4 | L C→C | N0 c, M a, M d, M a, M d | at M: `d^* 0 d^* 0 a^* d^* 0 d^* 0` → `a^*` | x0 at N0 → ? (Δ 20..32); x1 at M → x1 + 1; x2 at M → 2; x3 at M → x3 + 1; x4 at M → x4 − 3; z0 → y2 + 2 | 635228, 986442, 1301064, … |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `6b` (block size and back symbol chosen by its probe), 886949 macro steps, about 10^7 machine steps, ended by budget. Each token is a run of one 6-cell block. 436 end visits (10^6 to 10^7 steps); 117 kinds of change, top 10 cover 56%.

Blocks: `a = 110110`, `b = 110101`, `c = 011010`, `d = 101011`, `e = 010101`, `f = 101010`, `g = 010110`, `h = 011011`, `i = 101101`, `j = 011111`, `k = 111111`, `l = 111110`, `m = 000010`, `n = 010010`, `o = 001111`, `p = 111001`, `q = 110011`, `r = 001001`, `s = 111100`, `t = 100111`, `u = 100100`, `v = 110010`, `w = 100110`, `x = 111101`, `y = 010111`, `z = 101111`

Last tape: `a^152 b^1 c^1 d^1 e^1 c^1 d^1 e^1 c^1 d^1 e^1 c^1 d^1 e^1 c^1 d^1 e^1 c^1 d^1 e^1 c^1 d^1 e^1 c^1 d^1 e^1 c^1 d^1 e^1 c^1 d^1 e^1 c^1 d^1 e^1 c^1 d^1 e^1 c^1 d^1 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 39 | L B→B | N0 a | at M: `k^*` → `∅` | x0 at N0 → x0 + 2 | 22838, 23342, 23942, … |
| 2 | 37 | L B→B | N0 a | at M: `h^* e^* y^* h^* e^* y^*` → `i^* e^* f^*` | x0 at N0 → x0 + 2; z0 → 1; z1 → 2; z2 → 2 | 6934, 7366, 7798, … |
| 3 | 34 | L A→A | N0 i, M e | at M: `w32^* c^* f^* w30^* c^* f^* w30^*` → `f^* i^* e^* w32^*` | x0 at N0 → x0 + 2; x1 at M → x1 + 1; z0 → 2; z1 → 1; z2 → 1; z3 → 1 | 1654, 2086, 2518, … |
| 4 | 29 | L B→B | N0 a | at M: `w33^* f^* d^* i^* f^* d^* i^*` → `g^* f^* b^* e^* w33^*` | x0 at N0 → x0 + 2; z0 → 1; z1 → 2; z2 → 1; z3 → 1; z4 → 1 | 14230, 14662, 15094, … |
| 5 | 27 | L A→A | N0 i | at M: `k^*` → `∅` | x0 at N0 → x0 + 2 | 14606, 15110, 15710, … |
| 6 | 23 | L A→A | N0 i | at M: `w^* b^* e^* a^* b^* e^* a^*` → `d^* e^* c^* f^* w^*` | x0 at N0 → x0 + 2; z0 → 1; z1 → 2; z2 → 1; z3 → 1; z4 → 1 | 3550, 3982, 4414, … |
| 7 | 19 | L B→B | N0 a, M k |  | x0 at N0 → x0 + 2; x1 at M → x1 − 1 | 22742, 23246, 23846, … |
| 8 | 18 | L A→A | N0 i, M k |  | x0 at N0 → x0 + 2; x1 at M → x1 − 1 | 15014, 15614, 16718, … |

**Phase level, side L.** 23 phase starts, 22 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1 | L A→A | N0 i | at M: `w^* b^* e^* a^* b^* e^* a^* b^* e^* a^* b^* e^* a^* b^* e^* a^* b^* e^* a^* b^* e^* a^* b^* e^* a^* b^* e^* a^* b^* e^* a^* b^* e^* a^* b^* e^* a^* b^* e^* a^* b^* e^* a^* b^* e^* a^* b^* e^* a^* b^* e^* a^* b^* e^* a^* b^* e^* a^* b^* e^* a^* b^* e^* a^* b^* e^* a^* b^* e^* a^* b^* e^* a^* b^* e^* a^* b^* e^* a^* b^* e^* a^* b^* e^* a^* b^* e^* a^* b^* e^* a^* b^* e^* a^* b^* e^* a^* b^* e^* a^* b^* e^* a^* b^* e^* a^* b^* e^* a^* b^* e^* a^* b^* e^* a^* b^* e^* a^* b^* e^* a^* b^* e^* a^* b^* e^* a^* b^* e^* a^* b^* e^* a^* b^* e^* a^* b^* e^* j^* x^* i^* e^* j^* x^* i^* e^* a^* b^* k^* h^* e^* y^* k^* h^* e^* y^*` → `d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* b^* e^* g^* f^* d^* e^* h^* e^* f^*` | x0 at N0 → x0 + 62; z0 → 1; z1 → 2; z2 → 1; z3 → 1; z4 → 1; z5 → 2; z6 → 1; z7 → 1; z8 → 1; z9 → 2; z10 → 1; … | 317422 |
| 2 | 1 | L A→A | N0 i, M i | at M: `k^* h^* e^* y^* k^* h^* e^* y^* k^* h^* e^* y^* k^* h^* e^* y^* k^* h^* e^* y^* k^* h^* e^* y^* k^* h^* e^* y^* k^* h^* e^* y^* k^* h^* e^* y^* k^* h^* e^* f^* w^* b^* k^* x^*` → `i^* e^* f^* i^* e^* f^* i^* e^* f^* i^* e^* f^* i^* e^* f^* i^* e^* c^*` | x0 at N0 → x0 + 56; x1 at M → x1 + 1; z0 → 1; z1 → 4; z2 → 4; z3 → 1; z4 → 4; z5 → 4; z6 → 1; z7 → 4; z8 → 4; z9 → 1; … | 520618 |
| 3 | 1 | L A→A | N0 i | at M: `j^* k^* x^* i^* e^* j^*` → `g^* f^* d^*` | x0 at N0 → x0 + 10; z0 → 1; z1 → 5; z2 → 1 | 112028 |
| 4 | 1 | L A→A | N0 i | at N1: `f^* b^* g^* f^* b^* g^* f^* b^* g^* f^* b^* g^* f^* b^* g^* f^* b^* g^* b^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* b^* e^* g^* f^* d^* e^* h^* e^* f^* i^* e^* f^* i^* e^* f^* i^* e^* f^* i^* e^* f^* i^* e^* f^* i^* e^* c^* i^* e^* g^* f^* d^* k^* x^* i^* e^* g^* z^* h^* e^* j^* k^* l^*` → `c^* f^* i^* e^* f^* i^* e^* f^* i^* e^* f^* i^* e^* w32^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* i^* e^* j^* i^* f^* d^* k^* i^* f^* d^* k^* i^* f^* z^* k^* l^* a^* f^* z^* k^* l^* a^* f^* z^* k^* l^* a^* f^* z^* k^* l^* a^* f^* z^* k^* l^* a^* f^* z^* k^* l^* a^* f^* z^* k^* l^* a^* f^* z^* k^* l^* a^* f^* z^* k^* l^* a^* f^* z^* k^* l^* a^* f^* z^* k^* l^* a^* f^* z^* k^* l^* a^* f^* z^* k^* l^* a^* f^* z^* k^* l^* a^* f^* z^* k^* w30^* c^* i^* e^* g^* f^* z^* k^* w30^* c^* f^* k^* w30^* c^* f^* k^* w30^* c^* f^* k^* l^* a^* d^* c^* f^* d^* k^* i^* w31^*` | x0 at N0 → x0 − 123; z0 → 1; z1 → 1; z2 → 1; z3 → 2; z4 → 2; z5 → 1; z6 → 2; z7 → 2; z8 → 1; z9 → 2; z10 → 2; … | 1302704 |
| 5 | 1 | L A→A | N0 i, M e, M k | at M: `w32^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* w30^* c^* f^* i^* e^* j^* i^* f^* d^* k^* i^* f^* d^* k^* i^* f^* z^* k^* l^* a^* f^* z^* k^* l^* a^* f^* z^* k^* l^* a^* f^* z^* k^* l^* a^* f^* z^* k^* l^* a^* f^* z^* k^* l^* a^* f^* z^* k^* l^* a^* f^* z^* k^* l^* a^* f^* z^* k^* l^* a^* f^* z^* k^* l^* a^* f^* z^* k^* l^* a^* f^* z^* k^* l^* a^* f^* z^* k^* l^* a^* f^* z^* k^* l^* a^* f^* z^* k^* w30^* c^* i^* e^* g^* f^* z^* k^* w30^* c^* f^*` → `f^* i^* e^* f^* i^* e^* f^* i^* e^* f^* i^* e^* f^* i^* e^* f^* i^* e^* f^* i^* e^* f^* i^* e^* f^* i^* e^* f^* i^* e^* f^* i^* e^* f^* i^* e^* f^* i^* e^* f^* i^* e^* f^* i^* e^* f^* i^* e^* f^* i^* e^* f^* i^* e^* f^* i^* e^* f^* i^* e^* f^* i^* e^* f^* i^* e^* f^* i^* e^* f^* i^* e^* f^* i^* e^* f^* i^* e^* f^* i^* e^* f^* i^* e^* f^* i^* e^* f^* i^* e^* f^* i^* e^* f^* i^* e^* f^* i^* e^* f^* i^* e^* f^* b^* e^* g^* f^* b^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* c^* f^* d^* e^* h^* e^* f^* b^* e^* h^* e^* y^*` | x0 at N0 → x0 + 156; x1 at M → x1 + 1; x2 at M → x2 − 1; z0 → 2; z1 → 1; z2 → 2; z3 → 2; z4 → 1; z5 → 2; z6 → 2; z7 → 1; z8 → 2; … | 1269730 |
| 6 | 1 | L A→A | N0 i, M e, M f, M k | at M: `y^* k^* w30^* c^*` → `∅` | x0 at N0 → x0 + 10; x1 at M → x1 + 1; x2 at M → x2 + 1; x3 at M → x3 − 1 | 137456 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_---0RC` and `python3 tools/ruledraft/deepview.py 1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_---0RC`.
