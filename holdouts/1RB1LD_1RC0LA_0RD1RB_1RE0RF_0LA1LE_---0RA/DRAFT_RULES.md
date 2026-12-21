# Draft rule table: `1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F07. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A reservoir of 1-blocks, then levels of blocks 1^(6j+1) 00, each level headed by a block 6j−1. At each phase change the count on level j+1 becomes half the count on level j (within −3 and +1, at 41 changes up to 1.67e10 steps), so counts shrink by a factor of about 5 every two levels; the halving is observed, not proved.

**Why a rule table is or is not there yet.** At 10^9 steps the 10324 visits to the tape ends show 234 different kinds of change (24 of them first seen in the second half); the 10 most common cover only 97%. A visit often changes the tape far from the end the head came from (90% of visits change a word in the far half; median 2 words changed, 90th percentile 9): the interior is rewritten all the time, as in a gas of moving defects, not only at the ends. The number of words on the tape keeps growing (1 → 2753 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (rleaccel_rec, setting 6b) reached about 10^7 steps; between its phase starts there are 29 kinds of change in 30 phases.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 10326 of 10326 visits (from step 1). **Verdict: scattered** (many kinds of change, none dominant). Kinds: 234 in 10324 consecutive same-side pairs; top 5 cover 95%, top 10 97%, kinds seen 3 or more times 98%. Cells not in repeated words: 5.0%.

Words: `a = 10`, `b = 011010101`, `c = 101`, `d = 1`, `e = 100`, `f = 111100111`, `g = 1011010`

Last tape (from the left): `e^3191 d^5 00 d^7 00 d^7 00 d^7 00 d^7 00 d^7 00 d^7 00 d^7 00 d^7 00 d^7 00 d^7 00 d^7 00 d^7 00 d^7 00 d^7 00 d^7 00 d^7 00 d^7 00 d^7 00 d^7 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 5703 | L A→A | N0 c, M d |  | x0 at N0 → x0 + 2; x1 at M → x1 − 3 | 595, 763, 787, … |
| 2 | 1479 | L A→A | N0 c | at M: `d^*` → `∅` | x0 at N0 → x0 + 2 | 619, 811, 1495, … |
| 3 | 1446 | L A→A | N0 c, M a, M a, M d | at M: `0 d^* 0` → `∅` | x0 at N0 → x0 + 2; x1 at M → x1 + 1; x2 at M → x2 + 1; x3 at M → x3 − 3 | 773, 1541, 1625, … |
| 4 | 1072 | L A→A | N0 c, M a | at M: `0 d^* 0 d^* 0 a^* d^*` → `d^* 0 a^*` | x0 at N0 → x0 + 2; x1 at M → x1 + 1; z0 → 2; z1 → y2 + 1 | 461, 569, 677, … |
| 5 | 121 | L A→A | N0 c, F1 d |  | x0 at N0 → x0 + 2; x1 at F1 → x1 − 3 | 247, 307, 331, … |
| 6 | 66 | L A→A | N0 c, M a, M d | at M: `d^* 0` → `∅` | x0 at N0 → x0 + 2; x1 at M → x1 + 1; x2 at M → x2 − 2 | 1639, 1975, 3475, … |
| 7 | 41 | R B→B | none | at N2: `00 d^* 0010` → `0100 d^* 0` | z0 → y0 + 4 | 59, 83, 95, … |
| 8 | 27 | L A→A | N0 c, M a, M d | at M: `0 d^* 0 d^* 010` → `d^* 0 a^*` | x0 at N0 → x0 + 2; x1 at M → x1 + 1; x2 at M → x2 − 3; z0 → 2; z1 → 2 | 3773, 4385, 4889, … |
| 9 | 24 | L E→A | none | at N0: `d^* 0` → `10 d^* 00` | z0 → 2 | 16 |
| 10 | 20 | L A→A | N0 c, F7 d |  | x0 at N0 → x0 + 2; x1 at F7 → x1 − 3 | 64651, 100939, 111487, … |

**Phase level, side L.** 1169 phase starts (a change of a kind not seen in the last four), 97 kinds of change between consecutive starts, top 10 cover 92%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1000 | L A→A | N0 c, M a, M d, M a, M d | at M: `d^* 0 d^* 0` → `∅` | x0 at N0 → x0 + 2/3·x2 + 2; x1 at M → x1 + 1; x2 at M → 2; x3 at M → x3 + 1; x4 at M → x4 − 3 | 11289, 12616, 18801, … |
| 2 | 44 | L A→A | N0 c, M a, M d | at M: `d^* 0` → `∅` | x0 at N0 → x0 + 2/3·x2 − 2/3; x1 at M → x1 + 1; x2 at M → 2 | 17301, 22235, 25509, … |
| 3 | 7 | L A→A | N0 c, M a, M d, M d | at M: `d^* 0 d^* 010` → `a^*` | x0 at N0 → x0 + 2/3·x2 + 2; x1 at M → x1 + 1; x2 at M → 2; x3 at M → x3 − 3; z0 → 2 | 21453, 28684, 88573, … |
| 4 | 7 | L A→A | N0 c, M a, M d, M d | at M: `d^* 0 d^* 0 a^* d^* 0 d^* 0 d^* 010` → `a^* d^* 0 a^*` | x0 at N0 → x0 + 2/3·x2 + 4; x1 at M → x1 + 1; x2 at M → 2; x3 at M → x3 − 3; z0 → y2 + 2; z1 → 2; z2 → 2 | 132614, 311754, 426392, … |
| 5 | 5 | L A→A | N0 c, M d, M a, M d, M a, M d | at M: `d^* 0 d^* 0` → `∅` | x0 at N0 → ? (Δ 24..48); x1 at M → 2; x2 at M → x2 + 1; x3 at M → 2; x4 at M → x4 + 1; x5 at M → x5 − 3 | 271246, 467270, 1078782, … |
| 6 | 4 | L A→A | N0 c, M a, M d, M a, M d | at M: `d^* 0 d^* 0 a^* d^* 0 d^* 0` → `a^*` | x0 at N0 → ? (Δ 18..32); x1 at M → x1 + 1; x2 at M → 2; x3 at M → x3 + 1; x4 at M → x4 − 3; z0 → y2 + 2 | 58631, 255788, 284300, … |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `6b` (block size and back symbol chosen by its probe), 857107 macro steps, about 10^7 machine steps, ended by budget. Each token is a run of one 6-cell block. 406 end visits (10^6 to 10^7 steps); 140 kinds of change, top 10 cover 42%.

Blocks: `a = 101100`, `b = 110110`, `c = 101011`, `d = 010101`, `e = 011010`, `f = 101101`, `g = 010110`, `h = 101010`, `i = 110101`, `j = 111110`, `k = 101111`, `l = 111111`, `m = 010100`, `n = 101110`, `o = 011111`, `p = 001101`, `q = 100100`, `r = 111001`, `s = 001111`, `t = 111100`, `u = 110011`, `v = 100111`, `w = 010011`, `x = 111101`, `y = 111011`, `z = 010111`

Last tape: `w42^1 w29^221 u^1 j^1 o^1 u^1 j^1 o^1 u^1 j^1 o^1 u^1 j^1 o^1 u^1 j^1 o^1 u^1 j^1 o^1 u^1 j^1 o^1 u^1 j^1 o^1 u^1 j^1 o^1 u^1 j^1 o^1 u^1 j^1 o^1 u^1 j^1 o^1 u^1 j^1 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 36 | L D→D | N0 f | at M: `l^*` → `∅` | x0 at N0 → x0 + 2 | 13526, 14030, 14630, … |
| 2 | 27 | L A→A | N0 w26 | at M: `l^*` → `∅` | x0 at N0 → x0 + 2 | 25478, 26150, 26558, … |
| 3 | 24 | L D→D | N0 f, M l |  | x0 at N0 → x0 + 2; x1 at M → x1 − 1 | 17558, 18710, 19550, … |
| 4 | 16 | L A→A | N0 w26, M l |  | x0 at N0 → x0 + 2; x1 at M → x1 − 1 | 25382, 26462, 26870, … |
| 5 | 14 | L E→E | N0 b, M l |  | x0 at N0 → x0 + 2; x1 at M → x1 − 1 | 18590, 19262, 20030, … |
| 6 | 14 | L A→A | N0 w26, M d | at M: `w^* e^* h^* y^* e^* h^* y^*` → `h^* f^* d^* w^*` | x0 at N0 → x0 + 2; x1 at M → x1 + 1; z0 → 2; z1 → 1; z2 → 1; z3 → 1 | 15070, 15502, 15934, … |
| 7 | 13 | L E→E | N0 b | at M: `l^*` → `∅` | x0 at N0 → x0 + 2 | 16862, 17966, 18686, … |
| 8 | 11 | L D→D | N0 f | at M: `o^* f^*` → `p^*` | x0 at N0 → x0 + 2; z0 → 1 | 14126, 15230, 16214, … |

**Phase level, side L.** 31 phase starts, 29 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 2 | L E→E | N0 b, M l | at M: `l^* j^* b^*` → `e^*` | x0 at N0 → x0 + 10; x1 at M → x1 − 1; z0 → 1 | 105152, 174872 |
| 2 | 1 | L D→E | none | at N0: `f^* e^* c^* d^* e^* c^* d^* e^* c^* d^* e^* c^* d^* e^* c^* d^* e^* c^* d^* e^* c^* d^* e^* c^* d^* e^* c^* d^* e^* c^* d^* e^* c^* d^* e^* c^* d^* e^* c^* d^* e^* c^* d^* e^* c^* d^* e^* c^* d^* e^* c^* d^* e^* c^* d^* e^* c^* d^* e^* c^* d^* e^* c^* d^* e^* c^* d^* e^* c^* d^* e^* c^* d^* e^* c^* d^* e^* c^* d^* e^* c^* d^* e^* f^* d^* g^* h^* i^* d^* g^* h^* i^* d^* g^* h^* i^* d^* g^* h^* i^* d^* g^* h^* i^* d^* g^* h^* i^* d^* g^* h^* i^* d^* g^* h^* i^* d^* g^* h^* i^* d^* g^* h^* i^* d^* g^* h^* i^* d^* g^* h^* i^* d^* g^* h^* i^* d^* g^* h^* c^* d^* e^* h^* c^* d^* e^* h^* c^* d^* e^* h^* c^* d^* e^* h^* c^* d^* e^* h^* c^* d^* e^* h^* i^* d^* g^* h^* i^* d^* g^* h^* i^* d^* g^* h^* c^* d^* e^* h^* f^* d^* l^* j^* b^* h^* k^* l^* j^* b^* k^* l^* f^* h^* k^* l^* f^* h^* b^* h^* c^*` → `b^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* b^* i^* d^* e^* h^* c^* d^* e^* h^* c^* d^* e^* h^* c^* d^* e^* h^* c^* d^* e^* h^* c^* d^* e^* h^* c^* d^* e^* h^* c^* d^* e^* h^* c^* d^* e^* h^* c^* d^* e^* h^* c^* d^* e^* h^* c^* d^* e^* h^* c^* d^* e^* h^* c^* d^* e^* h^* f^* d^* f^* d^* g^* h^* i^* d^* g^* h^* i^* d^* g^* h^* i^* d^* g^* h^* i^* d^* g^* h^* i^* d^* g^* h^* i^* d^* g^* h^* c^* d^* e^* h^* c^* d^* e^* h^* c^* d^* e^* h^* i^* d^* o^* l^* f^* h^* c^* l^* f^* h^* k^* l^* j^* b^* h^* l^* j^* b^* h^* c^* e^* f^* d^* h^* f^* c^* z^*` | z0 → 30; z1 → 1; z2 → 1; z3 → 1; z4 → 1; z5 → 1; z6 → 1; z7 → 1; z8 → 1; z9 → 1; z10 → 1; z11 → 1; … | 816222 |
| 3 | 1 | L E→E | N0 b, M l | at M: `o^* l^* f^*` → `g^*` | x0 at N0 → x0 + 8; x1 at M → x1 − 1; z0 → 1 | 78018 |
| 4 | 1 | L E→E | N0 b, M h | at M: `c^* l^* f^* h^* k^*` → `i^* d^*` | x0 at N0 → x0 + 6; x1 at M → x1 + 1; z0 → 1; z1 → 5 | 60604 |
| 5 | 1 | L E→D | none | at N0: `b^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* b^* i^* d^* e^* h^* c^* d^* e^* h^* c^* d^* e^* h^* c^* d^* e^* h^* c^* d^* e^* h^* c^* d^* e^* h^* c^* d^* e^* h^* c^* d^* e^* h^* c^* d^* e^* h^* c^* d^* e^* h^* c^* d^* e^* h^* c^* d^* e^* h^* c^* d^* e^* h^* c^* d^* e^* h^* f^* d^* f^* d^* g^* h^* i^* d^* g^* h^* i^* d^* g^* h^* i^* d^* g^* h^* i^* d^* g^* h^* i^* d^* g^* h^* i^* d^* g^* h^* c^* d^* e^* h^* c^* d^* e^* h^* c^* d^* e^* h^* i^* d^* g^* h^* i^* d^* e^* h^* l^* j^* b^* h^* c^* e^* f^* d^* h^* f^* c^* z^*` → `f^* h^* i^* g^* h^* i^* g^* h^* i^* g^* h^* i^* g^* h^* i^* g^* h^* i^* g^* h^* i^* g^* h^* i^* g^* h^* i^* g^* h^* i^* g^* h^* i^* g^* h^* i^* g^* h^* i^* g^* h^* i^* g^* h^* i^* g^* h^* i^* g^* h^* i^* g^* h^* i^* g^* h^* i^* g^* h^* i^* g^* h^* i^* g^* h^* i^* g^* h^* i^* g^* h^* i^* g^* h^* i^* g^* h^* i^* g^* h^* i^* g^* h^* i^* g^* h^* i^* g^* h^* i^* g^* h^* i^* g^* h^* i^* g^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* f^* d^* h^* i^* g^* i^* d^* e^* h^* c^* d^* e^* h^* c^* d^* e^* h^* c^* d^* e^* h^* c^* d^* e^* h^* c^* d^* b^* i^* d^* l^* b^* i^* d^* l^* b^* i^* d^* z^* w26^* z^* l^* x^* f^* d^* o^* l^* x^* f^* d^* o^* l^* x^* f^* d^* o^* l^* x^* f^* d^* o^* l^* x^* f^* d^* o^* l^* x^* f^* d^* o^* l^* x^* f^* d^* l^* b^* i^* d^* l^* b^* i^* d^* l^* b^* i^* d^* o^* l^* x^* f^* d^* o^* l^* b^* i^* d^* g^* c^* l^* b^* i^* w26^* d^* g^* c^* l^* w30^*` | z0 → 8; z1 → 1; z2 → 1; z3 → 1; z4 → 1; z5 → 1; z6 → 1; z7 → 1; z8 → 1; z9 → 1; z10 → 1; z11 → 1; … | 445222 |
| 6 | 1 | L D→D | N0 f, M l | at M: `b^* i^* d^* l^* b^* i^* d^* l^* b^* i^* d^* z^* w26^* z^* l^* x^* f^* d^* o^* l^* x^* f^* d^* o^* l^* x^* f^* d^* o^* l^* x^* f^* d^* o^* l^* x^* f^* d^* o^* l^* x^* f^* d^* o^* l^* x^* f^* d^* l^* b^* i^* d^*` → `e^* h^* c^* d^* e^* h^* f^* d^* f^* d^* g^* h^* i^* d^* g^* h^* i^* d^* g^* h^* i^* d^* e^* h^* k^*` | x0 at N0 → x0 + 50; x1 at M → x1 − 1; z0 → 1; z1 → 2; z2 → 1; z3 → 3; z4 → 1; z5 → 2; z6 → 1; z7 → 1; z8 → 1; z9 → 3; … | 466420 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA` and `python3 tools/ruledraft/deepview.py 1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA`.
