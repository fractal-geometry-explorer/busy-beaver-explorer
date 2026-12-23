# Draft rule table: `1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F10. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A queue: the tape is a row of blocks of ones separated by 0 0 1 0 0; at each visit of the left end the first block is taken apart and paid out, every other block gains 6 ones, and new small blocks are made at the right end (69,068 checks, no exception), so blocks age through the queue like the words of a tag system.

**Why a rule table is or is not there yet.** At 10^9 steps the 2841 visits to the tape ends show 1446 different kinds of change (608 of them first seen in the second half); the 10 most common cover only 30%. A visit often changes the tape far from the end the head came from (98% of visits change a word in the far half; median 27 words changed, 90th percentile 108): the interior is rewritten all the time, as in a gas of moving defects, not only at the ends. The number of words on the tape keeps growing (1 → 94 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (rleaccel_rec, setting 6b) reached about 10^7 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 2843 of 2843 visits (from step 1). **Verdict: open-ended** (new kinds of change keep appearing). Kinds: 1446 in 2841 consecutive same-side pairs; top 5 cover 26%, top 10 30%, kinds seen 3 or more times 48%. Cells not in repeated words: 1.1%.

Words: `a = 10`, `b = 1`, `c = 10011`, `d = 10101`, `e = 001`, `f = 101`, `g = 111111100100`, `h = 11100100`, `i = 0`

Last tape (from the left): `0 b^240 e^2 b^222 e^2 b^212 e^2 b^214 e^2 b^198 e^2 b^204 e^2 b^186 e^2 b^180 e^2 b^188 e^2 b^174 e^2 b^176 e^2 b^162 e^2 b^164 e^2 b^150 e^2 b^152 e^2 b^144 e^2 b^152 e^2 b^144 e^2 b^144 e^2 b^114 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 299 | R D→D | F1 b | at N0: `∅` → `010 b^*` | x0 at F1 → x0 − 2; z0 → 2 | 67, 131, 163, … |
| 2 | 285 | R D→D | F1 b | at N1: `010` → `0 f^* 0` | x0 at F1 → x0 − 2; z0 → 2 | 115, 147, 179, … |
| 3 | 50 | L D→D | many M b, many N b | at M: `e^* b^*` → `∅` |  | 71101, 104729, 117595, … |
| 4 | 46 | L D→D | many M b, many N b | at M: `e^* b^* e^*` → `i^* 1 i^*` | z0 → 2; z1 → 3 | 55385, 93469, 95029, … |
| 5 | 45 | R D→D | F1 b, N1 d |  | x0 at F1 → x0 − 2; x1 at N1 → x1 + 1 | 1779, 1979, 1995, … |
| 6 | 34 | L D→D | many M b, many M e, many N b | at F3: `i^* b^* i^* b^*` → `∅` |  | 72913, 75505, 106605, … |
| 7 | 29 | R F→D | F1 b, N1 a, N0 b |  | x0 at F1 → x0 − 2; x1 at N1 → x1 + 2; x2 at N0 → x2 − 1 | 2413, 2533, 3245, … |
| 8 | 25 | L D→D | many M b, many M e, many N b |  |  | 69037, 98297, 98873, … |
| 9 | 21 | R F→D | F1 b | at N0: `0` → `010 b^*` | x0 at F1 → x0 − 2; z0 → 2 | 98, 498, 578, … |
| 10 | 20 | R C→F | F1 b | at N0: `01` → `0 b^* 0` | x0 at F1 → x0 − 2; z0 → 2 | 82, 482, 562, … |

**Phase level, side R.** 82 phase starts (a change of a kind not seen in the last four), 79 kinds of change between consecutive starts, top 10 cover 15%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 2 | R D→D | many F a, many F b, many M a, many N a, many N d |  |  | 164247, 761605 |
| 2 | 2 | R D→D | many F a, many F b, many M a | at N0: `∅` → `0 f^* 0 b^* 0 f^* 0 b^*` | z0 → 2; z1 → 2; z2 → 2; z3 → 2 | 1208702, 1582034 |
| 3 | 1 | R D→D | none | at F3: `b^* 0 b^* 0 a^* b^* 0 b^* 0 b^* 0 b^*` → `a^* b^* 0 b^* 0 a^* b^* 0 b^* 0 a^* b^* 0 b^* 0 f^*` | z0 → 7; z1 → 2; z2 → 2; z3 → 6; z4 → 2; z5 → 2; z6 → 6; z7 → 2; z8 → 2; z9 → 3 | 19615 |
| 4 | 1 | R D→D | F1 b, F3 a, M a, M a | at N6: `f^*` → `a^* b^* 0 b^* 0 a^* b^* 0 b^* 0 b^* 0 b^*` | x0 at F1 → x0 + 10; x1 at F3 → x1 + 8; x2 at M → x2 + 7; x3 at M → x3 + 6; z0 → 13; z1 → 2; z2 → 2; z3 → 5; z4 → 2; z5 → 2; z6 → 2; z7 → 2 | 128850 |
| 5 | 1 | R D→D | F1 b, F3 a, M a, M a, M a, M a | at M: `b^* 0 b^* 0 b^* 0 f^* 0 b^* 010` → `f^* 0 b^* 0 f^* 0 b^* 0 f^* 0 b^* 0 f^* 0` | x0 at F1 → x0 − 6; x1 at F3 → x1 + 2; x2 at M → x2 + 2; x3 at M → x3 + 1; x4 at M → x4 + 1; x5 at M → x5 + 9; z0 → 2; z1 → 2; z2 → 2; z3 → 2; z4 → 2; z5 → 2; … | 62589 |
| 6 | 1 | R D→D | F1 b, F3 a, M a, M a, M a, M a | at M: `f^* 0 b^* 0 f^* 0 b^* 0 f^* 0 b^* 0 f^* 0` → `b^* 0 a^* b^* 0 b^* 0 a^* b^* 0 b^* 0 f^* 0 a^* b^* 0 b^* 0 b^* 0 b^* 0 f^* 0 b^* 010` | x0 at F1 → x0 − 8; x1 at F3 → x1 + 5; x2 at M → x2 + 6; x3 at M → x3 + 2; x4 at M → x4 + 1; x5 at M → x5 − 2; z0 → 2; z1 → 9; z2 → 2; z3 → 2; z4 → 12; z5 → 2; … | 511573 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `6b` (block size and back symbol chosen by its probe), 863301 macro steps, about 10^7 machine steps, ended by budget. Each token is a run of one 6-cell block. 198 end visits (10^6 to 10^7 steps); 195 kinds of change, top 10 cover 6%.

Blocks: `a = 111111`, `b = 111110`, `c = 010011`, `d = 100100`, `e = 111001`, `f = 001111`, `g = 001001`, `h = 110011`, `i = 100111`, `j = 001110`, `k = 011100`, `l = 110000`, `m = 110010`, `n = 011111`, `o = 111100`, `p = 010010`, `q = 010001`, `r = 111000`, `s = 011101`, `t = 010101`, `u = 101101`, `v = 011011`, `w = 010110`, `x = 110101`, `y = 110110`, `z = 101011`

Last tape: `a^20 m^1 n^1 a^16 o^1 i^1 a^16 o^1 i^1 a^16 o^1 i^1 a^17 g^1 a^17 m^1 n^1 a^12 m^1 n^1 a^9 o^1 i^1 a^9 o^1 i^1 a^9 o^1 i^1 a^9 o^1 i^1 a^8 o^1 i^1 a^6 g^1 a^6 g^1 a^4 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 2 | R F→F | none | at F2: `w29^* t^* u^* t^* v^* t^* v^* t^* w^* x^* t^* w^* x^* t^* u^* t^* u^* t^* v^* t^* v^* t^* w^* x^* t^* v^* t^* u^* t^* u^* t^* v^* t^* v^* t^* w^* x^* t^* w^* x^* t^* u^* t^* u^* t^*` → `t^* v^* t^* w^* x^* t^* w^* x^* t^* u^* t^* u^* t^* v^* t^* v^* t^* w^* x^* t^* w^* x^* t^* u^* t^* w^* x^* t^* v^* t^* v^* t^* w^* x^* t^* w^* x^* t^* u^* t^* u^* t^* v^* t^* v^* t^* w^* u^*` | z0 → 17; z1 → 1; z2 → 19; z3 → 1; z4 → 1; z5 → 15; z6 → 1; z7 → 1; z8 → 14; z9 → 1; z10 → 12; z11 → 1; … | 9334, 9526 |
| 2 | 1 | L E→D | N0 a | at N1: `b^* c^* a^* b^* c^* a^* b^* c^* a^* d^* a^* d^* a^* e^* f^* a^* b^* c^* a^* b^* c^* b^* c^* d^*` → `m^* n^* a^* m^* n^* a^* o^* i^* a^* o^* i^* a^* g^* a^* m^* n^* a^* m^* n^* a^* m^* n^* o^* i^* o^* i^*` | x0 at N0 → x0 + 2; z0 → 1; z1 → 1; z2 → 9; z3 → 1; z4 → 1; z5 → 7; z6 → 1; z7 → 1; z8 → 5; z9 → 1; z10 → 1; … | 32046 |
| 3 | 1 | L D→E | N0 a | at N1: `m^* n^* a^* m^* n^* a^* o^* i^* a^* o^* i^* a^* g^* a^* m^* n^* a^* m^* n^* a^* m^* n^* o^* i^* o^* i^* a^* e^* g^* f^* h^* i^* j^* k^* e^*` → `b^* c^* a^* b^* c^* a^* b^* c^* a^* d^* a^* d^* a^* e^* f^* a^* e^* f^* a^* b^* c^* a^* b^* c^* d^* a^* e^* g^* f^* b^* p^* q^*` | x0 at N0 → x0 − 2; z0 → 1; z1 → 1; z2 → 10; z3 → 1; z4 → 1; z5 → 6; z6 → 1; z7 → 1; z8 → 6; z9 → 1; z10 → 6; … | 187074 |
| 4 | 1 | L E→D | N0 a | at N1: `b^* c^* a^* b^* c^* a^* b^* c^* a^* d^* a^* d^* a^* e^* f^* a^* e^* f^* a^* b^* c^* a^* b^* c^* d^*` → `m^* n^* a^* m^* n^* a^* o^* i^* a^* o^* i^* a^* g^* a^* g^* a^* m^* n^* a^* m^* n^* o^* i^* o^* i^*` | x0 at N0 → x0 + 3; z0 → 1; z1 → 1; z2 → 7; z3 → 1; z4 → 1; z5 → 6; z6 → 1; z7 → 1; z8 → 6; z9 → 1; z10 → 1; … | 32382 |
| 5 | 1 | L D→E | N0 a | at N1: `m^* n^* a^* m^* n^* a^* o^* i^* a^* o^* i^* a^* g^* a^* g^* a^* m^* n^* a^* m^* n^* o^* i^* o^* i^* a^* e^* g^* f^* b^* p^* q^* h^* i^* j^* k^* e^* l^*` → `e^* f^* a^* b^* c^* a^* b^* c^* a^* d^* a^* d^* a^* e^* f^* a^* e^* f^* a^* b^* c^* a^* b^* c^* a^* d^* a^* d^* a^* e^* g^* f^* b^* p^* c^* a^* d^* a^* r^*` | x0 at N0 → x0 − 2; z0 → 1; z1 → 1; z2 → 10; z3 → 1; z4 → 1; z5 → 9; z6 → 1; z7 → 1; z8 → 6; z9 → 1; z10 → 6; … | 191210 |
| 6 | 1 | L E→D | N0 a | at N1: `e^* f^* a^* b^* c^* a^* b^* c^* a^* d^* a^* d^* a^* e^* f^* a^* e^* f^* a^* b^* c^* a^* b^* c^* a^* d^* a^* d^* a^* e^*` → `o^* i^* a^* o^* i^* a^* g^* a^* g^* a^* m^* n^* a^* m^* n^* a^* o^* i^* a^* o^* i^* a^* g^* a^* g^* a^* m^*` | x0 at N0 → x0 + 2; z0 → 1; z1 → 1; z2 → 10; z3 → 1; z4 → 1; z5 → 7; z6 → 1; z7 → 7; z8 → 1; z9 → 7; z10 → 1; … | 37044 |
| 7 | 1 | L D→E | N0 a | at N1: `o^* i^* a^* o^* i^* a^* g^* a^* g^* a^* m^* n^* a^* m^* n^* a^* o^* i^* a^* o^* i^* a^* g^* a^* g^* a^* m^* g^* f^* b^* p^* c^* a^* d^* a^* r^*` → `e^* f^* a^* b^* c^* a^* b^* c^* a^* d^* a^* d^* a^* e^* f^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* b^* c^* a^* d^* a^* e^* h^* i^*` | x0 at N0 → x0 − 2; z0 → 1; z1 → 1; z2 → 7; z3 → 1; z4 → 1; z5 → 7; z6 → 1; z7 → 1; z8 → 8; z9 → 1; z10 → 7; … | 205730 |
| 8 | 1 | L E→D | N0 a | at N1: `e^* f^* a^* b^* c^* a^* b^* c^* a^* d^* a^* d^* a^* e^* f^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* a^* b^* c^* b^* c^*` → `o^* i^* a^* o^* i^* a^* g^* a^* g^* a^* m^* n^* a^* o^* i^* a^* o^* i^* a^* o^* i^* a^* o^* i^* a^* o^* i^* a^* o^* w26^*` | x0 at N0 → x0 − 1; z0 → 1; z1 → 1; z2 → 8; z3 → 1; z4 → 1; z5 → 9; z6 → 1; z7 → 8; z8 → 1; z9 → 8; z10 → 1; … | 37084 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC` and `python3 tools/ruledraft/deepview.py 1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC`.
