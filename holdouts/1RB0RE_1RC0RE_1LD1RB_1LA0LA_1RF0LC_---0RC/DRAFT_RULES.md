# Draft rule table: `1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F11. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** The tape is a string of short blocks of 1s whose lengths are digits, written one way (1, 1^2, 1^3) when the head is at the left end and another way (1^3, 1^7, 1^12, ...) when it is at the right end; the head keeps returning to the growing left end. Accelerated run: no halt in 2.83e9 steps.

**Why a rule table is or is not there yet.** At 10^9 steps the 361 visits to the tape ends show 289 different kinds of change (135 of them first seen in the second half); the 10 most common cover only 18%. Changes stay near the ends (only 0% of visits reach the far half; median 25 words changed). The accelerated run (rleaccel_rec, setting 6b) reached about 10^7 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 362 of 169575 visits (from step 880157361). **Verdict: open-ended** (new kinds of change keep appearing). Kinds: 289 in 361 consecutive same-side pairs; top 5 cover 14%, top 10 18%, kinds seen 3 or more times 18%. Cells not in repeated words: 18.2%.

Words: `a = 101`, `b = 1011010101`, `c = 1011010`, `d = 10`, `e = 10110110110`, `f = 10110110`, `g = 1`, `h = 10110`, `i = 101010110`

Last tape (from the left): `g^2 0 d^3 g^2 0 g^2 0 g^2 0 d^2 g^2 0 g^2 0 g^2 0 g^2 0 g^2 0 d^2 g^2 0 g^2 0 d^2 g^2 0 d^2 g^2 0 g^2 0 d^2 g^2 0 g^2 0 g^2 0 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 17 | L D→A | N0 g | at N2: `d^* g^* 0 g^* 0 g^* 0 d^*` → `g^* 0 g^* 0 g^* 0 d^* g^* 0 g^* 0` | x0 at N0 → x0 + 1; z0 → 2; z1 → 2; z2 → 2; z3 → 2; z4 → 2; z5 → 2 | 107 |
| 2 | 12 | L A→D | N0 g, N2 d | at N5: `d^*` → `g^* 0 g^* 0` | x0 at N0 → x0 − 1; x1 at N2 → x1 + 1; z0 → 2; z1 → 2 | 71 |
| 3 | 9 | L A→A | none | at N0: `d^* g^* 0 g^* 0 d^*` → `g^* 0 d^* g^* 0 g^* 0` | z0 → 3; z1 → 4; z2 → 2; z3 → 2 | 108 |
| 4 | 8 | L A→D | N0 g, N2 d | at M: `∅` → `g^* 0 g^* 0` | x0 at N0 → x0 − 1; x1 at N2 → x1 − 1; z0 → 2; z1 → 2 | 135 |
| 5 | 5 | L D→A | none | at N0: `g^* 0 d^* g^* 0 d^*` → `d^* g^* 0 g^* 0 g^* 0 g^* 0 g^* 0` | z0 → 3; z1 → 2; z2 → 2; z3 → 2; z4 → 2; z5 → 2 | 81 |
| 6 | 4 | L A→A | none | at N2: `g^* 0 g^* 0 d^* g^* 0 g^* 0 d^* g^* 0 d^*` → `d^* g^* 0 d^* g^* 0 g^* 0 d^* g^* 0 g^* 0 g^* 0` | z0 → 2; z1 → 2; z2 → 2; z3 → 2; z4 → 2; z5 → 2; z6 → 2; z7 → 2; z8 → 2 | 159 |
| 7 | 3 | L D→A | none | at N0: `g^* 0 a^* 0 a^* g^* 0 g^* 0 g^* 0 d^*` → `d^* g^* 0 d^* g^* 0 g^* 0 d^* g^* 0 g^* 0` | z0 → 3; z1 → 2; z2 → 2; z3 → 2; z4 → 2; z5 → 4; z6 → 2; z7 → 2 | 177 |
| 8 | 3 | L A→D | N0 g, N2 d, M g, M g | at M: `∅` → `g^* 0 g^* 0` | x0 at N0 → x0 − 1; x1 at N2 → x1 − 1; x2 at M → x2 − 1; x3 at M → x3 + 1; z0 → 2; z1 → 2 | 135 |
| 9 | 3 | L A→D | none | at N0: `d^* g^* 0 d^* g^* 0 d^*` → `g^* 0 d^* g^* 0 g^* 0 g^* 0` | z0 → 2; z1 → 5; z2 → 2; z3 → 2; z4 → 2 | 88 |
| 10 | 2 | L D→D | M g | at N2: `d^* g^* 0 a^* 0 a^* 0 a^*` → `a^* g^* 0 g^* 0 g^* 0 d^* g^* 0 d^* g^* 0 g^* 0 g^* 0 g^* 0` | x0 at M → x0 + 1; z0 → 4; z1 → 2; z2 → 2; z3 → 2; z4 → 2; z5 → 2; z6 → 2; z7 → 2; z8 → 2; z9 → 2; z10 → 2 | 63 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `6b` (block size and back symbol chosen by its probe), 553910 macro steps, about 10^7 machine steps, ended by budget. Each token is a run of one 6-cell block. 579 end visits (10^6 to 10^7 steps); 351 kinds of change, top 10 cover 41%.

Blocks: `a = 011111`, `b = 110101`, `c = 111111`, `d = 010111`, `e = 111101`, `f = 010101`, `g = 110111`, `h = 111011`, `i = 101011`, `j = 111110`, `k = 101110`, `l = 101111`, `m = 011101`, `n = 101010`, `o = 111010`, `p = 101101`, `q = 010110`, `r = 011011`, `s = 110110`, `t = 011010`, `u = 100000`, `v = 010010`, `w = 000111`, `x = 010011`, `y = 101000`, `z = 001111`

Last tape: `w26^1 l^1 e^1 m^2 a^1 d^1 e^1 c^1 j^1 n^1 o^1 h^1 c^1 b^2 e^1 a^1 b^4 d^3 e^1 m^2 f^1 b^1 g^1 c^1 i^5 j^1 k^2 l^1 o^2 c^1 i^3 o^3 c^1 i^2 j^1 n^1 c^1 e^1 c^1 h^1 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 57 | R B→B | none | at N3: `a^* c^*` → `c^* i^*` | z0 → 1; z1 → 2 | 148 |
| 2 | 56 | R C→C | N3 d | at N2: `c^*` → `a^* o^*` | x0 at N3 → x0 − 1; z0 → 1; z1 → 2 | 148 |
| 3 | 56 | R C→C | N2 c | at N1: `a^*` → `l^*` | x0 at N2 → x0 + 1; z0 → 1 | 78 |
| 4 | 56 | R C→C | N3 b, N1 l | at N2: `c^*` → `g^* j^* k^*` | x0 at N3 → x0 − 1; x1 at N1 → x1 + 1; z0 → 1; z1 → 1; z2 → 1 | 148 |
| 5 | 4 | L D→A | N3 r | at N0: `n^*` → `v^*` | x0 at N3 → x0 + 2; z0 → 1 | 248 |
| 6 | 2 | L A→A | N6 r | at N0: `f^* p^* q^* p^* n^* b^*` → `x^* t^* p^* q^* g^*` | x0 at N6 → x0 + 4; z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 1 | 704 |
| 7 | 2 | L A→A | none | at N0: `f^* p^* q^* b^* p^* n^*` → `v^* i^* f^* p^* q^* s^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 1; z5 → 2 | 330 |
| 8 | 1 | R B→C | M c | at M: `a^* o^* c^* i^* l^* c^* b^* c^* f^* m^* a^* g^* c^* o^* h^* c^* e^* m^* c^* j^* k^* l^* o^* h^* c^* e^* a^* b^* c^* d^* a^* c^* i^* l^* c^* b^* c^* d^* a^* c^* i^* l^* c^* b^* g^* c^* o^* h^* c^* e^* m^* c^* j^* l^* o^* h^* c^* e^* a^* b^* g^* c^* o^* c^* i^* l^* c^* b^* g^* c^* o^* h^* c^* e^* m^* a^* b^* g^* c^* o^* c^* i^* l^* c^* b^* g^* c^* o^* h^* c^* e^* m^* c^* j^* k^* c^* d^* a^* c^* i^* j^* k^* c^* d^* a^* c^* i^* l^* c^* b^* g^* c^* o^* h^* c^* e^* m^* c^* j^* k^* c^* d^* a^* c^* i^* j^* l^* o^* h^* c^* e^* m^* c^* j^* k^* c^* d^* a^* c^* i^* l^* c^* b^* g^* c^* o^* h^* c^* e^* m^* c^* j^* k^* c^* d^* e^* m^* c^* j^* k^* c^* d^* a^* c^* i^* l^* c^* b^* g^* c^* o^* h^* c^* e^* m^* c^* j^* k^* c^* d^* a^* c^* i^* j^* k^* c^* d^* a^* c^* i^* l^* c^* b^* g^* c^* o^* c^* i^* l^* c^* b^* g^* c^* o^* c^* i^* l^* c^* b^* g^* c^* o^* h^* c^* e^* m^* c^* i^* h^* c^*` → `i^* j^* k^* l^* o^* h^* c^* d^* e^* c^* j^* k^* c^* d^* a^* c^* i^* j^* k^* c^* d^* e^* a^* b^* g^* c^* o^* h^* c^* e^* a^* b^* g^* c^* o^* h^* c^* e^* m^* c^* j^* k^* c^* d^* a^* c^* i^* j^* k^* c^* d^* e^* m^* c^* j^* k^* l^* o^* h^* c^* e^* m^* c^* j^* k^* c^* d^* e^* m^* c^* j^* k^* l^* o^* h^* c^* e^* m^* c^* j^* k^* c^* d^* a^* c^* i^* l^* c^* b^* g^* c^* o^* c^* i^* l^* c^* b^* g^* c^* o^* h^* c^* e^* m^* c^* j^* k^* c^* d^* a^* c^* i^* l^* c^* b^* g^* c^* o^* c^* i^* j^* k^* c^* d^* a^* c^* i^* l^* c^* b^* g^* c^* o^* h^* c^* e^* m^* c^* j^* k^* c^* d^* a^* c^* i^* l^* c^* b^* c^* d^* a^* c^* i^* l^* c^* b^* g^* c^* o^* h^* c^* e^* m^* c^* j^* k^* c^* d^* a^* c^* i^* l^* c^* b^* g^* c^* o^* c^* i^* l^* c^* b^* g^* c^* o^* h^* c^* e^* m^* c^* j^* k^* l^* o^* h^* c^* e^* m^* c^* j^* k^* l^* o^* h^* c^* e^* m^* c^* j^* k^* c^* d^* c^* j^* l^*` | x0 at M → x0 + 1; z0 → 2; z1 → 1; z2 → 1; z3 → 1; z4 → 2; z5 → 1; z6 → 1; z7 → 4; z8 → 1; z9 → 1; z10 → 1; … | 29722 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC` and `python3 tools/ruledraft/deepview.py 1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC`.
