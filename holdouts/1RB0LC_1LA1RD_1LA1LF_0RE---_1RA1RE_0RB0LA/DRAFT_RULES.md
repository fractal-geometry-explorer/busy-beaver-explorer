# Draft rule table: `1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F01. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** Queue of runs of 01: tokens (01)^k 0 with k = 2 mod 3, which every round trip of the head carries along unchanged (Lean, for any list of tokens); the two ends eat or append (01)^5 0 tokens, and one steady cycle of the ends is proved in Lean (halting reduced to the configuration where that regime ends, step 215,402); irregular events at the ends rewrite the front. No halt in 1.72e10 steps.

**Why a rule table is or is not there yet.** At 10^9 steps the 6806 visits to the tape ends show 2871 different kinds of change (1466 of them first seen in the second half); the 10 most common cover only 54%. A visit often changes the tape far from the end the head came from (36% of visits change a word in the far half; median 5 words changed, 90th percentile 7377): the interior is rewritten all the time, as in a gas of moving defects, not only at the ends. The accelerated run (rleaccel_rec, setting 6b) reached about 10^6 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 6808 of 35519 visits (from step 184455860). **Verdict: open-ended** (new kinds of change keep appearing). Kinds: 2871 in 6806 consecutive same-side pairs; top 5 cover 49%, top 10 54%, kinds seen 3 or more times 58%. Cells not in repeated words: 6.6%.

Words: `a = 01010101010`, `b = 10101010111`, `c = 10`, `d = 1`, `e = 01010`, `f = 100101`, `g = 111011`, `h = 10111`, `i = 0101010010`, `j = 1110`

Last tape (from the left): `0 b^7 10 d^4 0 c^3 d^4 0 d^4 0 c^3 d^4 0 d^4 0 c^3 d^4 0 c^6 d^4 0 c^3 d^4 0 c^3 d^4 0 c^3 d^4 0 c^3 d^4 0 c^3 d^4 0 c^3 d^4 0 c^3 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1308 | R A→E | N0 d | at N0: `∅` → `0` | x0 at N0 → x0 − 1 | 12 |
| 2 | 1267 | R E→A | none | at N1: `d^* 01` → `c^* d^*` | z0 → 3; z1 → 3 | 31 |
| 3 | 318 | L F→C | N4 e | at N0: `d^* 0 d^* 0` → `c^*` | x0 at N4 → x0 + 1; z0 → 2 | 17 |
| 4 | 277 | L C→F | N1 c, N2 a | at N0: `00` → `d^* 0 d^* 0 e^*` | x0 at N1 → x0 − 1; x1 at N2 → x1 − 1; z0 → 2; z1 → 2; z2 → 2 | 13 |
| 5 | 153 | L C→F | N1 c | at N0: `∅` → `d^* 0 d^*` | x0 at N1 → x0 − 2; z0 → 2; z1 → 2 | 13 |
| 6 | 118 | L F→C | N4 c | at N0: `d^* 0 d^* 00` → `c^* e^*` | x0 at N4 → x0 − 2; z0 → 2; z1 → 2 | 17 |
| 7 | 62 | L C→F | N2 c | at N0: `c^* a^*` → `010 d^* 0 e^* c^* 0` | x0 at N2 → x0 + 5; z0 → 2; z1 → 2; z2 → 3 | 13 |
| 8 | 52 | R D→A | none | at N0: `0` → `010 d^*` | z0 → 4 | 26 |
| 9 | 44 | R E→E | none | at N4: `d^* 0 c^* d^* 0` → `c^* d^* 01` | z0 → 6; z1 → 3 | 56 |
| 10 | 40 | R E→A | none | at N1: `d^* 010` → `c^* d^*` | z0 → 3; z1 → 3 | 30 |

**Phase level, side R.** 1219 phase starts (a change of a kind not seen in the last four), 1198 kinds of change between consecutive starts, top 10 cover 2%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 8 | R E→E | none | at M: `d^* 0 d^* 0 d^* 0` → `c^* d^* 0 d^* 0 c^*` | z0 → 3; z1 → 3; z2 → 4; z3 → 3 | 383, 479, 527, … |
| 2 | 6 | R E→E | M d | at M: `d^* 0 d^* 0 d^* 0 d^* 0 c^* d^* 0 d^* 0 d^* 0 c^*` → `c^* d^* 0 d^* 0 c^* d^* 0 d^* 0 c^* d^* 0 d^* 0` | x0 at M → x0 + 1; z0 → 3; z1 → 3; z2 → 4; z3 → ? (3..6); z4 → 4; z5 → 4; z6 → 6; z7 → 4; z8 → 4 | 609, 1031, 3009, … |
| 3 | 5 | R E→E | none | at M: `d^* 0 d^* 0 d^* 0 d^* 0 c^* d^* 0 d^* 0 c^* d^* 0 d^* 0 d^* 0` → `c^* d^* 0 d^* 0 c^* d^* 0 d^* 0 c^* d^* 0 d^* 0 d^* 0 d^* 0 c^*` | z0 → 3; z1 → 3; z2 → 4; z3 → 6; z4 → 4; z5 → 4; z6 → 6; z7 → 4; z8 → 4; z9 → 4; z10 → 4; z11 → 3 | 739, 931, 3091, … |
| 4 | 2 | R E→E | none | at M: `d^* 0 d^* 0 d^* 0 c^* d^* 0 c^* d^* 0 c^* d^* 0 c^* d^* 0 d^* 0 d^* 0 d^* 0 c^* d^* 0 d^* 0 c^* d^* 0 d^* 0 d^* 0` → `c^* d^* 0 c^* d^* 0 c^* d^* 0 c^* d^* 0 c^* d^* 0 d^* 0 d^* 0 d^* 0 c^* d^* 0 d^* 0 c^* d^* 0 d^* 0 d^* 0 d^* 0 c^*` | z0 → 3; z1 → 3; z2 → 3; z3 → 4; z4 → 3; z5 → 4; z6 → 3; z7 → 4; z8 → 3; z9 → 4; z10 → 4; z11 → 4 | 999, 3447 |
| 5 | 2 | R E→E | none | at M: `d^* 0 d^* 0 d^* 0 d^* 0` → `c^* d^* 0 d^* 0 d^* 0 c^*` | z0 → 3; z1 → 3; z2 → 4; z3 → 4; z4 → 3 | 585, 2985 |
| 6 | 2 | R E→E | M d | at M: `d^* 0 d^* 0 d^* 0 d^* 0 c^* d^* 0 c^* d^* 0 d^* 0 d^* 0 c^* d^* 0 d^* 0 c^* d^* 0 d^* 0 d^* 0 c^*` → `c^* d^* 0 d^* 0 c^* d^* 0 c^* d^* 0 c^* d^* 0 c^* d^* 0 d^* 0 d^* 0 c^* d^* 0 d^* 0 c^* d^* 0 d^* 0` | x0 at M → x0 + 1; z0 → 3; z1 → 3; z2 → 4; z3 → 3; z4 → 4; z5 → 3; z6 → 4; z7 → 3; z8 → 4; z9 → 3; z10 → 4; … | 767, 3167 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `6b` (block size and back symbol chosen by its probe), 614737 macro steps, about 10^6 machine steps, ended by budget. Each token is a run of one 6-cell block. 498 end visits (10^6 to 10^6 steps); 491 kinds of change, top 10 cover 3%.

Blocks: `a = 000001`, `b = 010101`, `c = 011110`, `d = 101010`, `e = 111101`, `f = 111010`, `g = 101011`, `h = 110101`, `i = 010111`, `j = 101111`, `k = 111110`, `l = 111011`, `m = 011111`, `n = 110111`, `o = 101110`, `p = 101001`, `q = 010010`, `r = 100101`, `s = 001010`, `t = 010100`, `u = 001011`, `v = 010110`, `w = 101100`, `x = 110010`, `y = 011001`, `z = 001001`

Last tape: `a^1 m^4 c^1 d^3 e^1 f^1 d^1 g^1 n^1 d^4 o^1 d^4 f^1 d^2 g^1 j^3 b^2 c^1 e^1 b^1 l^1 h^1 b^1 i^1 b^2 w32^1 b^2 h^1 b^1 i^1 b^1 w32^1 e^1 f^1 g^1 n^1 d^2 j^1 c^1 d^2 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 3 | L F→F | none | at N0: `d^*` → `w^*` | z0 → 2 | 38 |
| 2 | 2 | R A→B | none | at N6: `m^* c^* e^* f^* g^* h^* i^*` → `b^* w32^* f^* g^* h^* i^* d^* j^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 1; z5 → 1; z6 → 1; z7 → 1 | 192 |
| 3 | 2 | R A→B | N1 e | at N0: `l^*` → `b^* n^*` | x0 at N1 → x0 − 1; z0 → 2; z1 → 1 | 100 |
| 4 | 2 | L F→F | N0 w, N1 d |  | x0 at N0 → x0 + 1; x1 at N1 → x1 − 1 | 40, 54 |
| 5 | 1 | R B→A | M e, M b | at M: `f^* g^* n^* j^* c^* d^* e^* f^* d^* g^* n^* d^* j^* c^* k^* d^* e^* b^* f^* g^* h^* i^* d^* j^* b^* c^* d^* e^* b^* f^* g^* h^* i^* d^* j^* b^* c^* d^* e^* b^* f^* g^* h^* i^* d^* j^* b^* c^* d^* e^* b^* f^* g^* h^* i^* d^* j^* b^* c^* d^* e^* b^* l^* n^*` → `n^* j^* c^* d^* e^* f^* d^* g^* n^* d^* j^* c^* d^* e^* l^* f^* g^* h^* i^* d^* j^* b^* c^* d^* e^* b^* f^* g^* h^* i^* d^* j^* b^* c^* d^* e^* b^* f^* g^* h^* i^* d^* j^* b^* c^* d^* e^* b^* f^* g^* h^* i^* d^* j^* b^* c^* d^* e^* b^* f^* g^* h^* i^*` | x0 at M → x0 − 2; x1 at M → x1 + 2; z0 → 2; z1 → 1; z2 → 1; z3 → 1; z4 → 1; z5 → 1; z6 → 1; z7 → 1; z8 → 1; z9 → 2; … | 1942 |
| 6 | 1 | R A→B | none | at M: `n^* j^* c^* d^* e^* f^* d^* g^* n^* d^* j^* c^* d^* e^* l^* f^* g^* h^* i^* d^* j^* b^* c^* d^* e^* b^* f^* g^* h^* i^* d^* j^* b^* c^* d^* e^* b^* f^* g^* h^* i^* d^* j^* b^* c^* d^* e^* b^* f^* g^* h^* i^* d^* j^* b^* c^* d^* e^* b^* f^* g^* h^* i^*` → `h^* i^* c^* d^* e^* f^* d^* g^* n^* d^* j^* c^* d^* e^* f^* d^* g^* n^* j^* d^* j^* b^* c^* d^* e^* b^* f^* g^* h^* i^* d^* j^* b^* c^* d^* e^* b^* f^* g^* h^* i^* d^* j^* b^* c^* d^* e^* b^* f^* g^* h^* i^* d^* j^* b^* c^* d^* e^* b^* f^* g^* h^* i^* d^* j^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 1; z5 → 1; z6 → 1; z7 → 1; z8 → 1; z9 → 2; z10 → 1; z11 → 1; … | 1762 |
| 7 | 1 | R B→E | none | at M: `k^* e^* l^* h^* i^* c^* e^* b^* h^* i^* c^* d^* e^* f^* d^* g^* n^* d^* j^* c^* d^* e^* f^* d^* g^* n^* j^* d^* j^* b^* c^* d^* e^* b^* f^* g^* h^* i^* d^* j^* b^* c^* d^* e^* b^* f^* g^* h^* i^* d^* j^* b^* c^* d^* e^* b^* f^* g^* h^* i^* d^* j^* b^* c^* d^* e^* b^* f^* g^* h^* i^* d^* j^*` → `d^* l^* h^* i^* d^* o^* l^* d^* o^* f^* g^* n^* d^* j^* c^* d^* e^* f^* d^* g^* n^* d^* j^* c^* d^* e^* l^* f^* g^* h^* i^* d^* j^* b^* c^* d^* e^* b^* f^* g^* h^* i^* d^* j^* b^* c^* d^* e^* b^* f^* g^* h^* i^* d^* j^* b^* c^* d^* e^* b^* f^* g^* h^* i^* d^* j^* b^* c^* e^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 5; z5 → 1; z6 → 1; z7 → 3; z8 → 1; z9 → 1; z10 → 1; z11 → 1; … | 4698 |
| 8 | 1 | L F→C | none | at N0: `p^* q^* r^* b^* s^* d^* b^* t^* d^* p^* b^* q^* d^* r^* b^* s^* d^* b^* t^* d^* p^* b^* q^* d^* r^* b^* s^* d^* b^* t^* d^* p^* b^* q^* d^* r^* b^* s^* d^* b^* t^* d^* p^* b^* q^* d^* r^* b^* s^* d^* b^* t^* d^* p^* b^* q^* d^* r^* b^* s^* d^* b^* t^* d^* p^* b^* q^* d^* r^* b^* s^* d^* b^* t^* d^* p^* b^* q^* d^* r^* b^* s^* d^* b^* t^* d^* p^* b^* q^* d^* r^* b^* s^* d^* b^* t^* d^* p^* b^* q^* d^* r^* b^* u^* s^* d^* t^* d^* p^* q^* d^* r^* s^* d^* v^* t^* d^* p^* b^* q^* d^* r^* b^* s^* d^* b^* t^* w^* d^* p^* q^* d^* r^* s^* d^* v^* t^* d^* p^* b^* q^* d^* r^* b^* u^* s^* d^* t^* d^* p^* q^* d^* r^* s^* d^* b^* t^* d^* p^* b^* q^* x^* d^* r^* s^* d^* b^* t^* d^* p^* y^* b^* q^* d^* r^* b^* s^* d^* b^* t^* w^* d^* p^* q^* d^* r^* s^* d^* v^* b^* t^* p^* b^* q^* d^* r^* b^* z^* b^* t^* w26^* r^* b^* s^* b^* t^* r^* q^* r^* b^* s^* b^* t^* w^* p^* b^* q^* d^* r^* b^* w27^* d^*` → `q^* r^* b^* s^* d^* b^* t^* d^* p^* b^* q^* d^* r^* b^* s^* d^* b^* t^* d^* p^* b^* q^* d^* r^* b^* s^* d^* b^* t^* d^* p^* b^* q^* d^* r^* b^* s^* d^* b^* t^* d^* p^* b^* q^* d^* r^* b^* s^* d^* b^* t^* d^* p^* b^* q^* d^* r^* b^* s^* d^* b^* t^* d^* p^* b^* q^* d^* r^* b^* s^* d^* b^* t^* d^* p^* b^* q^* d^* r^* b^* s^* d^* b^* t^* d^* p^* b^* q^* d^* r^* b^* s^* d^* b^* t^* d^* p^* b^* q^* d^* r^* b^* s^* d^* b^* t^* w^* d^* p^* q^* d^* r^* s^* d^* t^* d^* p^* y^* q^* d^* r^* b^* s^* d^* b^* t^* d^* p^* b^* q^* x^* d^* r^* s^* d^* t^* d^* p^* y^* q^* d^* r^* b^* s^* d^* b^* t^* w^* d^* p^* q^* d^* r^* s^* d^* v^* t^* d^* p^* b^* q^* d^* r^* b^* u^* s^* d^* b^* t^* d^* p^* b^* q^* d^* r^* s^* d^* b^* t^* d^* p^* b^* q^* x^* r^* s^* d^* b^* t^* d^* p^* y^* q^* d^* r^* b^* s^* b^* t^* w28^* b^* s^* b^* t^* p^* b^* q^* b^* s^* b^* t^* p^* b^* q^* x^* d^* r^* b^* s^* t^* w^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 1; z5 → 1; z6 → 1; z7 → 1; z8 → 1; z9 → 1; z10 → 1; z11 → 1; … | 6968 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA` and `python3 tools/ruledraft/deepview.py 1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA`.
