# Draft rule table: `1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F11. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** Two-sided bouncer on a tape of alternating 1 0 1 0 stretches broken by short defects (00, 11, 111); the defects move and multiply irregularly. Open. Accelerated run: no halt in 5.30e9 steps.

**Why a rule table is or is not there yet.** At 10^9 steps the 15710 visits to the tape ends show 2319 different kinds of change (1099 of them first seen in the second half); the 10 most common cover only 80%. Changes stay near the ends (only 2% of visits reach the far half; median 2 words changed). The number of words on the tape keeps growing (479 → 3744 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (rleaccel_rec, setting 6b) reached about 10^7 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 15712 of 22018 visits (from step 8598520). **Verdict: open-ended** (new kinds of change keep appearing). Kinds: 2319 in 15710 consecutive same-side pairs; top 5 cover 73%, top 10 80%, kinds seen 3 or more times 85%. Cells not in repeated words: 4.1%.

Words: `a = 01`, `b = 010`, `c = 0100100111`, `d = 1`, `e = 0100100101`, `f = 1010111110`, `g = 1011110101`, `h = 101111`, `i = 101`, `j = 0100101`

Last tape (from the left): `d^3 0 d^3 b^3 10 d^3 b^6 0 d^3 b^4 10 d^3 b^2 0 d^3 e^2 b^2 0 d^3 b^4 0 d^3 b^4 1 a^3 0 b^2 1 b^6 1 e^3 0 d^3 b^4 0 d^3 b^2 0 d^3 0 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 4302 | L B→B | none | at N0: `d^* 0` → `100100` |  | 10 |
| 2 | 2152 | L B→C | none | at N0: `100100 d^*` → `10 d^* b^*` | z0 → 3; z1 → 2 | 26 |
| 3 | 2151 | L B→C | N2 b | at N0: `100100` → `10` | x0 at N2 → x0 + 2 | 26 |
| 4 | 2151 | L C→B | none | at N0: `10 d^* b^* 10 d^*` → `d^* 0 d^* 0 d^* b^* 1` | z0 → 3; z1 → 3; z2 → 3; z3 → 5 | 138 |
| 5 | 655 | R B→B | N3 a, N2 d, N1 a |  | x0 at N3 → x0 + 1; x1 at N2 → x1 − 1; x2 at N1 → x2 + 1 | 15799, 16065, 16255, … |
| 6 | 365 | R B→B | N2 d, N1 a | at N3: `0` → `a^*` | x0 at N2 → x0 − 2; x1 at N1 → x1 + 1; z0 → 2 | 16027, 16217, 16369, … |
| 7 | 269 | L C→B | none | at N0: `10 d^* b^* 0 d^* b^* 1 b^* 0 d^* b^* 10 d^* c^* 0 d^* b^* 1 b^* 0 d^* b^* 1 a^* 0 b^* 1 b^* 10 d^* b^* 1 b^* 10 d^*` → `d^* 0 d^* b^* 10 d^* b^* 0 d^* b^* 10 d^* b^* 0 d^* b^* 1 c^* 0 d^* b^* 1 a^* 0 b^* 1 b^* 1 b^* 1 a^* 0 b^* 0 d^* b^* 1` | z0 → 3; z1 → 3; z2 → 3; z3 → 3; z4 → 6; z5 → 3; z6 → 4; z7 → 3; z8 → 2; z9 → 3; z10 → 3; z11 → 2; … | 2708 |
| 8 | 269 | L C→B | none | at N0: `10 d^* b^* 0 d^* b^* 1 b^* 0 d^* b^* 10 d^* b^* 0 d^* b^* 1 c^* 0 d^* b^* 1 a^* 0 b^* 1 b^* 1 b^* 10 d^* b^* 10 d^* b^* 0 d^* b^* 10 d^*` → `d^* 0 d^* b^* 10 d^* b^* 0 d^* b^* 10 d^* c^* b^* 1 c^* b^* 1 a^* 0 b^* 0 d^* b^* 0 d^* b^* 0 d^* b^* 1 b^* 10 d^* b^* 10 d^* b^* 1` | z0 → 3; z1 → 3; z2 → 3; z3 → 3; z4 → 6; z5 → 3; z6 → 4; z7 → 3; z8 → 2; z9 → 3; z10 → 2; z11 → 2; … | 3760 |
| 9 | 150 | L C→B | none | at N0: `10 d^* b^* 0 d^* b^* 1 b^* 0 d^* b^* 10 d^* c^* 0 d^* b^* 1 b^* 0 d^* b^* 1 a^* 0 b^* 1 b^* 10 d^* b^* 0 d^* b^* 0 d^* b^* 0 d^* e^* b^* 0 d^* e^* b^* 0 d^* b^* 0 d^* 0 d^* b^* 1 b^* 1 b^* 0 d^* b^* 10 d^*` → `d^* 0 d^* b^* 10 d^* b^* 0 d^* b^* 10 d^* b^* 0 d^* b^* 1 c^* 0 d^* b^* 1 a^* 0 b^* 1 b^* 1 b^* 10 d^* b^* 10 d^* b^* 0 d^* b^* 10 d^* b^* 1 b^* 0 d^* b^* 0 d^* b^* 1 b^* 0 d^* 0 d^* b^* 1 b^* 10 d^* b^* 1` | z0 → 3; z1 → 3; z2 → 3; z3 → 3; z4 → 6; z5 → 3; z6 → 4; z7 → 3; z8 → 2; z9 → 3; z10 → 3; z11 → 2; … | 4106 |
| 10 | 149 | L C→B | none | at N0: `10 d^* b^* 0 d^* b^* 1 b^* 0 d^* b^* 10 d^* b^* 0 d^* e^* b^* 0 d^* b^* 0 d^* b^* 1 a^* 0 b^* 1 b^* 1 e^* 0 d^* b^* 0 d^* b^* 0 d^* 0 d^* b^* 0 d^* b^* 1 c^* b^* 1 b^* 0 d^* b^* 1 a^* 0 b^* 10 d^*` → `d^* 0 d^* b^* 10 d^* b^* 0 d^* b^* 10 d^* c^* 0 d^* b^* 1 b^* 0 d^* b^* 1 a^* 0 b^* 1 b^* 10 d^* b^* 1 b^* 10 d^* b^* 0 d^* b^* 1 b^* 0 d^* b^* 1 b^* 0 d^* 0 d^* b^* 0 d^* b^* 1 b^* 1 b^* 10 d^* b^* 1 b^* 1` | z0 → 3; z1 → 3; z2 → 3; z3 → 3; z4 → 6; z5 → 3; z6 → 4; z7 → 3; z8 → 2; z9 → 3; z10 → 5; z11 → 4; … | 4230 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `6b` (block size and back symbol chosen by its probe), 673531 macro steps, about 10^7 machine steps, ended by budget. Each token is a run of one 6-cell block. 674 end visits (10^6 to 10^7 steps); 326 kinds of change, top 10 cover 52%.

Blocks: `a = 101010`, `b = 101101`, `c = 111010`, `d = 111110`, `e = 101011`, `f = 111011`, `g = 011110`, `h = 111101`, `i = 010101`, `j = 011011`, `k = 110101`, `l = 010110`, `m = 101111`, `n = 010111`, `o = 110110`, `p = 011111`, `q = 110111`, `r = 101001`, `s = 001010`, `t = 010010`, `u = 010011`, `v = 001001`, `w = 011101`, `x = 110100`, `y = 100101`, `z = 010100`

Last tape: `f^1 w29^1 w27^2 a^1 t^2 u^1 r^1 v^1 n^1 t^1 w^1 v^1 x^1 y^1 t^1 w^1 v^1 x^1 a^1 r^1 v^2 w28^1 w27^1 w26^1 t^1 w^1 v^4 z^1 y^1 w^1 v^3 n^1 t^2 i^1 v^2 z^1 w26^1 t^2 w^1 v^1 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 257 | L E→E | none | at N1: `r^* s^* c^*` → `w29^* w27^* a^*` | z0 → 1; z1 → 2; z2 → 1 | 174 |
| 2 | 17 | L E→E | none | at N1: `w29^* w27^* a^* t^* u^* r^* v^* n^* t^* w^* v^* q^* t^* i^* v^* x^* w27^* a^* r^* v^* s^* w27^* y^* w^* v^* z^* y^* w^*` → `r^* s^* c^* t^* u^* r^* v^* n^* t^* w^* v^* z^* w26^* t^* w^* x^* w27^* a^* r^* v^* s^* w27^* y^* t^* i^* z^* w27^* w26^* t^* i^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 2; z4 → 1; z5 → 1; z6 → 1; z7 → 1; z8 → 1; z9 → 1; z10 → 1; z11 → 1; … | 2744 |
| 3 | 17 | L E→E | none | at N1: `w29^* w27^* a^* t^* u^* r^* v^* n^* t^* w^* v^* z^* w26^* t^* w^* x^* w27^* a^* r^* v^* s^* w27^* y^* t^* i^* x^* w27^* y^* w^* v^* x^* w27^* y^* w^*` → `r^* s^* c^* t^* u^* r^* v^* n^* t^* w^* v^* x^* y^* t^* w^* v^* x^* a^* r^* v^* w28^* w27^* w26^* t^* w^* v^* z^* y^* w^* v^* n^* t^* i^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 2; z4 → 1; z5 → 1; z6 → 1; z7 → 1; z8 → 1; z9 → 1; z10 → 1; z11 → 1; … | 3796 |
| 4 | 12 | L E→E | none | at N1: `w29^* w27^* a^* t^* u^* r^* v^* n^* t^* w^* v^* q^* t^* i^* v^* x^* w27^* a^* r^* v^* s^* w27^* y^* w^* v^* x^* w27^* w26^* t^* w^* v^* z^* y^* t^* w^* v^* z^* y^* t^* w^* v^* q^* t^* i^* s^* w27^* c^* t^* w29^*` → `r^* s^* c^* t^* u^* r^* v^* n^* t^* w^* v^* z^* w26^* t^* w^* x^* w27^* a^* r^* v^* s^* w27^* y^* t^* i^* x^* w27^* y^* w^* v^* x^* w27^* y^* w^* v^* z^* w26^* t^* w^* v^* z^* w26^* w^* v^* s^* w27^* e^* r^* s^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 2; z4 → 1; z5 → 1; z6 → 1; z7 → 1; z8 → 1; z9 → 1; z10 → 1; z11 → 1; … | 4142 |
| 5 | 11 | L E→E | none | at N1: `w29^* w27^* a^* t^* u^* r^* v^* n^* t^* w^* v^* z^* y^* t^* w^* v^* x^* w27^* a^* r^* s^* w27^* y^* t^* i^* v^* z^* y^* w^* v^* x^* w26^* w^* v^* x^* y^* t^* w^* v^* x^* y^* t^* w^* v^* s^* a^* t^* w29^*` → `r^* s^* c^* t^* u^* r^* v^* n^* t^* w^* v^* q^* t^* i^* v^* x^* w27^* a^* r^* v^* s^* w27^* y^* w^* v^* z^* y^* w^* v^* x^* y^* t^* w^* v^* z^* w27^* w26^* w^* v^* x^* y^* t^* i^* s^* c^* t^* r^* v^* s^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 2; z4 → 1; z5 → 1; z6 → 1; z7 → 1; z8 → 1; z9 → 1; z10 → 1; z11 → 1; … | 4266 |
| 6 | 9 | L E→E | none | at N1: `w29^* w27^* a^* t^* u^* r^* v^* n^* t^* w^* v^* z^* w26^* t^* w^* x^* w27^* a^* r^* v^* s^* w27^* y^* t^* i^* s^* f^*` → `r^* s^* c^* t^* u^* r^* v^* n^* t^* w^* v^* x^* y^* t^* w^* v^* x^* a^* r^* v^* w28^* w27^* w26^* t^* w^* v^* s^* w27^* a^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 2; z4 → 1; z5 → 1; z6 → 1; z7 → 1; z8 → 1; z9 → 1; z10 → 1; z11 → 1; … | 3512 |
| 7 | 8 | L E→E | none | at N1: `w29^* w27^* a^* t^* u^* r^* v^* n^* t^* w^* v^* q^* t^* i^* v^* x^* w27^* a^* r^* v^* s^* w27^* y^* w^* s^* c^* t^* w29^*` → `r^* s^* c^* t^* u^* r^* v^* n^* t^* w^* v^* z^* w26^* t^* w^* x^* w27^* a^* r^* v^* s^* w27^* y^* t^* i^* s^* f^* r^* v^* s^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 2; z4 → 1; z5 → 1; z6 → 1; z7 → 1; z8 → 1; z9 → 1; z10 → 1; z11 → 1; … | 2808 |
| 8 | 8 | L E→E | none | at N1: `w29^* w27^* a^* t^* u^* r^* v^* n^* t^* w^* v^* z^* w26^* t^* w^* x^* w27^* a^* r^* v^* s^* w27^* y^* t^* i^* z^* w27^* w26^* t^* i^* v^* x^* y^* t^* w^* v^* z^* w27^* w26^* w^* v^* x^* y^* t^* i^* s^* c^* t^* r^* v^* s^* w27^* c^* t^* u^* r^* s^* w27^* c^* u^* r^* w28^* w27^* c^* u^* r^* w28^* w27^* c^* t^* r^* v^* s^* w27^* c^* u^* r^* w28^* w27^* f^* r^* v^* s^* w27^* a^* t^* w29^*` → `r^* s^* c^* t^* u^* r^* v^* n^* t^* w^* v^* x^* y^* t^* w^* v^* x^* a^* r^* v^* w28^* w27^* w26^* t^* w^* v^* x^* w27^* w26^* t^* w^* v^* x^* y^* t^* i^* z^* w27^* w26^* t^* w^* x^* w27^* w26^* t^* i^* v^* w28^* w27^* f^* r^* v^* w28^* w27^* f^* r^* v^* w28^* w27^* c^* u^* r^* s^* w27^* c^* u^* r^* w28^* w27^* c^* t^* r^* v^* s^* c^* t^* u^* r^* w28^* w27^* c^* u^* w29^* w27^* c^* t^* u^* r^* s^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 2; z4 → 1; z5 → 1; z6 → 1; z7 → 1; z8 → 1; z9 → 1; z10 → 1; z11 → 1; … | 10534 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA` and `python3 tools/ruledraft/deepview.py 1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA`.
