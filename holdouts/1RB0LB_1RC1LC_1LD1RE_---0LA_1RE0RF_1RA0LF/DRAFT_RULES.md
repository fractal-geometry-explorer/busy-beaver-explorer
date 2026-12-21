# Draft rule table: `1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F09. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A left-growing bouncer: next to the left end a block (10101001)^n grows by about 50 copies per long cycle, behind it a long irregular but slowly changing stretch of 10-based words; this machine and its twin (E0 = 1LE or 1RE) behave alike. Accelerated run: no halt in 1.03e11 steps.

**Why a rule table is or is not there yet.** At 10^9 steps the 19998 visits to the tape ends show 2148 different kinds of change (914 of them first seen in the second half); the 10 most common cover only 76%. Changes stay near the ends (only 1% of visits reach the far half; median 2 words changed). The number of words on the tape keeps growing (144 → 965 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (rleaccel_rec, setting 6b) reached about 10^7 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 20000 of 23429 visits (from step 25061944). **Verdict: open-ended** (new kinds of change keep appearing). Kinds: 2148 in 19998 consecutive same-side pairs; top 5 cover 72%, top 10 76%, kinds seen 3 or more times 89%. Cells not in repeated words: 14.4%.

Words: `a = 01101010`, `b = 10`, `c = 10100101`, `d = 11001010`, `e = 1001`, `f = 1001011010`, `g = 011001`, `h = 1001100101`, `i = 011010`

Last tape (from the left): `1 e^2 b^3 a^2190 b^6 01 a^2 g^2 100101 b^7 g^2 100 b^2 1 b^6 01100101 b^4 01100 b^2 1 b^4 0101 b^3 011001 b^2 01100101 b^2 01100101 b^5 01 b^2 01 f^2 0101 b^3 01100 b^2 11001 i^2 b^4 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 9975 | L A→C | none | at N0: `b^* 1` → `1 e^*` | z0 → 2 | 16 |
| 2 | 1835 | L C→A | N6 b | at N0: `1 e^* b^* a^* b^* 0101` → `b^* 1 b^* a^*` | x0 at N6 → x0 + 1; z0 → 3; z1 → 3; z2 → y2 + 1 | 646, 870, 1094, … |
| 3 | 1300 | L C→A | none | at N0: `1 e^* b^* a^* 01 b^* 01100101` → `b^* 1 b^* a^* b^* 0101` | z0 → 3; z1 → 3; z2 → y2 + 1; z3 → 2 | 576, 1024, 1472, … |
| 4 | 893 | L C→A | N5 b | at N0: `1 e^* b^* a^* 01100101` → `b^* 1 b^* a^* 100101` | x0 at N5 → x0 + 2; z0 → 3; z1 → 3; z2 → y2 | 740, 1188, 1636, … |
| 5 | 353 | L C→A | none | at N0: `1 e^* b^* a^* 01 f^*` → `b^* 1 b^* a^* 100101 b^* 0101 b^*` | z0 → 3; z1 → 3; z2 → y2; z3 → 5; z4 → 2 | 964, 6004, 6452, … |
| 6 | 223 | L C→A | M b | at N0: `1 e^* b^* a^* 01 b^* 01 f^*` → `b^* 1 b^* a^* b^* 0101 b^* 0101` | x0 at M → x0 + 2; z0 → 3; z1 → 3; z2 → y2 + 1; z3 → 2; z4 → 3 | 800, 5840, 6288, … |
| 7 | 215 | L C→A | N6 b | at N0: `1 e^* b^* a^* 01 f^*` → `b^* 1 b^* a^* 100101 b^* 0101` | x0 at N6 → x0 + 2; z0 → 3; z1 → 3; z2 → y2; z3 → 5 | 12724, 19556, 28516, … |
| 8 | 187 | L C→A | none | at N0: `1 e^* b^* a^* 01 b^* 01 f^*` → `b^* 1 b^* a^* b^* 0101 b^* 0101 b^*` | z0 → 3; z1 → 3; z2 → y2 + 1; z3 → 2; z4 → 3; z5 → 2 | 1248, 3712, 8304, … |
| 9 | 123 | L C→A | none | at N0: `1 e^* b^* a^* 01 b^* 01100101 b^* 0101` → `b^* 1 b^* a^* c^*` | z0 → 3; z1 → 3; z2 → y2 + 1; z3 → 2 | 1920, 2368, 2816, … |
| 10 | 123 | L C→A | none | at N0: `1 e^* b^* a^* c^*` → `b^* 1 b^* a^* b^* 0101` | z0 → 3; z1 → 3; z2 → y2 + 1; z3 → 3 | 1990, 2438, 2886, … |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `6b` (block size and back symbol chosen by its probe), 631495 macro steps, about 10^7 machine steps, ended by budget. Each token is a run of one 6-cell block. 384 end visits (10^6 to 10^7 steps); 364 kinds of change, top 10 cover 6%.

Blocks: `a = 010101`, `b = 011010`, `c = 100110`, `d = 101001`, `e = 101010`, `f = 011001`, `g = 010110`, `h = 100101`, `i = 010000`, `j = 101101`, `k = 101011`, `l = 110110`, `m = 110101`, `n = 101111`, `o = 111111`, `p = 011011`, `q = 111101`, `r = 111011`, `s = 101110`, `t = 110111`, `u = 111110`, `v = 011111`, `w = 011101`, `x = 111010`, `y = 011110`, `z = 001011`

Last tape: `w27^1 m^1 w33^1 w26^1 w30^1 m^1 w33^1 w26^1 w30^1 m^1 w33^1 w26^1 w30^1 m^1 w33^1 w26^1 w30^1 m^1 w33^1 w26^1 w30^1 m^1 w33^1 w26^1 w30^1 m^1 w33^1 w26^1 w30^1 m^1 w33^1 w26^1 w30^1 m^1 w33^1 w26^1 w30^1 m^1 w33^1 w26^1 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 3 | L B→B | none | at M: `a^* z^* a^* z^* w30^* w28^* m^*` → `w30^* m^* w33^* a^* w30^* j^* a^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 1; z5 → 1; z6 → 2 | 17904, 23952, 73344 |
| 2 | 3 | L B→B | none | at M: `a^* w30^* j^* z^* w26^* z^* w30^* j^* w33^*` → `w26^* z^* w30^* j^* a^* w32^* m^* w34^* w28^* m^*` | z0 → 2; z1 → 1; z2 → 1; z3 → 1; z4 → 1; z5 → 1; z6 → 1; z7 → 1; z8 → 1; z9 → 1 | 21232, 70624, 76672 |
| 3 | 3 | L B→B | none | at M: `a^* z^* a^* w30^* j^* z^* w30^* w28^*` → `w26^* a^* z^* a^* z^* a^* w26^* w34^* w29^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 1; z5 → 1; z6 → 1; z7 → 1; z8 → 1 | 21830, 71222, 77270 |
| 4 | 3 | L B→B | none | at M: `a^* z^* a^* z^* w26^* z^*` → `w30^* m^* w33^* a^* w30^* w28^* w35^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 1; z5 → 1; z6 → 1 | 29940, 53124, 89412 |
| 5 | 3 | L B→B | M w26 | at M: `z^* w32^* m^* z^*` → `w30^* m^* w34^* j^* w33^* a^*` | x0 at M → x0 − 1; z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 1; z5 → 1 | 30720, 53904, 90192 |
| 6 | 2 | L A→A | M e | at M: `f^* b^* g^* d^* h^*` → `b^* e^* g^* d^* b^*` | x0 at M → x0 + 1; z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 1 | 17774, 23822 |
| 7 | 2 | L A→A | none | at M: `e^* g^* e^* d^* b^* h^*` → `c^* e^* g^* e^* g^* e^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 1; z5 → 2 | 28434, 51618 |
| 8 | 2 | L A→A | none | at M: `f^* b^* g^* c^* g^*` → `b^* e^* g^* d^* h^* c^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 1; z5 → 1 | 29810, 52994 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF` and `python3 tools/ruledraft/deepview.py 1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF`.
