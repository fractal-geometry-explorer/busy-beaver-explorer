# Draft rule table: `1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F11. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** The head sweeps the whole tape back and forth; the tape is an irregular word of short blocks of 1s separated by single 0s, rewritten at both ends, and it grows like the square root of the step count.

**Why a rule table is or is not there yet.** At 10^9 steps the 2908 visits to the tape ends show 996 different kinds of change (474 of them first seen in the second half); the 10 most common cover only 61%. Changes stay near the ends (only 0% of visits reach the far half; median 5 words changed). The accelerated run (rleaccel_rec, setting 6b) reached about 10^6 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 2909 of 44940 visits (from step 441132029). **Verdict: open-ended** (new kinds of change keep appearing). Kinds: 996 in 2908 consecutive same-side pairs; top 5 cover 59%, top 10 61%, kinds seen 3 or more times 66%. Cells not in repeated words: 5.1%.

Words: `a = 1`, `b = 01`, `c = 1110101`, `d = 101011`, `e = 101`, `f = 10111`, `g = 1011`, `h = 10101111010`, `i = 11110101`, `j = 101111101`

Last tape (from the left): `10 a^7 0 a^3 b^4 a^2 b^2 1 b^2 a^4 0 c^5 b^2 a^3 b^8 c^2 b^2 a^10 b^2 a^4 b^2 1 b^2 a^16 b^4 a^4 b^2 10 a^3 b^2 a^4 0 a^2 0 a^5 b^2 a^7 0 a^5 b^4 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1454 | R F→F | N3 a | at N2: `b^* a^* 0` → `0 a^* 0100` | x0 at N3 → x0 + 1; z0 → 3 | 24 |
| 2 | 95 | R F→F | N7 a | at N6: `b^* a^* b^* a^* 0 a^* 0100` → `0 c^* a^* b^* a^* 0` | x0 at N7 → x0 + 1; z0 → 2; z1 → y3 + 1; z2 → 2; z3 → 2 | 20066, 20078, 20098, … |
| 3 | 76 | R F→F | M a, M a | at M: `0 a^* 0 a^* b^* a^* 0 a^* 0100` → `b^* a^* b^* a^* b^* a^* 0` | x0 at M → x0 + 1; x1 at M → x1 + 4; z0 → 4; z1 → 2; z2 → 2; z3 → y3 − 1; z4 → 2; z5 → 2 | 20198, 20218, 20262, … |
| 4 | 65 | R F→F | M a | at M: `b^* a^* b^* a^* b^* a^* 0 a^* 0100` → `0 a^* 0 a^* 0 a^* b^* a^* b^* a^* 0` | x0 at M → x0 + 1; z0 → 3; z1 → 2; z2 → 7; z3 → 2; z4 → y5 − 1; z5 → 2; z6 → 2 | 20142, 20162, 20206, … |
| 5 | 22 | R F→F | N6 b | at N5: `a^* b^* a^* 0 a^* 0100` → `10 c^* a^* b^* a^* 0` | x0 at N6 → x0 − 2; z0 → 2; z1 → y2 + 1; z2 → 2; z3 → 2 | 20186, 20354, 20378, … |
| 6 | 18 | R F→F | M b | at N7: `a^* b^* a^* b^* a^* 0 a^* 0100` → `g^* 0 a^* b^* a^* b^* a^* 0` | x0 at M → x0 − 2; z0 → 2; z1 → 7; z2 → 2; z3 → y4 − 1; z4 → 2; z5 → 2 | 20122, 20254, 20274, … |
| 7 | 18 | R F→F | none | at N7: `g^* 0 a^* b^* a^* 0 a^* 0100` → `a^* 0 a^* b^* a^* b^* a^* b^* a^* 0` | z0 → 2; z1 → 7; z2 → 4; z3 → 2; z4 → 2; z5 → y3 − 1; z6 → 2; z7 → 2 | 20178, 20310, 20330, … |
| 8 | 12 | R F→F | M a, N7 a | at N6: `0 a^* b^* a^* 0 a^* 0100` → `b^* a^* b^* a^* 0` | x0 at M → x0 + 1; x1 at N7 → x1 + 3; z0 → 4; z1 → y2 + 1; z2 → 2; z3 → 2 | 20368, 20412, 20436, … |
| 9 | 11 | R F→F | M a | at M: `b^* a^* b^* a^* b^* a^* 0 a^* 0100` → `0 a^* b^* a^* b^* a^* b^* a^* 0` | x0 at M → x0 + 1; z0 → 5; z1 → 1/2·y1 + 7/2; z2 → 4; z3 → 2; z4 → y5 − 1; z5 → 2; z6 → 2 | 20236, 20256, 20388, … |
| 10 | 11 | R F→F | none | at M: `b^* 1 b^* a^* b^* a^* 0 a^* 0100` → `0 a^* 0 a^* b^* a^* b^* a^* b^* a^* 0` | z0 → 2; z1 → 5; z2 → 2; z3 → 2; z4 → ? (4..8); z5 → y4 + 1; z6 → 2; z7 → 2 | 21022, 21098, 21210, … |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `6b` (block size and back symbol chosen by its probe), 571818 macro steps, about 10^6 machine steps, ended by budget. Each token is a run of one 6-cell block. 424 end visits (10^6 to 10^6 steps); 368 kinds of change, top 10 cover 11%.

Blocks: `a = 110111`, `b = 111110`, `c = 101110`, `d = 111111`, `e = 010111`, `f = 111101`, `g = 011110`, `h = 101111`, `i = 101011`, `j = 101010`, `k = 111010`, `l = 011101`, `m = 010101`, `n = 110101`, `o = 011010`, `p = 011111`, `q = 010110`, `r = 111011`, `s = 101101`, `t = 100000`, `u = 011011`, `v = 000010`, `w = 110110`, `x = 000110`, `y = 111000`, `z = 001101`

Last tape: `u^1 d^1 p^1 d^1 j^1 d^1 f^1 p^1 a^1 k^1 d^1 i^1 e^1 f^1 p^1 k^1 i^1 b^1 c^1 d^1 g^1 c^1 h^1 d^1 h^1 e^1 i^2 m^1 k^2 b^1 d^1 e^1 k^2 i^1 d^1 k^2 h^2 d^1 e^1 j^1 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 11 | L D→C | none | at N0: `d^* m^* e^*` → `g^* h^* r^* n^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 1 | 88 |
| 2 | 5 | L C→B | none | at N0: `g^* j^* h^*` → `f^* p^* a^* i^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 1 | 92 |
| 3 | 5 | L B→D | N3 e | at N1: `p^* f^*` → `d^* h^* d^* n^*` | x0 at N3 → x0 − 1; z0 → 1; z1 → 1; z2 → 1; z3 → 1 | 86 |
| 4 | 4 | L A→C | none | at N0: `h^* d^* m^* n^*` → `g^* h^* r^* d^* f^* m^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 1; z5 → 1 | 142 |
| 5 | 4 | R A→A | none | at N5: `i^* j^* h^* d^* b^* h^*` → `a^* e^* i^* d^* f^* n^*` | z0 → 1; z1 → 1; z2 → 1; z3 → y3 + 1; z4 → 1; z5 → 1 | 566, 782, 902, … |
| 6 | 4 | L D→C | none | at N0: `f^* d^* k^* c^*` → `u^* d^* p^* d^* j^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 1 | 104 |
| 7 | 4 | R A→A | none | at N6: `f^* w^* d^* i^* d^* b^* h^*` → `b^* d^* j^* c^* h^* d^* f^* n^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 1; z5 → y4; z6 → 1; z7 → 1 | 882, 918, 1002, … |
| 8 | 3 | L B→D | none | at N1: `m^* g^*` → `d^* h^* q^*` | z0 → 1; z1 → 1; z2 → 1 | 70 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF` and `python3 tools/ruledraft/deepview.py 1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF`.
