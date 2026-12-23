# Draft rule table: `1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F08. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A big block (10)^B grows at the left end and is copied down a cascade of blocks of sizes about B/4, B/4, B/8, B/16, B/32, ..., which ends in an irregular region on the right that grows slowly. Accelerated run: no halt in 4.59e13 steps. Driver: the first five blocks are exactly periodic (64 sweeps) through 1e10 steps; halting needs a rightward sweep to enter a run of three 0s, never seen.

**Why a rule table is or is not there yet.** At 10^9 steps the 14278 visits to the tape ends show 1420 different kinds of change (477 of them first seen in the second half); the 10 most common cover only 77%. Changes stay near the ends (only 5% of visits reach the far half; median 15 words changed). The number of words on the tape keeps growing (1 → 301 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (rleaccel_rec, setting 6b) reached about 10^8 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 14280 of 14280 visits (from step 1). **Verdict: open-ended** (new kinds of change keep appearing). Kinds: 1420 in 14278 consecutive same-side pairs; top 5 cover 48%, top 10 77%, kinds seen 3 or more times 90%. Cells not in repeated words: 0.7%.

Words: `a = 10`, `b = 1010101`, `c = 1`, `d = 101010101`, `e = 10101`, `f = 010101010`, `g = 01010`, `h = 0`, `i = 101010111`, `j = 10101010101`

Last tape (from the left): `a^5 0 a^6888 0 a^12 0 a^8 0 a^1740 c^4 0 a^13 c^2 0 a^1718 c^4 0 a^9 c^2 0 a^26 0 a^858 0 j^2 0 a^3 0 a^428 0 a^2 c^4 0 d^2 0 a^503 c^2 0 a^7 c^2 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 3401 | L C→C | N6 a | at N0: `a^* 0 a^* 0 a^*` → `d^* 0 a^* c^* 0 a^* c^*` | x0 at N6 → x0 − 1; z0 → 2; z1 → y1 − 4; z2 → 4; z3 → 10; z4 → 4 | 1696, 1732, 1768, … |
| 2 | 851 | L C→C | none | at N0: `d^* 0 a^* c^* 0 a^* c^* 0 a^* c^* 0 a^* c^*` → `a^* 0 a^* c^* 0 a^* c^* 0 a^* c^* 0 a^*` | z0 → 5; z1 → y1 + 5; z2 → 2; z3 → 11; z4 → 2; z5 → 7; z6 → 2; z7 → y7 + 1 | 1570, 1678, 1798, … |
| 3 | 850 | L C→C | N2 a, N3 c, N5 a, N6 c, M a, M a, M c | at N0: `d^*` → `a^*` | x0 at N2 → x0 + 5; x1 at N3 → x1 − 2; x2 at N5 → x2 + 1; x3 at N6 → x3 − 2; x4 at M → x4 + 1; x5 at M → x5 + 1; x6 at M → x6 − 2; z0 → 5 | 1606, 1714, 1834, … |
| 4 | 849 | L C→C | M a | at N0: `a^* 0 a^* c^* 0 a^* c^* 0 a^* c^* 0 a^* 0 a^*` → `d^* 0 a^* c^* 0 a^* c^* 0 a^* c^* 0 a^* 0 a^* c^*` | x0 at M → x0 − 1; z0 → 2; z1 → y1 − 4; z2 → 2; z3 → 11; z4 → 2; z5 → 7; z6 → 4; z7 → ? (no small affine law); z8 → 15; z9 → 4 | 2920, 3088, 3256, … |
| 5 | 848 | L C→C | M a | at N0: `d^* 0 a^* c^* 0 a^* c^* 0 a^* c^* 0 a^*` → `a^* 0 a^* 0 a^* 0 a^* c^* 0 a^* c^*` | x0 at M → x0 − 1; z0 → 5; z1 → y1 + 5; z2 → 12; z3 → 7; z4 → 2; z5 → ? (no small affine law); z6 → 4 | 1842, 1950, 2058, … |
| 6 | 848 | L C→C | N2 a, M c, M a, M c | at N0: `a^*` → `d^*` | x0 at N2 → x0 − 4; x1 at M → x1 + 2; x2 at M → x2 + 1; x3 at M → x3 − 2; z0 → 2 | 3008, 3176, 3344, … |
| 7 | 846 | L C→C | M c | at N0: `a^* 0 a^* c^* 0 a^* c^* 0 a^* 0 a^* c^* 0 a^* 0 a^*` → `d^* 0 a^* c^* 0 a^* c^* 0 a^* c^* 0 a^* c^* 0 a^* c^* 0 a^* c^*` | x0 at M → x0 − 2; z0 → 2; z1 → y1 − 4; z2 → 2; z3 → 11; z4 → 2; z5 → 6; z6 → 2; z7 → ? (no small affine law); z8 → 2; z9 → 15; z10 → 2; … | 5270, 5522, 5774, … |
| 8 | 837 | L C→C | M a | at N0: `d^* 0 a^* c^* 0 a^* c^* 0 a^* 0 a^* c^* 0 a^* c^* 0 a^* c^* 0 a^* 0 a^*` → `a^* 0 a^* c^* 0 a^* c^* 0 a^* 0 a^* c^* 0 a^* 0 a^* 0 a^* c^* 0 a^* c^*` | x0 at M → x0 − 1; z0 → 5; z1 → 8·x0 + 21; z2 → 2; z3 → 11; z4 → 2; z5 → 8; z6 → 2·x0 + 22; z7 → 2; z8 → 16; z9 → 2·x0; z10 → 10; … | 4142, 4274, 4406, … |
| 9 | 837 | L C→C | M a, M a, M c | at N0: `d^* 0 a^* c^* 0 a^* c^* 0 a^* c^* 0 a^* c^* 0 a^* c^* 0 a^* c^*` → `a^* 0 a^* 0 a^* 0 a^* c^* 0 a^* c^* 0 a^* 0 a^*` | x0 at M → x0 + 1; x1 at M → x1 + 1; x2 at M → x2 − 2; z0 → 5; z1 → y1 + 5; z2 → 12; z3 → 7; z4 → 2; z5 → ? (no small affine law); z6 → 2; z7 → 16; z8 → 1/4·y1 − 9/4 | 4108, 4240, 4372, … |
| 10 | 836 | L C→C | M a | at N0: `d^* 0 a^* c^* 0 a^* c^* 0 a^* c^* 0 a^* c^* 0 a^* 0 a^* c^* 0 a^* c^* 0 a^*` → `a^* 0 a^* c^* 0 a^* c^* 0 a^* c^* 0 a^* c^* 0 a^* c^* 0 a^* c^* 0 a^* c^* 0 a^* c^*` | x0 at M → x0 − 1; z0 → 5; z1 → 8·x0 + 19; z2 → 2; z3 → 11; z4 → 2; z5 → 7; z6 → 2; z7 → 2·x0 + 22; z8 → 2; z9 → 14; z10 → 4; … | 3980, 4100, 4220, … |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `6b` (block size and back symbol chosen by its probe), 849961 macro steps, about 10^8 machine steps, ended by budget. Each token is a run of one 6-cell block. 1691 end visits (10^6 to 10^8 steps); 522 kinds of change, top 10 cover 49%.

Blocks: `a = 101010`, `b = 101101`, `c = 010101`, `d = 111010`, `e = 111101`, `f = 001010`, `g = 101011`, `h = 100101`, `i = 010110`, `j = 101111`, `k = 011010`, `l = 101001`, `m = 011110`, `n = 110101`, `o = 010010`, `p = 010111`, `q = 010000`, `r = 010100`, `s = 111011`, `t = 011111`, `u = 011011`, `v = 000011`, `w = 000101`, `x = 000010`, `y = 101000`, `z = 100001`

Last tape: `a^1 b^1 c^898 d^1 a^3 e^1 c^2 a^230 b^1 c^5 f^1 a^222 l^1 c^3 i^1 a^8 b^1 c^111 d^1 a^1 e^1 c^2 a^55 l^1 i^1 a^2 c^82 f^1 a^1 j^1 c^8 m^1 a^15 b^1 c^16 o^1 a^8 j^1 c^19 f^1 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 98 | L E→E | none | at N1: `l^* c^* o^* a^* l^* c^* o^* a^* b^* c^* a^* e^* c^* r^* a^* l^*` → `b^* c^* a^* n^* c^* i^* a^* g^* c^* k^* a^* n^* c^* a^* j^*` | z0 → 1; z1 → y1 + 1; z2 → 4; z3 → 1; z4 → 1; z5 → 1; z6 → 1/4·y1 + 11/2; z7 → 1; z8 → 5; z9 → 1; z10 → 1/4·y1 − 3/2; z11 → 1; … | 25916, 27500, 29084, … |
| 2 | 98 | L E→E | none | at N1: `b^* c^* a^* n^* c^* i^* a^* g^* c^* k^* a^* n^* c^* a^* j^*` → `l^* c^* i^* a^* g^* c^* i^* a^* l^* c^* f^* a^* c^* a^* g^*` | z0 → 1; z1 → y1; z2 → 1; z3 → 3; z4 → 1; z5 → 2; z6 → 1; z7 → 1/4·y1 + 21/4; z8 → 1; z9 → 5; z10 → 1; z11 → 1/4·y1 − 7/4; … | 18594, 19746, 20898, … |
| 3 | 98 | L E→E | none | at N1: `l^* c^* o^* a^* l^* c^* k^* a^* e^* c^* f^* a^* b^* c^* i^* a^* l^*` → `b^* c^* a^* n^* c^* d^* a^* g^* c^* k^* a^* n^* c^* i^* a^* j^*` | z0 → 1; z1 → y1 + 1; z2 → 4; z3 → 1; z4 → 2; z5 → 1; z6 → 1/4·y1 + 5; z7 → 1; z8 → 5; z9 → 1; z10 → 1/4·y1 − 2; z11 → 1; … | 21428, 22724, 24020, … |
| 4 | 98 | L E→E | none | at N1: `l^* c^* i^* a^* g^* c^* r^* a^* n^* c^* r^* a^* l^* c^* m^* a^* e^*` → `b^* c^* d^* a^* e^* c^* a^* b^* c^* f^* a^* l^* c^* i^* a^* b^*` | z0 → 1; z1 → y1 + 1; z2 → 1; z3 → 3; z4 → 1; z5 → 2; z6 → 1/4·y1 + 23/4; z7 → 1; z8 → 5; z9 → 1; z10 → 1/4·y1 − 9/4; z11 → 1; … | 26446, 28030, 29614, … |
| 5 | 97 | L E→E | none | at N1: `b^* c^* a^* n^* c^* i^* a^* h^* c^* f^* a^* n^* c^* k^* a^* h^*` → `l^* c^* i^* a^* g^* c^* i^* a^* g^* c^* d^* a^* g^* c^* k^* a^* e^*` | z0 → 1; z1 → y1; z2 → 1; z3 → 3; z4 → 1; z5 → 2; z6 → 1; z7 → 1/4·y1 + 21/4; z8 → 1; z9 → 5; z10 → 1; z11 → 1/4·y1 − 11/4; … | 18714, 19830, 20946, … |
| 6 | 97 | L E→E | M c | at N1: `b^* c^* d^* a^* e^* c^* f^* a^* b^* c^* a^* j^* c^* f^* a^*` → `l^* c^* o^* a^* l^* c^* k^* a^* b^* c^* f^* a^* h^* c^* k^* a^* n^*` | x0 at M → x0 − 1; z0 → 1; z1 → 8·x0 + 4; z2 → 1; z3 → 3; z4 → 1; z5 → 2; z6 → 1; z7 → 2·x0 + 6; z8 → 1; z9 → 5; z10 → 1; … | 27140, 28688, 30236, … |
| 7 | 97 | L E→E | none | at N1: `l^* c^* o^* a^* l^* c^* k^* a^* b^* c^* f^*` → `b^* c^* a^* n^* c^* d^* a^* l^* c^* d^*` | z0 → 1; z1 → y1 + 1; z2 → 4; z3 → 1; z4 → 2; z5 → 1; z6 → 1/4·y1 + 5; z7 → 1; z8 → 5; z9 → 1 | 20982, 22242, 23502, … |
| 8 | 49 | L E→E | none | at N1: `b^* c^* d^* a^* e^* c^* a^* e^* c^* f^* a^* g^* c^* a^* c^* f^* a^* h^*` → `l^* c^* o^* a^* l^* c^* o^* a^* b^* c^* a^* e^* c^* r^* a^* l^* c^* d^* a^* e^*` | z0 → 1; z1 → y1; z2 → 1; z3 → 3; z4 → 1; z5 → 2; z6 → 1; z7 → 1/4·y1 + 11/2; z8 → 1; z9 → 5; z10 → 1/4·y1 − 3/2; z11 → 1; … | 24026, 26870, 29714, … |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC` and `python3 tools/ruledraft/deepview.py 1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC`.
