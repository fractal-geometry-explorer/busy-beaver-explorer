# Draft rule table: `1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F06. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A list of blocks of 0111110 separated by digits 0 1^9 0, 0 1^3 0 or 0 1^7 0, rewritten by 7-cell sweeps; block sizes change irregularly (7782, 3734, 4744, 2189, 27, 1381, 993, 150 at step 5.6*10^9) and the width grows like 2*sqrt(t). Counter-like with several digit kinds; halting open.

**Why a rule table is or is not there yet.** At 10^9 steps the 19998 visits to the tape ends show 587 different kinds of change (171 of them first seen in the second half); the 10 most common cover only 72%. Changes stay near the ends (only 3% of visits reach the far half; median 3 words changed). The accelerated run (rleaccel_rec, setting 6b) reached about 10^6 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 20000 of 32968 visits (from step 155495560). **Verdict: scattered** (many kinds of change, none dominant). Kinds: 587 in 19998 consecutive same-side pairs; top 5 cover 50%, top 10 72%, kinds seen 3 or more times 98%. Cells not in repeated words: 0.1%.

Words: `a = 0101111`, `b = 1`

Last tape (from the left): `0 b^2 a^4208 01 a^1588 01010 b^2 a^785 b^2 a^32 01 a^1587 01010 b^2 a^51 10 b^4 a^1019 0 b^4 a^160 01010 b^2`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 2000 | L B→B | N2 a | at N3: `01010` → `∅` | x0 at N2 → x0 + 1 | 108, 188, 208, … |
| 2 | 1995 | L B→B | N4 b | at N3: `0` → `01010` | x0 at N4 → x0 − 2 | 102, 182, 282, … |
| 3 | 1982 | L B→B | N2 a, N4 a | at N3: `01` → `b^*` | x0 at N2 → x0 + 1; x1 at N4 → x1 − 1; z0 → 4 | 308, 428, 548, … |
| 4 | 1980 | L B→B | N2 a, N4 a | at N3: `0101` → `10 b^*` | x0 at N2 → x0 + 1; x1 at N4 → x1 − 1; z0 → 4 | 328, 448, 568, … |
| 5 | 1980 | L B→B | N2 a | at N3: `10 b^*` → `1` | x0 at N2 → x0 + 1 | 340, 460, 580, … |
| 6 | 1980 | L B→B | N4 a | at N3: `1` → `010 b^* 0 b^*` | x0 at N4 → x0 − 1; z0 → 2; z1 → 4 | 360, 480, 600, … |
| 7 | 1980 | L B→B | N2 a | at N5: `0 b^*` → `∅` | x0 at N2 → x0 + 1 | 376, 496, 616, … |
| 8 | 199 | L B→B | N2 a, N7 a | at N3: `010 b^* a^* 0101` → `0 b^* a^* 10 b^*` | x0 at N2 → x0 + 1; x1 at N7 → x1 − 1; z0 → 4; z1 → y1; z2 → 4 | 16662, 17422, 18182, … |
| 9 | 199 | L B→B | none | at N3: `b^* a^* 10 b^*` → `01 a^* 1` | z0 → y1 + 1 | 16686, 17446, 18206, … |
| 10 | 199 | L B→B | N6 a | at N3: `b^* a^* 1` → `0101 a^* 010 b^* 0 b^*` | x0 at N6 → x0 − 1; z0 → y1; z1 → 2; z2 → 4 | 16712, 17472, 18232, … |

**Phase level, side L.** 5 phase starts (a change of a kind not seen in the last four), 4 kinds of change between consecutive starts, top 10 cover 100%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1 | L C→C | M a, M b, F7 a, F5 a, F4 b, F3 a, F1 a | at F2: `∅` → `010 b^* a^*` | x0 at M → x0 − 1436; x1 at M → x1 + 2; x2 at F7 → x2 + 1825; x3 at F5 → x3 − 130; x4 at F4 → x4 − 2; x5 at F3 → x5 − 917; x6 at F1 → x6 − 3; z0 → 2; z1 → 1044 | 28453609 |
| 2 | 1 | L C→C | M a, M b, M a, M b, M a, F6 a, F3 a, F1 a | at F5: `010` → `∅` | x0 at M → x0 + 593; x1 at M → x1 − 2; x2 at M → x2 − 1653; x3 at M → x3 − 2; x4 at M → x4 + 1759; x5 at F6 → x5 − 22; x6 at F3 → x6 − 7; x7 at F1 → x7 − 3 | 48810485 |
| 3 | 1 | L C→C | M a, M b, M a, F7 a, F5 a, F4 b, F3 a, F1 a | at F6: `∅` → `010 b^* a^* 010` | x0 at M → x0 + 1003; x1 at M → x1 + 2; x2 at M → x2 + 225; x3 at F7 → x3 − 1763; x4 at F5 → x4 − 24; x5 at F4 → x5 + 2; x6 at F3 → x6 − 7; x7 at F1 → x7 − 3; z0 → 2; z1 → 1711 | 124636601 |
| 4 | 1 | L C→C | M a, M b, M a, M a, F4 b, F3 a, F1 a | at M: `010 b^* a^* 010 b^* a^*` → `b^* a^* b^* a^* 010` | x0 at M → x0 + 737; x1 at M → x1 − 2; x2 at M → x2 + 733; x3 at M → x3 + 144; x4 at F4 → x4 − 2; x5 at F3 → x5 − 8; x6 at F1 → x6 − 3; z0 → 4; z1 → 1628; z2 → 4; z3 → 64 | 229020801 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `6b` (block size and back symbol chosen by its probe), 591796 macro steps, about 10^6 machine steps, ended by budget. Each token is a run of one 6-cell block. 630 end visits (10^6 to 10^6 steps); 535 kinds of change, top 10 cover 8%.

Blocks: `a = 111010`, `b = 111101`, `c = 011110`, `d = 101111`, `e = 010111`, `f = 101011`, `g = 110101`, `h = 011010`, `i = 111111`, `j = 111100`, `k = 011111`, `l = 111011`, `m = 101101`, `n = 010101`, `o = 001111`, `p = 100111`, `q = 110011`, `r = 111001`, `s = 111110`, `t = 011101`, `u = 110000`, `v = 000111`, `w = 101000`, `x = 000011`, `y = 110001`, `z = 101010`

Last tape: `g^1 a^1 b^1 c^1 d^1 e^1 f^1 g^1 a^1 b^1 c^1 d^1 e^1 f^1 g^1 a^1 b^1 c^1 d^1 e^1 f^1 g^1 a^1 b^1 c^1 d^1 e^1 f^1 g^1 a^1 b^1 c^1 d^1 e^1 f^1 g^1 a^1 b^1 c^1 d^1 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 12 | L C→C | none | at M: `n^* c^*` → `e^* f^* g^*` | z0 → 1; z1 → 1; z2 → 1 | 1388, 2468, 3548, … |
| 2 | 12 | L C→C | none | at M: `w26^* f^*` → `f^* g^* a^*` | z0 → 1; z1 → 1; z2 → 1 | 1076, 2156, 3236, … |
| 3 | 7 | L C→C | none | at M: `k^* c^* d^*` → `c^* d^* e^* f^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 1 | 956, 2036, 3116, … |
| 4 | 7 | L C→C | none | at M: `n^* a^*` → `c^* d^* w28^*` | z0 → 1; z1 → 1; z2 → 1 | 1268, 2348, 3428, … |
| 5 | 3 | L A→B | none | at N0: `t^* s^*` → `g^* c^*` | z0 → 1; z1 → 1 | 20 |
| 6 | 2 | L C→C | none | at N2: `n^* a^*` → `c^* d^* w28^*` | z0 → 1; z1 → 1; z2 → 1 | 188 |
| 7 | 2 | L C→C | none | at M: `s^* b^* c^*` → `b^* c^* d^* w28^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 1 | 9176, 10256 |
| 8 | 2 | L A→B | none | at N0: `t^* c^* z^*` → `g^* a^* s^*` | z0 → 1; z1 → 1; z2 → 1 | 46 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD` and `python3 tools/ruledraft/deepview.py 1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD`.
