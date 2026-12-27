# Draft rule table: `1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RA1LB`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F11. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A fixed gadget at the left end sends a marker 111 left through a block of 10s, 12 pairs per trip, leaving 15 pairs behind each time; the phase map grows the block by about 5/4 per phase until a remainder case breaks the pattern at step about 4.4e5, after which the tape is a row of a dozen or so units (10)^a 1110 (10)^b that change in an irregular way; open. Accelerated run: no halt in 1.54e13 steps.

**Why a rule table is or is not there yet.** At 10^9 steps the 19998 visits to the tape ends show 253 different kinds of change (38 of them first seen in the second half); the 10 most common cover only 75%. Changes stay near the ends (only 2% of visits reach the far half; median 4 words changed). The accelerated run (rleaccel_rec, setting 4b) reached about 10^7 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 20000 of 28166 visits (from step 89242689). **Verdict: scattered** (many kinds of change, none dominant). Kinds: 253 in 19998 consecutive same-side pairs; top 5 cover 54%, top 10 75%, kinds seen 3 or more times 99%. Cells not in repeated words: 0.1%.

Words: `a = 01`, `b = 1`

Last tape (from the left): `1 a^3 b^2 010 a^2 b^2 a^2 0 a^2 b^2 0 a^67 b^2 010 a^1518 b^2 010 a^1078 b^2 010 a^632 b^2 010 a^94 b^2 010 a^328 b^2 010 a^1354 b^2 010 a^6670 b^2 010 a^1571 b^2 a^688 0 a^2 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 3330 | L B→B | none | at N0: `1 a^* b^* 0100` → `00 b^* a^* 00` | z0 → 3; z1 → 2 | 10 |
| 2 | 3329 | L B→B | N2 b, N3 a | at N0: `1 a^*` → `00` | x0 at N2 → x0 + 1; x1 at N3 → x1 + 1 | 10 |
| 3 | 2497 | L B→B | none | at N0: `0 a^* b^* 0100` → `1 a^* b^* a^* 00` | z0 → 2; z1 → 2; z2 → 2 | 16 |
| 4 | 833 | L B→B | M a, M a, M a | at N0: `00 b^* a^* 00` → `1 a^* b^* 0100` | x0 at M → x0 + 1; x1 at M → x1 − 3; x2 at M → x2 + 4; z0 → 2; z1 → 2 | 1204, 1268 |
| 5 | 833 | L B→B | M a, M a | at N0: `00 b^* a^* 00 b^* 010 a^* b^* a^*` → `1 a^* b^* 010 a^* 1 a^* b^*` | x0 at M → x0 − 5; x1 at M → x1 + 8; z0 → 3; z1 → 2; z2 → 2; z3 → 3; z4 → 2 | 1986, 2114 |
| 6 | 833 | L B→B | none | at N0: `1 a^* b^* 010 a^* 1 a^* b^*` → `0 a^* b^* 0100 b^* 00 b^* a^*` | z0 → 2; z1 → 2; z2 → 3; z3 → 3; z4 → 3 | 110 |
| 7 | 833 | L B→B | none | at N0: `00 b^* a^* 00 b^* 00 b^*` → `1 a^* b^* 0100 b^* a^* 1` | z0 → 2; z1 → 2; z2 → 3; z3 → 4 | 154 |
| 8 | 832 | L B→B | none | at N0: `0 a^* b^* 010` → `1 a^* b^* a^* 0` | z0 → 2; z1 → 2; z2 → 2 | 16 |
| 9 | 832 | L B→B | N7 a | at N0: `1 a^* b^* 010 a^* 10 b^*` → `0 a^* b^* 0100 b^* 0 a^* 1` | x0 at N7 → x0 − 1; z0 → 2; z1 → 2; z2 → 3; z3 → 3 | 100 |
| 10 | 832 | L B→B | N6 a | at N0: `00 b^* a^* 00 b^*` → `1 a^* b^* 0100 b^* a^*` | x0 at N6 → x0 − 1; z0 → 2; z1 → 2; z2 → 3; z3 → 3 | 154 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `4b` (block size and back symbol chosen by its probe), 655941 macro steps, about 10^7 machine steps, ended by budget. Each token is a run of one 4-cell block. 3209 end visits (10^6 to 10^7 steps); 536 kinds of change, top 10 cover 69%.

Blocks: `a = 0101`, `b = 0111`, `c = 0100`, `d = 1110`, `e = 1001`, `f = 1101`, `g = 0011`, `h = 1010`, `i = 0010`, `j = 1011`, `k = 1000`, `l = 0110`, `m = 0001`, `n = 1100`

Last tape: `i^1 j^1 h^1 a^1 m^1 i^1 h^1 f^1 a^32 f^2 i^1 h^332 k^1 e^1 a^1 l^1 h^14 d^1 h^1 k^1 a^2 h^91 j^1 h^5 a^564 f^1 a^5 i^1 h^290 d^1 h^17 e^1 a^93 b^1 a^53 c^1 h^316 i^1 h^3 f^1 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 487 | L D→B | none | at N0: `a^* b^*` → `b^* a^*` | z0 → 1; z1 → 1 | 24 |
| 2 | 487 | L B→D | none | at N2: `∅` → `a^*` | z0 → 1 | 28 |
| 3 | 487 | L D→B | none | at N0: `a^* f^* a^* g^* e^*` → `b^* a^* g^* h^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 2 | 162 |
| 4 | 180 | L B→D | M h, M h | at N0: `b^* a^* c^* d^* e^* b^* a^* i^*` → `a^* f^* c^* d^* e^* b^* a^* c^*` | x0 at M → x0 − 1; x1 at M → x1 + 2; z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 1; z5 → 1; z6 → 1; z7 → 1 | 352, 384, 416, … |
| 5 | 164 | L D→B | M h, M h | at N2: `c^* d^* e^* b^* a^* c^*` → `g^* e^* f^* a^* i^*` | x0 at M → x0 − 3; x1 at M → x1 + 4; z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 1 | 558, 2094, 2222 |
| 6 | 92 | L D→B | N6 h, M h | at N2: `c^* d^* b^* i^*` → `g^* e^* a^*` | x0 at N6 → x0 − 2; x1 at M → x1 + 3; z0 → 1; z1 → 1; z2 → 1 | 394, 490, 538, … |
| 7 | 88 | L B→D | N7 h | at N0: `b^* a^* g^* h^* a^* h^* j^*` → `a^* b^* c^* d^* e^* b^* a^* i^* h^* d^*` | x0 at N7 → x0 + 1; z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 1; z5 → 1; z6 → 1; z7 → 1; z8 → y5 − 2; z9 → 1 | 406, 430, 1054 |
| 8 | 82 | L D→B | N6 h, M a, M a | at N2: `c^* d^* b^* i^*` → `g^* e^* a^*` | x0 at N6 → x0 − 2; x1 at M → x1 − 6; x2 at M → x2 + 9; z0 → 1; z1 → 1; z2 → 1 | 37546, 37690, 37834, … |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RA1LB` and `python3 tools/ruledraft/deepview.py 1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RA1LB`.
