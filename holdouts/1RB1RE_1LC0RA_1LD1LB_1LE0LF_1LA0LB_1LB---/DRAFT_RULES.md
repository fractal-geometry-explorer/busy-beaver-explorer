# Draft rule table: `1RB1RE_1LC0RA_1LD1LB_1LE0LF_1LA0LB_1LB---`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F01. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A conveyor: a counter-like engine at the left end writes words that ride right 9 cells per round trip, and the right end eats them, shortening the last run by 2 words per round trip. Accelerated run: no halt in 5.11e10 steps.

**Why a rule table is or is not there yet.** At 10^9 steps the 10879 visits to the tape ends show 6498 different kinds of change (3184 of them first seen in the second half); the 10 most common cover only 31%. A visit often changes the tape far from the end the head came from (46% of visits change a word in the far half; median 255 words changed, 90th percentile 6673): the interior is rewritten all the time, as in a gas of moving defects, not only at the ends. The number of words on the tape keeps growing (1 → 11539 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (rleaccel_rec, setting 6b) reached about 10^7 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 10881 of 19152 visits (from step 1). **Verdict: open-ended** (new kinds of change keep appearing). Kinds: 6498 in 10879 consecutive same-side pairs; top 5 cover 28%, top 10 31%, kinds seen 3 or more times 41%. Cells not in repeated words: 9.6%.

Words: `a = 111011`, `b = 001`, `c = 1`, `d = 10010010`, `e = 11101111`, `f = 1101111`

Last tape (from the left): `e^3 c^3 0 f^2 c^5 0 c^5 0 f^2 c^5 0 c^5 0 c^7 0 c^5 0 c^5 0 c^5 0 c^5 0 c^5 0 c^5 0 c^5 0 f^2 c^5 0 c^5 0 c^5 0 c^5 0 c^5 0 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1928 | R B→E | N3 b | at N2: `01 b^* 1` → `00 b^* 0 c^*` | x0 at N3 → x0 − 1; z0 → y0 + 1; z1 → 2 | 42, 60, 78, … |
| 2 | 828 | L E→D | N0 c, N2 c |  | x0 at N0 → x0 + 1; x1 at N2 → x1 + 4 | 35 |
| 3 | 102 | L D→C | N0 c, N5 c | at N2: `c^* 0 f^*` → `f^* c^* 0 c^* 0 c^* 0` | x0 at N0 → x0 − 5; x1 at N5 → x1 + 4; z0 → 2; z1 → 5; z2 → 5; z3 → 10 | 170 |
| 4 | 97 | L D→D | N0 c, N2 c |  | x0 at N0 → x0 + 2; x1 at N2 → x1 + 4 | 34 |
| 5 | 89 | R B→E | N2 b | at N1: `0100` → `00 b^* 0` | x0 at N2 → x0 − 1; z0 → 2 | 24 |
| 6 | 80 | L D→C | N6 c | at N0: `c^* 0 c^* 0 c^* 0` → `a^*` | x0 at N6 → x0 + 2; z0 → 6 | 110 |
| 7 | 59 | L C→E | N0 c, N5 c, N7 c, M c, M c | at N2: `f^*` → `c^* 0 c^* 0 c^* 0` | x0 at N0 → x0 + 4; x1 at N5 → x1 − 3; x2 at N7 → x2 − 6; x3 at M → x3 − 4; x4 at M → x4 + 4; z0 → 9; z1 → 5; z2 → 7 | 261 |
| 8 | 49 | L D→D | N0 c, N2 c, N4 c, N6 c | at M: `∅` → `c^* 0 c^* 0 c^* 0` | x0 at N0 → x0 − 2; x1 at N2 → x1 − 13; x2 at N4 → x2 − 1; x3 at N6 → x3 − 2; z0 → ? (5..11); z1 → ? (5..11); z2 → ? (5..11) | 156 |
| 9 | 48 | L C→D | N0 c, N2 c, N4 c, N6 c, M c | at M: `f^*` → `c^* 0` | x0 at N0 → x0 + 1; x1 at N2 → x1 + 6; x2 at N4 → x2 + 3; x3 at N6 → x3 − 6; x4 at M → x4 + 4; z0 → 10 | 223 |
| 10 | 47 | L D→C | N0 c, N2 c, N4 c, N6 c, M c | at N0: `∅` → `a^*` | x0 at N0 → x0 + 2; x1 at N2 → x1 + 1; x2 at N4 → x2 − 9; x3 at N6 → x3 − 4; x4 at M → x4 + 4; z0 → 2 | 114 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `6b` (block size and back symbol chosen by its probe), 507794 macro steps, about 10^7 machine steps, ended by budget. Each token is a run of one 6-cell block. 1121 end visits (10^6 to 10^7 steps); 902 kinds of change, top 10 cover 13%.

Blocks: `a = 110111`, `b = 111011`, `c = 111111`, `d = 011111`, `e = 101111`, `f = 111110`, `g = 101101`, `h = 111101`, `i = 011110`, `j = 110000`, `k = 010010`, `l = 010100`, `m = 100100`, `n = 100101`, `o = 001001`, `p = 000100`, `q = 100001`, `r = 001000`, `s = 011011`, `t = 110110`, `u = 100000`, `v = 111100`, `w = 000001`, `x = 101001`, `y = 000010`, `z = 001010`

Last tape: `c^1 e^1 b^2 d^1 e^1 f^7 a^1 b^1 c^1 e^9 b^16 d^1 e^1 f^3 a^1 b^1 c^1 e^2 b^1 d^1 e^1 f^6 a^1 b^1 c^1 g^1 f^1 c^1 b^12 f^1 a^1 b^1 c^1 g^1 f^1 c^1 b^6 f^1 a^1 b^1 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 28 | L C→C | N2 c | at N0: `e^* a^*` → `a^* h^*` | x0 at N2 → x0 + 1; z0 → 1; z1 → 1 | 36 |
| 2 | 21 | L A→A | none | at N0: `h^* f^*` → `f^* c^* e^*` | z0 → 1; z1 → 1; z2 → 1 | 36 |
| 3 | 19 | L D→D | N2 c | at N0: `a^* b^*` → `b^* f^*` | x0 at N2 → x0 + 1; z0 → 1; z1 → 1 | 36 |
| 4 | 18 | L B→B | none | at N0: `d^* e^*` → `e^* b^* c^*` | z0 → 1; z1 → 1; z2 → 1 | 36 |
| 5 | 18 | L E→E | none | at N0: `b^* h^*` → `h^* c^* d^*` | z0 → 1; z1 → 1; z2 → 1 | 36 |
| 6 | 11 | L B→B | N2 c | at N0: `d^* e^*` → `e^* b^*` | x0 at N2 → x0 + 1; z0 → 1; z1 → 1 | 36 |
| 7 | 9 | L C→C | none | at N1: `h^* c^* a^*` → `t^* h^* c^*` | z0 → 1; z1 → 4; z2 → 1 | 156 |
| 8 | 9 | L F→B | none | at N0: `d^* a^* c^* s^*` → `b^* d^* e^* f^* c^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 2; z4 → 1 | 170 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB1RE_1LC0RA_1LD1LB_1LE0LF_1LA0LB_1LB---` and `python3 tools/ruledraft/deepview.py 1RB1RE_1LC0RA_1LD1LB_1LE0LF_1LA0LB_1LB---`.
