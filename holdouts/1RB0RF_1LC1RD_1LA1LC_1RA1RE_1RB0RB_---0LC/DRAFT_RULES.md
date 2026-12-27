# Draft rule table: `1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F11. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** Exact recursive sweep map proved in Lean for the bulk: each round trip from the right end is W(…, x, 0) = …, x+2 or, for m ≥ 1, erase m, recurse on the list two shorter, then m−1 more round trips; the left-end code is the call stack. Halting can only come from the left end, which is not decoded. Accelerated run: no halt in 1.27e10 steps.

**Why a rule table is or is not there yet.** At 10^9 steps the 8290 visits to the tape ends show 586 different kinds of change (182 of them first seen in the second half); the 10 most common cover only 45%. Changes stay near the ends (only 22% of visits reach the far half; median 5 words changed). The accelerated run (rleaccel_rec, setting 3b) reached about 10^6 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 8292 of 32274 visits (from step 167588525). **Verdict: scattered** (many kinds of change, none dominant). Kinds: 586 in 8290 consecutive same-side pairs; top 5 cover 33%, top 10 45%, kinds seen 3 or more times 95%. Cells not in repeated words: 0.3%.

Words: `a = 001111111`, `b = 1`, `c = 110111110`, `d = 0`, `e = 111100`, `f = 011`, `g = 111011`, `h = 000001111`, `i = 111111011`, `j = 111100111111`

Last tape (from the left): `b^2 d^2 b^7 d^5 b^17 h^3 b^3 d^6 b^8 d^8 b^10 d^2 b^4 d^3 b^7 d^5 b^7 d^5 b^22 d^2 b^4 h^2 d^2 b^7 d^2 b^4 d^2 b^7 d^11 b^7 h^3 b^3 d^2 b^4 a^2 d^8 b^4 d^8 b^19 d^8 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 728 | L A→C | N0 b, N1 d |  | x0 at N0 → x0 + 3; x1 at N1 → x1 − 2 | 11 |
| 2 | 728 | L C→C | N0 b, N1 d |  | x0 at N0 → x0 + 6; x1 at N1 → x1 − 4 | 34 |
| 3 | 575 | R B→B | M f, M b | at N0: `∅` → `f^* b^*` | x0 at M → x0 − 3; x1 at M → x1 + 3; z0 → 2; z1 → 3 | 51573, 51609, 51681, … |
| 4 | 354 | L A→C | N0 b, N1 d, N2 b | at N3: `d^* b^*` → `∅` | x0 at N0 → ? (Δ 10..16); x1 at N1 → ? (Δ 3..4); x2 at N2 → y1 | 11 |
| 5 | 324 | L A→C | many M b, many M d, many N b, many N d | at M: `d^* b^*` → `∅` |  | 11 |
| 6 | 249 | L A→C | many M b, many M d, many N b, many N d | at M: `b^* d^*` → `∅` |  | 11 |
| 7 | 233 | L C→A | N0 b, N2 b |  | x0 at N0 → x0 − 9; x1 at N2 → x1 + 11 | 134 |
| 8 | 193 | L A→C | N0 b | at N1: `d^* b^*` → `∅` | x0 at N0 → x0 + 10 | 11 |
| 9 | 173 | L C→A | many M b, many M d, many N b, many N d | at M: `∅` → `b^* d^*` | z0 → ? (4..9); z1 → ? (2..8) | 44, 74, 86 |
| 10 | 163 | L C→A | N0 b, N1 d, N2 b | at N3: `d^* b^*` → `h^*` | x0 at N0 → x0 − 10; x1 at N1 → x1 − 9; x2 at N2 → x2 + 3; z0 → 3 | 86 |

**Phase level, side L.** 370 phase starts (a change of a kind not seen in the last four), 36 kinds of change between consecutive starts, top 10 cover 54%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 49 | L A→C | N0 b, N1 d, N2 b |  | x0 at N0 → x0 + 10; x1 at N1 → x1 − 2; x2 at N2 → x2 − 2 | 130 |
| 2 | 20 | L C→C | N2 b, N4 b, N5 d, N6 b, N7 d, M b, M d, M b |  | x0 at N2 → x0 − 8; x1 at N4 → x1 − 6; x2 at N5 → x2 + 6; x3 at N6 → x3 + 15; x4 at N7 → x4 − 6; x5 at M → x5 + 3; x6 at M → x6 + 3; x7 at M → x7 + 4 | 979 |
| 3 | 20 | L C→A | N0 b, N1 d, N2 b, N3 d, N5 d, N6 b, M b, M d | at M: `∅` → `e^* d^* b^* d^* b^* d^*` | x0 at N0 → x0 − 10; x1 at N1 → x1 + 2; x2 at N2 → x2 + 24; x3 at N3 → x3 + 1; x4 at N5 → x4 − 3; x5 at N6 → x5 − 12; x6 at M → x6 + 3; x7 at M → x7 − 6; z0 → 2; z1 → 3; z2 → 10; z3 → 5; … | 3552 |
| 4 | 20 | L A→A | N2 b, N4 b, N5 d, N6 b, M d, M b | at N7: `d^* b^* d^* e^*` → `h^* b^* d^* b^* d^* b^* d^* b^* d^* b^*` | x0 at N2 → x0 − 3; x1 at N4 → x1 + 1; x2 at N5 → x2 + 6; x3 at N6 → x3 − 6; x4 at M → x4 − 1; x5 at M → x5 + 4; z0 → 2; z1 → 6; z2 → 2; z3 → 10; z4 → 8; z5 → 7; … | 5402 |
| 5 | 20 | L A→C | N0 b, N1 d, N2 b, N3 d, N4 b, N5 d, M b | at N7: `h^*` → `d^* b^* d^* b^* d^* b^* d^* b^* d^* b^* 0` | x0 at N0 → x0 + 10; x1 at N1 → x1 − 2; x2 at N2 → x2 − 21; x3 at N3 → x3 − 1; x4 at N4 → x4 + 8; x5 at N5 → x5 − 9; x6 at M → x6 + 4; z0 → 4; z1 → 10; z2 → 2; z3 → 4; z4 → 2; … | 2274 |
| 6 | 20 | L C→A | N0 b, N1 d, N2 b, N4 b, N5 d, N6 b, N7 d, M b, M d, M b, M b | at M: `d^* b^* d^* b^*` → `∅` | x0 at N0 → x0 − 10; x1 at N1 → x1 + 2; x2 at N2 → x2 + 16; x3 at N4 → x3 − 6; x4 at N5 → x4 + 3; x5 at N6 → x5 + 10; x6 at N7 → x6 + 1; x7 at M → x7 + 6; x8 at M → x8 + 6; x9 at M → x9 + 6; x10 at M → x10 + 7 | 3184 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `3b` (block size and back symbol chosen by its probe), 655373 macro steps, about 10^6 machine steps, ended by budget. Each token is a run of one 3-cell block. 236 end visits (10^6 to 10^6 steps); 70 kinds of change, top 10 cover 68%.

Blocks: `a = 001`, `b = 111`, `c = 110`

Last tape: `a^1 b^2 c^2 b^2 c^3 b^1 c^1 b^1 c^1 b^3 c^6 b^4 c^2 b^4 c^6 b^3 c^1 b^1 c^7 b^4 c^1 b^2 c^1 b^1 c^2 b^1 c^1 b^4 c^2 b^2 c^1 b^2 c^1 b^2 c^2 b^1 c^1 b^5 c^1 b^3 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 74 | R B→B | M c, M b, N1 c | at N0: `∅` → `c^* b^*` | x0 at M → x0 − 3; x1 at M → x1 + 1; x2 at N1 → x2 + 1; z0 → 1; z1 → 1 | 165, 201, 237, … |
| 2 | 37 | R B→B | M c, M b, M c |  | x0 at M → x0 − 2; x1 at M → x1 − 1; x2 at M → x2 + 4 | 219, 291, 363, … |
| 3 | 10 | R B→B | M b, M c, M b, M b, N3 c | at N1: `c^* b^*` → `∅` | x0 at M → x0 + 2; x1 at M → x1 + 2; x2 at M → x2 + 1; x3 at M → x3 − 1; x4 at N3 → x4 − 1 | 279, 567, 855, … |
| 4 | 10 | R B→B | M c, M b, M c, M b, M c, N1 c | at N0: `∅` → `c^* b^*` | x0 at M → x0 − 2; x1 at M → x1 + 1; x2 at M → x2 − 1; x3 at M → x3 + 1; x4 at M → x4 − 1; x5 at N1 → x5 + 1; z0 → 1; z1 → 1 | 555, 843, 1131, … |
| 5 | 7 | R B→B | many M b, many M c, many N c | at N1: `c^* b^*` → `∅` |  | 1827, 2103, 2793, … |
| 6 | 6 | R B→B | M c, M c, M b, M c |  | x0 at M → x0 − 2; x1 at M → x1 + 1; x2 at M → x2 − 2; x3 at M → x3 + 4 | 261, 837, 1413, … |
| 7 | 4 | R B→B | many M b, many M c |  |  | 1905, 2169, 4941, … |
| 8 | 4 | R B→B | M c, M b, M c, M c, M b, M b, N3 c | at N1: `c^* b^*` → `∅` | x0 at M → x0 − 2; x1 at M → 2; x2 at M → ? (Δ 2..5); x3 at M → x3 + 2; x4 at M → x4 + 2; x5 at M → x5 − 1; x6 at N3 → x6 − 1 | 531, 1683, 1989, … |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC` and `python3 tools/ruledraft/deepview.py 1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC`.
