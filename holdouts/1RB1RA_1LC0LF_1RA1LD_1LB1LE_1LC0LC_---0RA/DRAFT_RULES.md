# Draft rule table: `1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F11. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** Both ends grow; the tape is long stretches of a 9-cell block (011111011 near the left, 111111100 near the right) interrupted by many short defects whose arrangement changes irregularly from sweep to sweep. Accelerated run: no halt in 1.43e10 steps.

**Why a rule table is or is not there yet.** At 10^9 steps the 8798 visits to the tape ends show 485 different kinds of change (388 of them first seen in the second half); the 10 most common cover only 73%. Changes stay near the ends (only 0% of visits reach the far half; median 3 words changed). The accelerated run (rleaccel_rec, setting 3b) reached about 10^6 steps; between its phase starts there are 17 kinds of change in 54 phases, and 2 exponent laws of the common kinds are not affine in one or two old exponents (with residues up to 8).

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 8800 of 35576 visits (from step 311389904). **Verdict: open-ended** (new kinds of change keep appearing). Kinds: 485 in 8798 consecutive same-side pairs; top 5 cover 59%, top 10 73%, kinds seen 3 or more times 96%. Cells not in repeated words: 0.4%.

Words: `a = 111111100`, `b = 1`, `c = 0`, `d = 101111101`, `e = 111100`, `f = 011`, `g = 111100000`, `h = 111011`, `i = 110111111`, `j = 111111100111`

Last tape (from the left): `b^4 c^2 a^2385 c^3 b^4 c^8 b^4 c^2 b^10 c^2 e^2 c^9 b^7 c^2 b^4 c^5 b^7 c^5 e^2 c^9 b^7 c^5 b^13 c^2 b^7 c^8 b^13 c^2 b^4 c^8 b^4 c^5 b^7 c^5 j^2 1 c^2 b^16 c^2 b^4 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 2025 | R B→A | N2 b | at N1: `c^* b^*` → `∅` | x0 at N2 → x0 + 5 | 11 |
| 2 | 1013 | R A→B | N2 b, N1 c, N0 b | at N0: `∅` → `c^* b^*` | x0 at N2 → ? (Δ -2..4); x1 at N1 → ? (Δ -1..9); x2 at N0 → 7; z0 → 2; z1 → 2 | 74, 86, 182 |
| 3 | 791 | R B→A | N1 c, N0 b |  | x0 at N1 → x0 − 2; x1 at N0 → x1 + 3 | 11 |
| 4 | 791 | R A→A | N1 c, N0 b |  | x0 at N1 → x0 − 4; x1 at N0 → x1 + 6 | 34 |
| 5 | 592 | L C→C | N3 b | at N1: `1 f^*` → `10` | x0 at N3 → x0 + 8 | 64605, 64641, 64677, … |
| 6 | 296 | L C→C | N3 b | at N1: `b^* f^*` → `1 f^* b^* 0` | x0 at N3 → x0 + 2; z0 → 2; z1 → 6 | 64611, 64683, 64755, … |
| 7 | 296 | L C→C | N1 b, N2 f | at N1: `∅` → `1 f^*` | x0 at N1 → x0 + 2; x1 at N2 → x1 − 2; z0 → 2 | 64647, 64719, 64791, … |
| 8 | 221 | R A→B | N2 b, N0 b |  | x0 at N2 → x0 + 11; x1 at N0 → x1 − 9 | 134 |
| 9 | 211 | R A→B | N2 g, N1 c, N0 b | at N1: `∅` → `b^*` | x0 at N2 → ? (Δ -1..1); x1 at N1 → ? (Δ -4..5); x2 at N0 → 2; z0 → ? (7..15) | 86, 134 |
| 10 | 179 | R A→B | N6 b, N5 c, N4 b, N2 b, N1 c, N0 b | at N3: `0` → `c^*` | x0 at N6 → x0 − 2; x1 at N5 → x1 + 4; x2 at N4 → x2 + 3; x3 at N2 → x3 + 15; x4 at N1 → x4 − 3; x5 at N0 → x5 − 16; z0 → 2 | 260 |

**Phase level, side R.** 749 phase starts (a change of a kind not seen in the last four), 42 kinds of change between consecutive starts, top 10 cover 63%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 253 | R B→A | N2 b, N1 c, N0 b |  | x0 at N2 → x0 − 2; x1 at N1 → x1 − 2; x2 at N0 → x2 + 10 | 130 |
| 2 | 53 | R A→A | N3 c, N2 b, N1 c, N0 b | at N0: `∅` → `c^* b^* c^* b^*` | x0 at N3 → x0 − 13; x1 at N2 → x1 − 1; x2 at N1 → x2 − 4; x3 at N0 → x3 + 1; z0 → 5; z1 → 5; z2 → 6; z3 → 12 | 583 |
| 3 | 21 | R A→B | M b, N6 b, N4 b, N3 c, N2 b, N1 c, N0 b | at N0: `∅` → `c^* b^* c^* b^*` | x0 at M → x0 + 2; x1 at N6 → x1 − 7; x2 at N4 → x2 − 9; x3 at N3 → x3 + 6; x4 at N2 → x4 + 2; x5 at N1 → x5 − 4; x6 at N0 → x6 − 2; z0 → 5; z1 → 15; z2 → 8; z3 → 2 | 2150 |
| 4 | 21 | R A→A | M b, M c, M b, N7 c, N6 b, N5 c, N4 b, N2 b |  | x0 at M → x0 + 4; x1 at M → x1 + 3; x2 at M → x2 + 3; x3 at N7 → x3 − 6; x4 at N6 → x4 + 15; x5 at N5 → x5 + 6; x6 at N4 → x6 − 6; x7 at N2 → x7 − 8 | 979 |
| 5 | 21 | R A→B | M c, M b, N6 b, N5 c, N3 c, N2 b, N1 c, N0 b | at N4: `∅` → `e^* b^* c^* b^* c^*` | x0 at M → x0 − 5; x1 at M → x1 − 3; x2 at N6 → x2 − 12; x3 at N5 → x3 − 3; x4 at N3 → x4 + 1; x5 at N2 → x5 + 24; x6 at N1 → x6 + 2; x7 at N0 → x7 − 10; z0 → 2; z1 → 10; z2 → 5; z3 → 10; … | 3552 |
| 6 | 21 | R A→B | M b, M c, N5 c, N4 b, N2 b, N1 c, N0 b | at M: `e^* b^* c^* b^*` → `b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* g^*` | x0 at M → x0 + 4; x1 at M → x1 − 3; x2 at N5 → x2 + 1; x3 at N4 → x3 + 1; x4 at N2 → x4 − 1; x5 at N1 → x5 + 2; x6 at N0 → x6 − 10; z0 → 4; z1 → 2; z2 → 7; z3 → 8; z4 → 7; … | 5272 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `3b` (block size and back symbol chosen by its probe), 536156 macro steps, about 10^6 machine steps, ended by budget. Each token is a run of one 3-cell block. 896 end visits (10^6 to 10^6 steps); 149 kinds of change, top 10 cover 42%.

Blocks: `a = 110`, `b = 111`, `c = 011`, `d = 000`, `e = 001`, `f = 100`, `g = 101`

Last tape: `c^1 a^1 c^1 b^1 a^1 c^1 b^1 a^1 c^1 b^1 a^1 c^1 b^1 a^1 c^1 b^1 a^1 c^1 b^1 a^1 c^1 b^1 a^1 c^1 b^1 a^1 c^1 b^1 a^1 c^1 b^1 a^1 c^1 b^1 a^1 c^1 b^1 a^1 c^1 b^1 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 62 | L B→B | M a, M b, M a |  | x0 at M → x0 + 2; x1 at M → x1 + 1; x2 at M → x2 − 2 | 1539, 1575, 1611, … |
| 2 | 62 | L B→B | M a, M b |  | x0 at M → x0 − 1; x1 at M → x1 + 2 | 1533, 1569, 1605, … |
| 3 | 38 | R B→B | N2 b | at N1: `d^* b^*` → `f^* d^* c^* b^* a^* e^*` | x0 at N2 → x0 − 1; z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 1; z5 → 1 | 109 |
| 4 | 38 | R B→B | N6 b | at N5: `f^*` → `a^*` | x0 at N6 → x0 + 1; z0 → 1 | 97 |
| 5 | 32 | R B→A | none | at N1: `d^* e^*` → `c^* b^*` | z0 → 1; z1 → 3 | 43 |
| 6 | 32 | R A→A | N0 b | at N2: `a^* c^*` → `d^*` | x0 at N0 → x0 + 1; z0 → 2 | 85 |
| 7 | 32 | R A→A | N2 b, N1 d | at N1: `∅` → `f^*` | x0 at N2 → x0 + 1; x1 at N1 → x1 − 1; z0 → 1 | 97 |
| 8 | 28 | R A→B | N2 d, N0 b | at N1: `c^*` → `∅` | x0 at N2 → x0 − 1; x1 at N0 → x1 + 3 | 35 |

**Phase level, side L.** 55 phase starts, 17 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 11 | L B→B | many F a, many F b, many M a, many M b | at F1: `a^* b^*` → `∅` |  | 5337, 5907, 6189, … |
| 2 | 9 | L B→B | many M a, many M b |  |  | 8763, 9075, 11007, … |
| 3 | 7 | L B→B | many F a, many F b, many M a, many M b | at F0: `∅` → `a^* b^*` | z0 → 2; z1 → 3 | 5643, 9333, 12201, … |
| 4 | 4 | L B→B | many F a, many F b, many M a, many M b | at F0: `∅` → `a^* b^* a^* b^*` | z0 → 3; z1 → 2; z2 → 2; z3 → 3 | 6627, 13029, 13467, … |
| 5 | 4 | L B→B | many F a, many F b, many M a, many M b | at F3: `a^* b^* a^* b^*` → `∅` |  | 6021, 8343, 9477, … |
| 6 | 4 | L B→B | many F a, many F b, many M a, many M b | at F0: `∅` → `a^* b^* a^* b^* a^* b^*` | z0 → 1; z1 → 1; z2 → 3; z3 → 2; z4 → 2; z5 → 3 | 10305, 11769, 14073, … |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA` and `python3 tools/ruledraft/deepview.py 1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA`.
