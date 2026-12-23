# Draft rule table: `1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F11. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** Exact recursive sweep map proved in Lean for the bulk: each round trip from the right end is W(…, x, 0) = …, x+2 or, for m ≥ 1, erase m, recurse on the list two shorter, then m−1 more round trips; the left-end code is the call stack. Halting can only come from the left end, which is not decoded. Accelerated run: no halt in 1.71e10 steps.

**Why a rule table is or is not there yet.** At 10^9 steps the 11318 visits to the tape ends show 3802 different kinds of change (1769 of them first seen in the second half); the 10 most common cover only 38%. Changes stay near the ends (only 0% of visits reach the far half; median 7 words changed). The number of words on the tape keeps growing (666 → 3786 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (rleaccel_rec, setting 6b) reached about 10^6 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 11320 of 22619 visits (from step 8766017). **Verdict: open-ended** (new kinds of change keep appearing). Kinds: 3802 in 11318 consecutive same-side pairs; top 5 cover 31%, top 10 38%, kinds seen 3 or more times 69%. Cells not in repeated words: 1.3%.

Words: `a = 1`, `b = 111110110`, `c = 011`, `d = 0`, `e = 111011`, `f = 001111`, `g = 111111100`, `h = 110111111`, `i = 111100000`, `j = 111110111111`

Last tape (from the left): `a^20 d^2 a^4 d^4 a^15 d^17 a^7 d^5 a^7 d^5 i^2 a^4 f^2 d^5 a^10 d^5 a^4 d^14 a^10 d^8 a^10 d^5 a^7 d^2 a^4 d^8 a^7 d^11 a^6 d^2 a^10 d^12 a^4 d^8 a^4 d^5 a^13 d^2 a^7 d^2 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1574 | R B→B | M c, M a | at N0: `∅` → `c^* a^*` | x0 at M → x0 − 3; x1 at M → x1 + 3; z0 → 2; z1 → 3 | 223, 263, 303, … |
| 2 | 677 | L A→C | N0 a, N1 d |  | x0 at N0 → x0 + 3; x1 at N1 → x1 − 2 | 11 |
| 3 | 677 | L C→C | N0 a, N1 d |  | x0 at N0 → x0 + 6; x1 at N1 → x1 − 4 | 38 |
| 4 | 363 | L A→C | many M a, many M d, many N a, many N d | at M: `d^* a^*` → `∅` |  | 11 |
| 5 | 245 | L C→A | many M a, many M d, many N a, many N d | at M: `∅` → `d^* a^*` | z0 → ? (2..23); z1 → ? (4..31) | 50, 82, 96, … |
| 6 | 198 | L C→A | N0 a, N2 a |  | x0 at N0 → x0 − 9; x1 at N2 → x1 + 11 | 150 |
| 7 | 178 | L A→C | N0 a, N1 d, N2 a | at N3: `d^* a^*` → `∅` | x0 at N0 → x2 + 5; x1 at N1 → y0; x2 at N2 → y1 | 11 |
| 8 | 140 | L A→C | many M a, many M d, many N a, many N d | at M: `a^* d^*` → `∅` |  | 11 |
| 9 | 133 | L A→C | N0 a, N1 d | at N2: `a^* d^*` → `∅` | x0 at N0 → ? (Δ 10..13); x1 at N1 → y1 | 11 |
| 10 | 118 | L C→A | N0 a, N1 d, N2 a | at N4: `∅` → `i^*` | x0 at N0 → x0 − 10; x1 at N1 → x1 − 9; x2 at N2 → x2 + 3; z0 → 2 | 96 |

**Phase level, side L.** 347 phase starts (a change of a kind not seen in the last four), 210 kinds of change between consecutive starts, top 10 cover 40%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 72 | L A→C | N0 a, N1 d, N2 a |  | x0 at N0 → x0 + 10; x1 at N1 → x1 − 2; x2 at N2 → x2 − 2 | 142 |
| 2 | 12 | L A→A | N2 a, N3 d, N4 a, N7 d, M a, M a, M a | at M: `f^*` → `d^* a^* d^*` | x0 at N2 → x0 − 8; x1 at N3 → x1 − 1; x2 at N4 → x2 − 1; x3 at N7 → x3 + 3; x4 at M → x4 + 5; x5 at M → x5 − 6; x6 at M → x6 + 4; z0 → 38; z1 → 6; z2 → 2 | 3510 |
| 3 | 11 | L C→A | N0 a, N1 d, N2 a, N3 d, N4 a, N5 d, N7 d, M a, M d | at M: `∅` → `f^* a^* d^* a^*` | x0 at N0 → x0 − 18; x1 at N1 → x1 + 6; x2 at N2 → x2 + 22; x3 at N3 → x3 + 2; x4 at N4 → x4 − 10; x5 at N5 → x5 − 6; x6 at N7 → x6 − 6; x7 at M → x7 − 3; x8 at M → x8 − 3; z0 → 2; z1 → 6; z2 → 8; … | 1988 |
| 4 | 11 | L C→A | N0 a, N1 d, N2 a, N3 d, N4 a, N5 d, N6 a |  | x0 at N0 → x0 − 10; x1 at N1 → x1 + 2; x2 at N2 → ? (Δ 13..31); x3 at N3 → x3 − 6; x4 at N4 → ? (Δ -3..3); x5 at N5 → ? (Δ -3..6); x6 at N6 → ? (Δ 2..11) | 972, 1758 |
| 5 | 10 | L C→A | N0 a, N1 d, N2 a, N5 d, N6 a, N7 d, M a, M d, M d, M d, M a | at M: `a^* d^* a^* d^* a^* d^* a^*` → `i^* d^* a^* d^* a^* d^* a^* f^* a^* d^* i^*` | x0 at N0 → x0 − 10; x1 at N1 → x1 + 2; x2 at N2 → x2 + 20; x3 at N5 → x3 + 3; x4 at N6 → x4 − 1; x5 at N7 → x5 − 6; x6 at M → x6 + 6; x7 at M → x7 − 3; x8 at M → x8 − 24; x9 at M → x9 − 2; x10 at M → x10 + 11; z0 → 2; … | 10835 |
| 6 | 9 | L C→A | many M a, many M d, many N a, many N d | at M: `a^*` → `i^*` | z0 → 2 | 5340 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `6b` (block size and back symbol chosen by its probe), 490438 macro steps, about 10^6 machine steps, ended by budget. Each token is a run of one 6-cell block. 412 end visits (10^6 to 10^6 steps); 235 kinds of change, top 10 cover 22%.

Blocks: `a = 000111`, `b = 111111`, `c = 011011`, `d = 111011`, `e = 011111`, `f = 111000`, `g = 000000`, `h = 001111`, `i = 111110`, `j = 000011`, `k = 110000`, `l = 011110`, `m = 110011`, `n = 100011`, `o = 111100`, `p = 000001`, `q = 100000`, `r = 100111`, `s = 111001`, `t = 110110`, `u = 110111`, `v = 100001`, `w = 001100`, `x = 111101`, `y = 101111`, `z = 101101`

Last tape: `b^2 p^1 b^1 f^1 g^1 h^1 p^1 b^1 p^1 f^1 h^1 p^1 b^1 d^1 k^1 g^1 e^1 k^1 g^1 e^1 k^1 e^1 k^1 p^1 b^2 r^1 o^1 b^2 o^2 g^1 a^1 b^1 r^1 b^2 o^1 b^1 r^1 q^1 b^3 q^1 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 13 | L A→C | none | at N0: `q^* j^*` → `b^* g^*` | z0 → 2; z1 → 1 | 140 |
| 2 | 12 | R B→B | M t | at M: `∅` → `b^* u^*` | x0 at M → x0 − 2; z0 → 2; z1 → 1 | 598, 758, 918, … |
| 3 | 11 | R A→A | none | at M: `d^* c^*` → `b^* d^*` | z0 → 2; z1 → 2 | 7638, 7958, 8278, … |
| 4 | 11 | L A→A | none | at N0: `b^* g^*` → `n^* i^* j^*` | z0 → 1; z1 → 1; z2 → 1 | 228 |
| 5 | 10 | R A→A | M d | at M: `c^*` → `b^* d^*` | x0 at M → x0 − 1; z0 → 2; z1 → 2 | 7798, 8118, 8438, … |
| 6 | 8 | R D→D | none | at M: `x^* z^*` → `b^* x^*` | z0 → 2; z1 → 2 | 598, 918, 1238, … |
| 7 | 8 | R D→D | M x | at M: `z^*` → `b^* x^*` | x0 at M → x0 − 1; z0 → 2; z1 → 2 | 758, 1078, 1398, … |
| 8 | 6 | R A→A | M d | at M: `c^* b^*` → `b^* c^* b^* c^*` | x0 at M → x0 − 1; z0 → 1; z1 → 2; z2 → 1; z3 → 1 | 7686, 8326, 8966, … |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC` and `python3 tools/ruledraft/deepview.py 1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC`.
