# Draft rule table: `1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F06. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A binary counter whose digits are pairs of 10-blocks; the same table as 1RB0LC_1RC0RC (started in D, mirrored), where the tick is proved in Lean for every digit list. No halt to 2.2e691 steps (exact counter-level run).

**Why a rule table is or is not there yet.** At 10^9 steps the 19999 visits to the tape ends show 31 different kinds of change (7 of them first seen in the second half); the 10 most common cover only 100%. Changes stay near the ends (only 0% of visits reach the far half; median 6 words changed). The accelerated run (rleaccel_rec, setting 2b) reached about 10^8 steps; between its phase starts there are 24 kinds of change in 990 phases, a candidate phase map.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 20000 of 43672 visits (from step 274972534). **Verdict: scattered** (many kinds of change, none dominant). Kinds: 31 in 19999 consecutive same-side pairs; top 5 cover 97%, top 10 100%, kinds seen 3 or more times 100%. Cells not in repeated words: 0.1%.

Words: `a = 01`

Last tape (from the left): `11 a^865 0 a^6577 1 a^4685 0 a^2264 1 a^5413 000 a^619 1 a^9742 000 a^693 1 a^1928 000 a^1370 1 a^451 0 a^1196 1 a^609 0 a^1365 1 a^176 000 a^2333 1 a^915 0 a^283 1 a^457 0 a^269 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 9988 | L D→D | N1 a, N3 a | at N2: `000` → `0` | x0 at N1 → x0 + 1; x1 at N3 → x1 + 1 | 22, 30, 38, … |
| 2 | 4994 | L D→D | N1 a, N7 a | at N2: `0 a^* 1 a^* 000` → `000 a^* 1 a^* 0` | x0 at N1 → x0 + 1; x1 at N7 → x1 + 1; z0 → y0; z1 → y1 − 1 | 16414, 16438, 16462, … |
| 3 | 2486 | L D→D | N1 a, M a | at N2: `0 a^* 1 a^* 0 a^* 1 a^* 000` → `000 a^* 1 a^* 000 a^* 1 a^* 0` | x0 at N1 → x0 + 1; x1 at M → x1 + 1; z0 → y0; z1 → y1 − 1; z2 → y2; z3 → y3 − 1 | 28742, 28798, 28854, … |
| 4 | 1245 | L D→D | N1 a, M a | at N2: `0 a^* 1 a^* 0 a^* 1 a^* 0 a^* 1 a^* 000` → `000 a^* 1 a^* 000 a^* 1 a^* 000 a^* 1 a^* 0` | x0 at N1 → x0 + 1; x1 at M → x1 + 1; z0 → y0; z1 → y1 − 1; z2 → y2; z3 → y3 − 1; z4 → y4; z5 → y5 − 1 | 36390, 36510, 36630, … |
| 5 | 624 | L D→D | N1 a, M a | at N2: `0 a^* 1 a^* 0 a^* 1 a^* 0 a^* 1 a^* 0 a^* 1 a^* 000` → `000 a^* 1 a^* 000 a^* 1 a^* 000 a^* 1 a^* 000 a^* 1 a^* 0` | x0 at N1 → x0 + 1; x1 at M → x1 + 1; z0 → y0; z1 → y1 − 1; z2 → y2; z3 → y3 − 1; z4 → y4; z5 → y5 − 1; z6 → y6; z7 → y7 − 1 | 67274, 67522, 67770, … |
| 6 | 313 | L D→D | N1 a, M a | at N2: `0 a^* 1 a^* 0 a^* 1 a^* 0 a^* 1 a^* 0 a^* 1 a^* 0 a^* 1 a^* 000` → `000 a^* 1 a^* 000 a^* 1 a^* 000 a^* 1 a^* 000 a^* 1 a^* 000 a^* 1 a^* 0` | x0 at N1 → x0 + 1; x1 at M → x1 + 1; z0 → y0; z1 → y1 − 1; z2 → y2; z3 → y3 − 1; z4 → y4; z5 → y5 − 1; z6 → y6; z7 → y7 − 1; z8 → y8; z9 → y9 − 1 | 82698, 83202, 83706, … |
| 7 | 157 | L D→D | N1 a, M a | at N2: `0 a^* 1 a^* 0 a^* 1 a^* 0 a^* 1 a^* 0 a^* 1 a^* 0 a^* 1 a^* 0 a^* 1 a^* 000` → `000 a^* 1 a^* 000 a^* 1 a^* 000 a^* 1 a^* 000 a^* 1 a^* 000 a^* 1 a^* 000 a^* 1 a^* 0` | x0 at N1 → x0 + 1; x1 at M → x1 + 1; z0 → y0; z1 → y1 − 1; z2 → y2; z3 → y3 − 1; z4 → y4; z5 → y5 − 1; z6 → y6; z7 → y7 − 1; z8 → y8; z9 → y9 − 1; … | 95714, 96730, 97746, … |
| 8 | 78 | L D→D | N1 a, M a | at N2: `0 a^* 1 a^* 0 a^* 1 a^* 0 a^* 1 a^* 0 a^* 1 a^* 0 a^* 1 a^* 0 a^* 1 a^* 0 a^* 1 a^* 000` → `000 a^* 1 a^* 000 a^* 1 a^* 000 a^* 1 a^* 000 a^* 1 a^* 000 a^* 1 a^* 000 a^* 1 a^* 000 a^* 1 a^* 0` | x0 at N1 → x0 + 1; x1 at M → x1 + 1; z0 → y0; z1 → y1 − 1; z2 → y2; z3 → y3 − 1; z4 → y4; z5 → y5 − 1; z6 → y6; z7 → y7 − 1; z8 → y8; z9 → y9 − 1; … | 108482, 108502, 110522, … |
| 9 | 40 | L D→D | N1 a, M a | at N2: `0 a^* 1 a^* 0 a^* 1 a^* 0 a^* 1 a^* 0 a^* 1 a^* 0 a^* 1 a^* 0 a^* 1 a^* 0 a^* 1 a^* 0 a^* 1 a^* 000` → `000 a^* 1 a^* 000 a^* 1 a^* 000 a^* 1 a^* 000 a^* 1 a^* 000 a^* 1 a^* 000 a^* 1 a^* 000 a^* 1 a^* 000 a^* 1 a^* 0` | x0 at N1 → x0 + 1; x1 at M → x1 + 1; z0 → y0; z1 → y1 − 1; z2 → y2; z3 → y3 − 1; z4 → y4; z5 → y5 − 1; z6 → y6; z7 → y7 − 1; z8 → y8; z9 → y9 − 1; … | 120202, 124290, 128378, … |
| 10 | 18 | L D→D | N1 a, M a | at N2: `0 a^* 1 a^* 0 a^* 1 a^* 0 a^* 1 a^* 0 a^* 1 a^* 0 a^* 1 a^* 0 a^* 1 a^* 0 a^* 1 a^* 0 a^* 1 a^* 0 a^* 1 a^* 000` → `000 a^* 1 a^* 000 a^* 1 a^* 000 a^* 1 a^* 000 a^* 1 a^* 000 a^* 1 a^* 000 a^* 1 a^* 000 a^* 1 a^* 000 a^* 1 a^* 000 a^* 1 a^* 0` | x0 at N1 → x0 + 1; x1 at M → x1 + 1; z0 → y0; z1 → y1 − 1; z2 → y2; z3 → y3 − 1; z4 → y4; z5 → y5 − 1; z6 → y6; z7 → y7 − 1; z8 → y8; z9 → y9 − 1; … | 130674, 138858, 159958, … |

**Phase level, side L.** 4984 phase starts (a change of a kind not seen in the last four), 26 kinds of change between consecutive starts, top 10 cover 100%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 2485 | L D→D | N1 a, N3 a, N5 a, N7 a, M a, M a | at M: `000` → `0` | x0 at N1 → x0 + 4; x1 at N3 → x1 + 2; x2 at N5 → x2 − 2; x3 at N7 → x3 + 1; x4 at M → x4 − 1; x5 at M → x5 + 1 | 47312, 47480, 47648, … |
| 2 | 1237 | L D→D | N1 a, N3 a, N5 a, N7 a, M a, M a | at M: `0 a^* 1 a^* 000` → `000 a^* 1 a^* 0` | x0 at N1 → x0 + 4; x1 at N3 → x1 + 2; x2 at N5 → x2 − 2; x3 at N7 → x3 + 1; x4 at M → x4 − 1; x5 at M → x5 + 1; z0 → y0; z1 → y1 − 1 | 55248, 55592, 55936, … |
| 3 | 624 | L D→D | N1 a, N3 a, N5 a, N7 a, M a, M a | at M: `0 a^* 1 a^* 0 a^* 1 a^* 000` → `000 a^* 1 a^* 000 a^* 1 a^* 0` | x0 at N1 → x0 + 4; x1 at N3 → x1 + 2; x2 at N5 → x2 − 2; x3 at N7 → x3 + 1; x4 at M → x4 − 1; x5 at M → x5 + 1; z0 → y0; z1 → y1 − 1; z2 → y2; z3 → y3 − 1 | 87576, 88272, 88968, … |
| 4 | 313 | L D→D | N1 a, N3 a, N5 a, N7 a, M a, M a | at M: `0 a^* 1 a^* 0 a^* 1 a^* 0 a^* 1 a^* 000` → `000 a^* 1 a^* 000 a^* 1 a^* 000 a^* 1 a^* 0` | x0 at N1 → x0 + 4; x1 at N3 → x1 + 2; x2 at N5 → x2 − 2; x3 at N7 → x3 + 1; x4 at M → x4 − 1; x5 at M → x5 + 1; z0 → y0; z1 → y1 − 1; z2 → y2; z3 → y3 − 1; z4 → y4; z5 → y5 − 1 | 108272, 109672, 111072, … |
| 5 | 156 | L D→D | N1 a, N3 a, N5 a, N7 a, M a, M a | at M: `0 a^* 1 a^* 0 a^* 1 a^* 0 a^* 1 a^* 0 a^* 1 a^* 000` → `000 a^* 1 a^* 000 a^* 1 a^* 000 a^* 1 a^* 000 a^* 1 a^* 0` | x0 at N1 → x0 + 4; x1 at N3 → x1 + 2; x2 at N5 → x2 − 2; x3 at N7 → x3 + 1; x4 at M → x4 − 1; x5 at M → x5 + 1; z0 → y0; z1 → y1 − 1; z2 → y2; z3 → y3 − 1; z4 → y4; z5 → y5 − 1; … | 117092, 119900, 122708, … |
| 6 | 78 | L D→D | N1 a, N3 a, N5 a, N7 a, M a, M a | at M: `0 a^* 1 a^* 0 a^* 1 a^* 0 a^* 1 a^* 0 a^* 1 a^* 0 a^* 1 a^* 000` → `000 a^* 1 a^* 000 a^* 1 a^* 000 a^* 1 a^* 000 a^* 1 a^* 000 a^* 1 a^* 0` | x0 at N1 → x0 + 4; x1 at N3 → x1 + 2; x2 at N5 → x2 − 2; x3 at N7 → x3 + 1; x4 at M → x4 − 1; x5 at M → x5 + 1; z0 → y0; z1 → y1 − 1; z2 → y2; z3 → y3 − 1; z4 → y4; z5 → y5 − 1; … | 128696, 134320, 139940, … |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `2b` (block size and back symbol chosen by its probe), 279081 macro steps, about 10^8 machine steps, ended by budget. Each token is a run of one 2-cell block. 4000 end visits (10^7 to 10^8 steps); 30 kinds of change, top 10 cover 98%.

Blocks: `a = 01`, `b = 00`, `c = 10`, `d = 11`

Last tape: `a^94 b^1 c^302 d^1 a^2127 b^1 c^1942 d^1 a^1575 b^1 c^1994 d^1 a^275 b^1 c^1507 d^1 a^521 b^1 c^1520 d^1 a^132 b^2 c^2410 d^1 a^893 b^1 c^321 d^1 a^446 b^2 c^287 d^1 a^1067 b^1 a^94 b^1 c^29 d^1 a^103 b^1 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1360 | L C→C | N0 a, N1 b, N2 c |  | x0 at N0 → x0 + 1; x1 at N1 → x1 − 1; x2 at N2 → x2 + 1 | 14, 22, 30, … |
| 2 | 679 | L C→C | N0 a, N1 b, N4 a, N5 b, N6 c |  | x0 at N0 → x0 + 1; x1 at N1 → x1 + 1; x2 at N4 → x2 − 1; x3 at N5 → x3 − 1; x4 at N6 → x4 + 1 | 10782, 10806, 10830, … |
| 3 | 638 | L D→D | N0 c, N2 a | at N1: `b^*` → `∅` | x0 at N0 → x0 + 1; x1 at N2 → x1 + 1 | 14, 22, 30, … |
| 4 | 339 | L C→C | N0 a, N1 b, N4 a, N5 b, M a, M b, M c |  | x0 at N0 → x0 + 1; x1 at N1 → x1 + 1; x2 at N4 → x2 − 1; x3 at N5 → x3 + 1; x4 at M → x4 − 1; x5 at M → x5 − 1; x6 at M → x6 + 1 | 30798, 30854, 30910, … |
| 5 | 318 | L D→D | N0 c, N4 a | at N1: `a^* c^* b^*` → `b^* a^* c^*` | x0 at N0 → x0 + 1; x1 at N4 → x1 + 1; z0 → 1; z1 → ? (no small affine law); z2 → ? (no small affine law) | 24606, 24630, 24654, … |
| 6 | 169 | L C→C | N0 a, N1 b, N4 a, N5 b, M a, M b, M a, M b, M c |  | x0 at N0 → x0 + 1; x1 at N1 → x1 + 1; x2 at N4 → x2 − 1; x3 at N5 → x3 + 1; x4 at M → x4 − 1; x5 at M → x5 + 1; x6 at M → x6 − 1; x7 at M → x7 − 1; x8 at M → x8 + 1 | 37190, 37310, 37430, … |
| 7 | 160 | L D→D | N0 c, N6 a | at N1: `a^* c^* a^* c^* b^*` → `b^* a^* c^* b^* a^* c^*` | x0 at N0 → x0 + 1; x1 at N6 → x1 + 1; z0 → 1; z1 → ? (no small affine law); z2 → ? (no small affine law); z3 → 1; z4 → y2; z5 → y3 − 1 | 34826, 34882, 34938, … |
| 8 | 84 | L C→C | N0 a, N1 b, N4 a, N5 b, M a, M b, M a, M b, M a, M b, M c |  | x0 at N0 → x0 + 1; x1 at N1 → x1 + 1; x2 at N4 → x2 − 1; x3 at N5 → x3 + 1; x4 at M → x4 − 1; x5 at M → x5 + 1; x6 at M → x6 − 1; x7 at M → x7 + 1; x8 at M → x8 − 1; x9 at M → x9 − 1; x10 at M → x10 + 1 | 45550, 45798, 46046, … |

**Phase level, side L.** 991 phase starts, 24 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 336 | L C→C | N0 a, N2 c, N4 a, N6 c, M a, M b, M c |  | x0 at N0 → x0 + 4; x1 at N2 → x1 + 2; x2 at N4 → x2 − 2; x3 at N6 → x3 + 1; x4 at M → x4 − 1; x5 at M → x5 − 1; x6 at M → x6 + 1 | 43472, 43640, 43808, … |
| 2 | 167 | L C→C | N0 a, N2 c, N4 a, N6 c, M a, M b, M a, M b, M c |  | x0 at N0 → x0 + 4; x1 at N2 → x1 + 2; x2 at N4 → x2 − 2; x3 at N6 → x3 + 1; x4 at M → x4 − 1; x5 at M → x5 + 1; x6 at M → x6 − 1; x7 at M → x7 − 1; x8 at M → x8 + 1 | 60752, 61096, 61440, … |
| 3 | 158 | L D→D | N0 c, N2 a, N3 c, N5 a, N6 c, M a | at N7: `b^*` → `∅` | x0 at N0 → x0 + 4; x1 at N2 → x1 + 2; x2 at N3 → x2 − 2; x3 at N5 → x3 + 1; x4 at N6 → x4 − 1; x5 at M → x5 + 1 | 59596, 59764, 59932, … |
| 4 | 84 | L C→C | N0 a, N2 c, N4 a, N6 c, M a, M b, M a, M b, M a, M b, M c |  | x0 at N0 → x0 + 4; x1 at N2 → x1 + 2; x2 at N4 → x2 − 2; x3 at N6 → x3 + 1; x4 at M → x4 − 1; x5 at M → x5 + 1; x6 at M → x6 − 1; x7 at M → x7 + 1; x8 at M → x8 − 1; x9 at M → x9 − 1; x10 at M → x10 + 1 | 73496, 74192, 74712, … |
| 5 | 78 | L D→D | N0 c, N2 a, N3 c, N5 a, N6 c, M a | at N7: `a^* c^* b^*` → `b^* a^* c^*` | x0 at N0 → x0 + 4; x1 at N2 → x1 + 2; x2 at N3 → x2 − 2; x3 at N5 → x3 + 1; x4 at N6 → x4 − 1; x5 at M → x5 + 1; z0 → 1; z1 → y0; z2 → y1 − 1 | 69068, 69412, 69756, … |
| 6 | 77 | L C→C | many M a, many M b, many M c, many N a, many N c |  |  | 78192, 79592, 80992, … |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---` and `python3 tools/ruledraft/deepview.py 1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---`.
