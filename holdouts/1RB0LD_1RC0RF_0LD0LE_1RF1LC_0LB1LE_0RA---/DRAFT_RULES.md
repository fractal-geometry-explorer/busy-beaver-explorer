# Draft rule table: `1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F06. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A nested counter on blocks of (010)^n: at every visit of the head to the left end the first block loses 4 copies and the i-th loses 3*4^(i-1); when the first runs out, a wall phase turns the second block into the new first one, and a period-4 cycle at the right end keeps adding blocks.

**Why a rule table is or is not there yet.** At 10^9 steps the 19998 visits to the tape ends show 99 different kinds of change (18 of them first seen in the second half); the 10 most common cover only 97%. Changes stay near the ends (only 3% of visits reach the far half; median 3 words changed). The accelerated run (rleaccel_rec, setting 3b) reached about 10^9 steps; between its phase starts there are 25 kinds of change in 995 phases, a candidate phase map.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 20000 of 22420 visits (from step 10395888). **Verdict: scattered** (many kinds of change, none dominant). Kinds: 99 in 19998 consecutive same-side pairs; top 5 cover 84%, top 10 97%, kinds seen 3 or more times 100%. Cells not in repeated words: 0.0%.

Words: `a = 010`, `b = 10`

Last tape (from the left): `b^2 a^7 b^6 0 a^57 011 b^2 0 a^998 b^2 0 a^149 b^2 0 a^3663 0110 a^2366 0 a^15116 0`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 4991 | R F→F | N1 a | at N2: `b^*` → `0` | x0 at N1 → x0 + 2 | 59, 107, 155, … |
| 2 | 4990 | R F→F | N1 a | at N3: `011 b^*` → `0110` | x0 at N1 → x0 + 2 | 35, 83, 131, … |
| 3 | 4986 | R F→F | N3 a, N1 a | at N2: `0` → `011 b^*` | x0 at N3 → x0 − 2; x1 at N1 → x1 + 1; z0 → 2 | 79, 127, 175, … |
| 4 | 929 | R F→F | N5 a, N1 a | at N4: `0 a^* 0110` → `011 b^* a^* b^*` | x0 at N5 → x0 − 2; x1 at N1 → x1 + 1; z0 → 2; z1 → y0; z2 → 2 | 6187, 6331, 6475, … |
| 5 | 928 | R F→F | N1 a | at N4: `b^* a^* 0110` → `0 a^* b^*` | x0 at N1 → x0 + 1; z0 → y1 + 1; z1 → 2 | 6287, 6431, 6575, … |
| 6 | 927 | R F→F | N1 a | at N5: `011 b^* a^* 0110` → `0110 a^* b^*` | x0 at N1 → x0 + 1; z0 → y1 + 1; z1 → 2 | 6215, 6359, 6503, … |
| 7 | 640 | R F→F | N4 b, N1 a | at N3: `a^* 0110` → `0 a^* b^*` | x0 at N4 → x0 − 2; x1 at N1 → x1 + 1; z0 → y0 + 1; z1 → 2 | 12335, 12407, 12479, … |
| 8 | 464 | R F→F | N6 b, N1 a | at N5: `a^* 0110 a^* 0110` → `0 a^* b^* a^* b^*` | x0 at N6 → x0 − 2; x1 at N1 → x1 + 1; z0 → y0 + 1; z1 → 2; z2 → y1; z3 → 2 | 17651, 17915, 18179, … |
| 9 | 320 | R F→F | N6 a, N1 a | at N5: `b^* 0 a^* 0110` → `011 b^* a^* b^*` | x0 at N6 → x0 − 2; x1 at N1 → x1 + 1; z0 → 4; z1 → y1; z2 → 2 | 12389, 12533, 12677, … |
| 10 | 174 | R F→F | M a, N1 a | at N7: `b^* 0 a^* 0110 a^* 0110` → `011 b^* a^* b^* a^* b^*` | x0 at M → x0 − 2; x1 at N1 → x1 + 1; z0 → 4; z1 → y1; z2 → 2; z3 → y2; z4 → 2 | 25505, 27617, 28673, … |

**Phase level, side R.** 4975 phase starts (a change of a kind not seen in the last four), 77 kinds of change between consecutive starts, top 10 cover 92%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 925 | R F→F | N3 a, N1 a | at N5: `011 b^*` → `0110` | x0 at N3 → x0 − 1; x1 at N1 → x1 + 6 | 12772, 13492, 14212, … |
| 2 | 924 | R F→F | N5 a, N3 a, N1 a | at N4: `0` → `011 b^*` | x0 at N5 → x0 − 2; x1 at N3 → x1 − 2; x2 at N1 → x2 + 6; z0 → 2 | 13320, 14040, 14760, … |
| 3 | 923 | R F→F | N3 a, N1 a | at N4: `b^*` → `0` | x0 at N3 → x0 − 1; x1 at N1 → x1 + 6 | 13132, 13852, 14572, … |
| 4 | 636 | R F→F | N4 b, N3 a, N1 a | at N3: `∅` → `0` | x0 at N4 → x0 − 2; x1 at N3 → x1 − 1; x2 at N1 → x2 + 6 | 12772, 13132, 13492, … |
| 5 | 464 | R F→F | N6 b, N3 a, N1 a | at N5: `a^* 0110` → `0 a^* b^*` | x0 at N6 → x0 − 2; x1 at N3 → x1 − 2; x2 at N1 → x2 + 6; z0 → y0 + 1; z1 → 2 | 22168, 23584, 25000, … |
| 6 | 318 | R F→F | N6 a, N3 a, N1 a | at N5: `b^* 0` → `011 b^*` | x0 at N6 → x0 − 2; x1 at N3 → x1 − 2; x2 at N1 → x2 + 6; z0 → 4 | 13330, 14050, 14770, … |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `3b` (block size and back symbol chosen by its probe), 203636 macro steps, about 10^9 machine steps, ended by budget. Each token is a run of one 3-cell block. 4000 end visits (10^9 to 10^9 steps); 32 kinds of change, top 10 cover 93%.

Blocks: `a = 010`, `b = 101`, `c = 001`, `d = 110`, `e = 011`, `f = 000`, `g = 100`, `h = 111`

Last tape: `b^1 c^2 d^1 b^1 a^1 b^1 a^1 g^44 h^1 a^1 b^1 c^945 a^1 b^1 a^1 b^1 a^1 g^3011 h^1 a^1 c^24331 g^983`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 836 | R F→F | N2 g, N0 a | at N1: `b^*` → `∅` | x0 at N2 → x0 + 1; x1 at N0 → x1 + 1 | 156499, 156547, 156595, … |
| 2 | 836 | R F→F | N1 g, N0 a | at N0: `∅` → `h^*` | x0 at N1 → x0 − 2; x1 at N0 → x1 + 2; z0 → 1 | 156519, 156567, 156615, … |
| 3 | 836 | R F→F | N0 a | at N1: `h^*` → `d^*` | x0 at N0 → x0 + 1; z0 → 1 | 156523, 156571, 156619, … |
| 4 | 209 | R F→F | N0 a | at N3: `a^* g^* d^*` → `f^* g^* b^*` | x0 at N0 → x0 + 2; z0 → 1; z1 → ? (no small affine law); z2 → 1 | 166567, 166711, 166855, … |
| 5 | 209 | R F→F | N4 c, N0 a | at N3: `f^* g^* d^*` → `d^* g^* b^*` | x0 at N4 → x0 − 1; x1 at N0 → x1 + 2; z0 → 1; z1 → ? (no small affine law); z2 → 1 | 166611, 166755, 166899, … |
| 6 | 209 | R F→F | N0 a | at N3: `d^* g^* d^*` → `g^* b^*` | x0 at N0 → x0 + 2; z0 → ? (no small affine law); z1 → 1 | 166639, 166783, 166927, … |
| 7 | 164 | R A→A | N0 g | at N1: `d^*` → `∅` | x0 at N0 → x0 + 2 | 35, 83, 131, … |
| 8 | 163 | R A→A | N0 g | at N1: `a^*` → `f^*` | x0 at N0 → x0 + 1; z0 → 1 | 59, 107, 155, … |

**Phase level, side R.** 996 phase starts, 25 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 209 | R F→F | N2 g, N0 a | at N3: `d^*` → `∅` | x0 at N2 → x0 − 1; x1 at N0 → x1 + 6 | 636468, 637188, 637908, … |
| 2 | 208 | R F→F | N2 g, N0 a | at N3: `a^*` → `f^*` | x0 at N2 → x0 − 2; x1 at N0 → x1 + 6; z0 → 1 | 636828, 637548, 638268, … |
| 3 | 208 | R F→F | N4 c, N2 g, N0 a | at N3: `f^*` → `d^*` | x0 at N4 → x0 − 1; x1 at N2 → x1 − 1; x2 at N0 → x2 + 6; z0 → 1 | 637016, 637736, 638456, … |
| 4 | 104 | R F→F | N2 g, N0 a | at N4: `b^* c^*` → `c^* a^*` | x0 at N2 → x0 − 2; x1 at N0 → x1 + 6; z0 → 1/4·x0 + 3072; z1 → 1 | 664440, 665856, 667272, … |
| 5 | 81 | R A→A | N2 c, N0 g | at N3: `b^*` → `∅` | x0 at N2 → x0 − 1; x1 at N0 → x1 + 6 | 197092, 197452, 197812, … |
| 6 | 51 | R F→F | N6 g, N2 g, N0 a | at N5: `b^* a^* c^*` → `h^* a^* b^* c^* a^*` | x0 at N6 → x0 − 1; x1 at N2 → x1 − 2; x2 at N0 → x2 + 6; z0 → 1; z1 → 1; z2 → 1; z3 → ? (no small affine law); z4 → 1 | 665166, 667998, 670830, … |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---` and `python3 tools/ruledraft/deepview.py 1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---`.

## Visit rules proved in Lean

`lean/VisitRules.lean` (generated by `tools/ruledraft/autoprove.py`): 3 rules, each for every value of its variables and any tape beyond its window; together they apply to 4990 of the 19998 observed consecutive visits.

- `visit_R_1` (2493 visits): `L (10)^v4+2 (010)^v3+2 0 (010)^v1+2 F> 0 0^inf` → `L (10)^v4+2 (010)^v3 0 1 1 1 0 1 0 (010)^v1+3 F> 0 0^inf`
- `visit_R_2` (928 visits): `L 0 1 1 0 (010)^v3+2 0 (010)^v1+2 F> 0 0^inf` → `L 0 1 1 0 (010)^v3 0 1 1 1 0 1 0 (010)^v1+3 F> 0 0^inf`
- `visit_R_3` (1569 visits): `L 0 (010)^v3+2 0 (010)^v1+2 F> 0 0^inf` → `L 0 (010)^v3 0 1 1 1 0 1 0 (010)^v1+3 F> 0 0^inf`
