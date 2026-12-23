# Draft rule table: `1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F10. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A marker walks left through groups 110, turning each group it passes into three at the right end; when it is used up, a carry turns the tail of q groups into about 5q/4 (q = 4k + r: 5k or 5k + 3), a Collatz-like map; exact hybrid simulation to 3.2e12 steps without a halt. Accelerated run: no halt in 6.87e934 steps.

**Why a rule table is or is not there yet.** At 10^9 steps the visits to the tape ends follow 73 kinds of change, and the 10 most common cover 99% of them, so the run inside a phase is a short rule table (below). A visit often changes the tape far from the end the head came from (35% of visits change a word in the far half; median 2 words changed, 90th percentile 2): the interior is rewritten all the time, as in a gas of moving defects, not only at the ends. The number of words on the tape keeps growing (1 → 13322 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (rleaccel_rec, setting 3b) reached about 10^76 steps; between its phase starts there are 22 kinds of change in 22 phases.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 6758 of 15284 visits (from step 1). **Verdict: mostly** (a short table covers most of the run, with rare exceptions). Kinds: 73 in 6756 consecutive same-side pairs; top 5 cover 98%, top 10 99%, kinds seen 3 or more times 99%. Cells not in repeated words: 32.8%.

Words: `a = 101`, `b = 1`

Last tape (from the left): `a^43 b^5 0 b^2 0 b^2 0 b^2 0 b^2 0 b^2 0 b^2 0 b^2 0 b^2 0 b^2 0 b^2 0 b^2 0 b^2 0 b^2 0 b^2 0 b^2 0 b^2 0 b^2 0 b^2 0 b^2 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 3289 | R C→C | M b, N0 b | at N0: `∅` → `0 b^* 0 b^*` | x0 at M → x0 − 3; x1 at N0 → x1 − 1; z0 → 2; z1 → 3 | 73, 103, 133, … |
| 2 | 3286 | R C→C | M b, M b |  | x0 at M → x0 + 4; x1 at M → x1 − 1 | 63, 93, 123, … |
| 3 | 18 | L A→D | none | at N0: `b^* 0 b^* 0 b^* 0` → `a^*` | z0 → 4 | 46 |
| 4 | 18 | L D→E | N1 b | at N0: `a^*` → `b^* 00 b^* 0 b^* 0 b^* 0` | x0 at N1 → x0 + 1; z0 → 2; z1 → 2; z2 → 2; z3 → 3 | 45 |
| 5 | 14 | L E→A | N0 b, N6 b, M b | at N1: `00` → `0` | x0 at N0 → x0 + 1; x1 at N6 → x1 − 1; x2 at M → x2 + 1 | 52 |
| 6 | 10 | R C→C | F1 b, N0 b | at N0: `∅` → `0 b^* 0 b^*` | x0 at F1 → x0 − 3; x1 at N0 → x1 − 1; z0 → 2; z1 → 3 | 83, 113, 143, … |
| 7 | 8 | R F→C | N0 b | at N0: `∅` → `0 b^*` | x0 at N0 → x0 − 1; z0 → 3 | 13 |
| 8 | 8 | R C→C | N4 b, N2 b |  | x0 at N4 → x0 + 4; x1 at N2 → x1 − 1 | 33 |
| 9 | 8 | R C→C | N4 b, N0 b | at N0: `∅` → `0 b^* 0 b^*` | x0 at N4 → x0 − 3; x1 at N0 → x1 − 1; z0 → 2; z1 → 3 | 43 |
| 10 | 7 | L D→E | N1 b | at N0: `a^*` → `b^* 00 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0` | x0 at N1 → x0 + 1; z0 → 2; z1 → 2; z2 → 2; z3 → 3; z4 → 2; z5 → 2; z6 → 2; z7 → 2; z8 → 2; z9 → 2; z10 → 2 | 45 |

**Phase level, side R.** 15 phase starts (a change of a kind not seen in the last four), 14 kinds of change between consecutive starts, top 10 cover 71%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1 | R C→C | F0 a, N0 b | at N0: `∅` → `0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^*` | x0 at F0 → x0 − 1; x1 at N0 → x1 − 1; z0 → 2; z1 → 2; z2 → 3; z3 → 2; z4 → 2; z5 → 2; z6 → 2; z7 → 2; z8 → 2; z9 → 2; … | 2363 |
| 2 | 1 | R C→C | F0 a, F1 b, M b, N0 b | at N0: `∅` → `0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^*` | x0 at F0 → x0 + 3; x1 at F1 → x1 + 2; x2 at M → x2 − 1; x3 at N0 → x3 − 1; z0 → 2; z1 → 2; z2 → 2; z3 → 2; z4 → 2; z5 → 2; z6 → 2; z7 → 2; … | 11905 |
| 3 | 1 | R C→C | F0 a, F1 b, M b, N0 b | at N0: `∅` → `0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^*` | x0 at F0 → x0 − 1; x1 at F1 → x1 + 1; x2 at M → x2 − 1; x3 at N0 → x3 − 1; z0 → 2; z1 → 2; z2 → 2; z3 → 2; z4 → 2; z5 → 2; z6 → 2; z7 → 2; … | 62618 |
| 4 | 1 | R C→C | F0 a, F1 b, M b, M b, M b, M b, N0 b | at N0: `∅` → `0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^*` | x0 at F0 → x0 − 2; x1 at F1 → x1 − 3; x2 at M → x2 + 4; x3 at M → x3 + 1; x4 at M → x4 + 1; x5 at M → x5 + 4; x6 at N0 → x6 − 1; z0 → 2; z1 → 2; z2 → 2; z3 → 2; z4 → 2; … | 63090 |
| 5 | 1 | R C→C | F0 a, F1 b, M b, M b, M b, M b, M b, M b, M b | at M: `0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^*` → `∅` | x0 at F0 → x0 + 41; x1 at F1 → x1 + 3; x2 at M → x2 − 4; x3 at M → x3 − 1; x4 at M → x4 + 1; x5 at M → x5 − 1; x6 at M → x6 − 4; x7 at M → x7 + 1; x8 at M → x8 + 1 | 98611 |
| 6 | 1 | R C→C | M b, M b, N0 b | at N0: `∅` → `0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^*` | x0 at M → x0 + 4; x1 at M → x1 − 1; x2 at N0 → x2 − 1; z0 → 2; z1 → 2; z2 → 2; z3 → 2; z4 → 2; z5 → 2; z6 → 2; z7 → 2; z8 → 2; … | 549553 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `3b` (block size and back symbol chosen by its probe), 744555 macro steps, about 10^76 machine steps, ended by budget. Each token is a run of one 3-cell block. 1240 end visits (10^22 to 10^76 steps); 187 kinds of change, top 10 cover 50%.

Blocks: `a = 010`, `b = 110`, `c = 111`, `d = 011`, `e = 101`, `f = 100`, `g = 001`

Last tape: `g^1 d^43 c^1 e^27 c^1 b^60 c^1 d^74 e^356 c^1 b^1568 c^2 d^1439 c^1 e^1071 b^23526 c^2 d^39669 c^1 e^37834 c^1 b^636780 c^2 d^258420 c^1 e^337282 b^6643083 c^2 d^2884044 e^1491119 b^11576228 c^2 d^59380944 c^1 e^124757491 b^29586840 c^1 d^29742676 c^1 e^113157507 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 79 | L E→E | N0 e | at N0: `∅` → `f^* c^* d^*` | x0 at N0 → x0 − 4; z0 → 1; z1 → 1; z2 → 3 | 55 |
| 2 | 78 | L D→A | N0 d | at N0: `∅` → `b^* c^*` | x0 at N0 → x0 − 4; z0 → 4; z1 → 1 | 47 |
| 3 | 73 | R A→A | N0 b | at N1: `c^*` → `∅` | x0 at N0 → x0 + 2 | 43, 73, 3246828629463, … |
| 4 | 62 | L E→C | N2 d | at N0: `f^*` → `e^* b^*` | x0 at N2 → x0 − 4; z0 → 4; z1 → 2 | 133 |
| 5 | 61 | R B→B | N0 e | at N1: `c^*` → `∅` | x0 at N0 → x0 + 2 | 43, 73, 10800167562973, … |
| 6 | 61 | L A→E | N0 b | at N0: `∅` → `e^*` | x0 at N0 → x0 − 5; z0 → 6 | 97 |
| 7 | 59 | L C→D | N0 e | at N0: `∅` → `d^*` | x0 at N0 → x0 − 5; z0 → 6 | 97 |
| 8 | 53 | R A→A | N1 d, N0 b | at N0: `∅` → `a^*` | x0 at N1 → x0 − 1; x1 at N0 → x1 + 1; z0 → 1 | 3246828629483, 7324652160833, 144053386772813, … |

**Phase level, side R.** 23 phase starts, 22 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1 | R B→B | N3 e, N2 b, N0 e | at N2: `∅` → `c^*` | x0 at N3 → x0 − 281161636331; x1 at N2 → x1 + 908516896041; x2 at N0 → x2 + 2096264505765; z0 → 1 | ~1e25 |
| 2 | 1 | R B→B | M d, N4 e, N2 b, N0 e | at M: `c^* e^* c^* b^* c^* d^* c^* e^* b^* c^* d^*` → `e^* c^* b^* c^* d^* e^* b^* c^* d^* c^*` | x0 at M → x0 − 3123258521; x1 at N4 → x1 + 948392611618; x2 at N2 → x2 + 2205445083276; x3 at N0 → x3 − 2858192892308; z0 → 5152760803; z1 → 1; z2 → 25468341699; z3 → 2; z4 → 18714927286; z5 → 225292104370; z6 → 76024072285; z7 → 1; … | ~1e25 |
| 3 | 1 | R B→B | N1 c, N0 e | at F0: `a^* b^* c^* d^* e^* c^* b^* c^* d^* c^* e^* c^* b^* c^* d^* e^* c^* b^* c^* d^* e^* b^* c^* d^* c^* e^* c^* b^* c^* d^* c^* e^* c^* b^* c^* d^* c^* e^* b^* c^* d^* c^* e^* c^* b^* c^* d^* c^* e^* c^* b^* c^* d^* c^* e^* c^* b^* c^* d^* e^* c^* b^* c^* d^* e^* b^* c^* d^* c^* e^* c^* b^*` → `g^* d^* c^* e^* c^* b^* c^* d^* c^* e^* c^* b^* c^* d^* c^* e^* c^* b^* c^* d^* e^* b^* c^* d^* c^* e^* c^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* c^* e^* c^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* c^* e^* c^* b^* c^* d^* e^* b^* c^* d^* e^* c^* b^* c^* d^* c^* e^* b^* c^* d^* e^* c^* b^* c^* d^*` | x0 at N1 → x0 − 1; x1 at N0 → x1 + 27520982554397; z0 → 1; z1 → 43; z2 → 1; z3 → 42; z4 → 1; z5 → 5; z6 → 2; z7 → 51; z8 → 1; z9 → 171; … | ~1e27 |
| 4 | 1 | R B→C | M d, M e | at M: `c^* b^* c^* d^* c^* e^* b^* c^* d^* e^* c^* b^* c^* d^* c^* e^*` → `b^* c^* d^* e^* c^* b^* c^* d^* e^* b^* c^* d^*` | x0 at M → x0 − 10027413706; x1 at M → x1 − 6909279723; z0 → 92865660931; z1 → 1; z2 → 198539799183; z3 → 285459258582; z4 → 1; z5 → 2594807821758; z6 → 2; z7 → 1641316607256; z8 → 52614976082209; z9 → 8078316214408; … | ~1e28 |
| 5 | 1 | R C→B | M e | at M: `b^* c^* d^* c^* e^* c^* b^* c^* d^* e^* b^* c^* d^* e^* b^* c^* d^* e^* c^* b^* c^* d^* e^* b^* c^* d^*` → `c^* b^* c^* d^* e^* c^* b^* c^* d^* e^* b^* c^* d^* c^* e^* c^* b^* c^* d^* e^* b^* c^* d^* c^* e^*` | x0 at M → x0 − 324935655; z0 → 1; z1 → 34014837; z2 → 2; z3 → 3328401247; z4 → 13166722205; z5 → 1; z6 → 8944275269; z7 → 2; z8 → 26799614513; z9 → 17630813859; z10 → 130153019041; … | ~1e29 |
| 6 | 1 | R B→C | many M b, many M c, many M d, many M e | at M: `e^* c^* b^* c^* d^* e^* c^* b^* c^* d^* e^* b^* c^* d^* c^* e^* c^* b^* c^* d^* e^* b^* c^* d^* c^* e^*` → `c^* e^* c^* b^* c^* d^* e^* c^* b^* c^* d^* c^* e^* b^* c^* d^* c^* e^* b^* c^* d^* e^* c^* b^* c^* d^*` | z0 → 1; z1 → 6164972809; z2 → 1; z3 → 2542730509; z4 → 1; z5 → 41872181869; z6 → 103066955588; z7 → 1; z8 → 278679608623; z9 → 1; z10 → 493227864978; z11 → 1; … | ~1e29 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA` and `python3 tools/ruledraft/deepview.py 1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA`.
