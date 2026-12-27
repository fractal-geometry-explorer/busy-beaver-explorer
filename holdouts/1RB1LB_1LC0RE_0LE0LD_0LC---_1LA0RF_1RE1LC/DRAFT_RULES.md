# Draft rule table: `1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F09. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** Segments of the word 1110 with markers between them; a 00 marker walks through a segment, moving words from one side to the other, and restarts at the far left when done, while a counter right of the start gains a cell each time the run is 1.5 times older; macro rule not proved. Accelerated run: no halt in 8.41e22 steps.

**Why a rule table is or is not there yet.** At 10^9 steps the 19659 visits to the tape ends show 136 different kinds of change (26 of them first seen in the second half); the 10 most common cover only 93%. Changes stay near the ends (only 19% of visits reach the far half; median 3 words changed). The number of words on the tape keeps growing (1 → 16 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (rleaccel_rec, setting 4b) reached about 10^15 steps; between its phase starts there are 22 kinds of change in 24 phases.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 19661 of 19661 visits (from step 1). **Verdict: scattered** (many kinds of change, none dominant). Kinds: 136 in 19659 consecutive same-side pairs; top 5 cover 72%, top 10 93%, kinds seen 3 or more times 100%. Cells not in repeated words: 0.1%.

Words: `a = 0111`, `b = 1`

Last tape (from the left): `b^3 01 a^1501 010 b^2 a^2284 00 a^2059 010 b^2 a^1940 010 b^2 a^74 00 a^9`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 3912 | L A→B | N0 b | at N1: `∅` → `0 b^*` | x0 at N0 → x0 + 1; z0 → 2 | 14 |
| 2 | 2542 | L B→B | N5 a | at N1: `0 b^*` → `∅` | x0 at N5 → x0 + 1 | 59, 75, 91, … |
| 3 | 2538 | L B→A | N0 b, N2 a, N4 a | at N1: `01` → `∅` | x0 at N0 → x0 − 1; x1 at N2 → x1 − 1; x2 at N4 → x2 + 2 | 121, 153, 185, … |
| 4 | 2537 | L B→B | N1 a, N3 a | at N1: `∅` → `010 b^*` | x0 at N1 → x0 − 2; x1 at N3 → x1 + 1; z0 → 2 | 95, 111, 127, … |
| 5 | 2527 | L B→B | N3 a, N5 a | at N1: `010 b^*` → `01` | x0 at N3 → x0 − 2; x1 at N5 → x1 + 3 | 235, 283, 331, … |
| 6 | 1200 | L B→B | N1 a, N4 a, N6 a | at N1: `∅` → `010 b^*` | x0 at N1 → x0 − 1; x1 at N4 → x1 − 2; x2 at N6 → x2 + 2; z0 → 2 | 479, 815, 895, … |
| 7 | 1198 | L B→A | N0 b, N2 a, N5 a, N7 a | at N1: `01` → `∅` | x0 at N0 → x0 − 1; x1 at N2 → x1 + 1; x2 at N5 → x2 − 4; x3 at N7 → x3 + 4 | 1193, 1865, 2025, … |
| 8 | 691 | L B→B | N3 a, N6 a, F5 a | at N1: `0 b^*` → `∅` | x0 at N3 → x0 + 1; x1 at N6 → x1 − 2; x2 at F5 → x2 + 2 | 5099, 5515, 5931, … |
| 9 | 690 | L B→B | N3 a, N6 a, F5 a | at N1: `010 b^*` → `01` | x0 at N3 → x0 + 1; x1 at N6 → x1 − 6; x2 at F5 → x2 + 6 | 14731, 15979, 17227, … |
| 10 | 457 | L B→B | N3 a, N6 a, M a | at N1: `0 b^*` → `∅` | x0 at N3 → x0 + 1; x1 at N6 → x1 − 2; x2 at M → x2 + 2 | 12427, 12843, 13259, … |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `4b` (block size and back symbol chosen by its probe), 879556 macro steps, about 10^15 machine steps, ended by budget. Each token is a run of one 4-cell block. 620 end visits (10^10 to 10^15 steps); 196 kinds of change, top 10 cover 38%.

Blocks: `a = 1101`, `b = 0110`, `c = 1110`, `d = 1011`, `e = 0111`, `f = 0001`, `g = 1100`, `h = 0011`, `i = 1010`, `j = 0101`, `k = 1000`, `l = 0100`, `m = 0010`, `n = 1001`, `o = 0000`

Last tape: `h^1 d^2168030 i^1 a^9400472 b^1 c^822673 d^1 e^2014719 j^1 d^4144456 i^1 a^91723 b^1 c^25418 d^1 e^4354 j^1 d^795 k^1 c^1134 d^1 e^104 f^1 a^1 g^1`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 56 | L C→A | M d, M c | at N0: `∅` → `i^*` | x0 at M → x0 − 64; x1 at M → x1 + 64; z0 → 1 | 1719761868, 1720220588, 1720679308, … |
| 2 | 56 | L A→C | N1 c, M d, M c | at N0: `i^*` → `∅` | x0 at N1 → x0 + 2; x1 at M → x1 − 384; x2 at M → x2 + 384 | 10317194896, 10319947216, 10322699536, … |
| 3 | 30 | L E→A | N0 e, M a, F6 e | at N0: `∅` → `i^* d^*` | x0 at N0 → x0 − 1; x1 at M → x1 − 128; x2 at F6 → x2 + 128; z0 → 1; z1 → 1 | 1444648026, 1445565466, 1446482906, … |
| 4 | 27 | L A→E | N2 e, M a, F6 e | at N0: `i^* d^*` → `∅` | x0 at N2 → x0 + 3; x1 at M → x1 − 320; x2 at F6 → x2 + 320 | 3612766722, 3615060322, 3617353922, … |
| 5 | 27 | L B→B | N0 a, M e, F7 a |  | x0 at N0 → x0 + 2; x1 at M → x1 − 448; x2 at F7 → x2 + 448 | 5123898668, 5127109708, 5130320748, … |
| 6 | 10 | L C→A | N0 c, N2 d | at N0: `∅` → `i^*` | x0 at N0 → x0 − 1; x1 at N2 → x1 + 1; z0 → 1 | 60, 241644, 241724, … |
| 7 | 8 | L C→A | F6 c, F4 d | at N0: `∅` → `i^*` | x0 at F6 → ? (no small affine law); x1 at F4 → ? (Δ 16..256); z0 → 1 | 5579596, 5608236, 5942492, … |
| 8 | 8 | L C→A | N4 d, N6 c | at N0: `∅` → `i^*` | x0 at N4 → x0 − 4; x1 at N6 → x1 + 4; z0 → 1 | 2968588, 4563148, 4564908, … |

**Phase level, side L.** 25 phase starts, 22 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 2 | L B→E | none | at N0: `a^* b^* c^* d^* e^* j^* d^* i^* a^* b^* c^* d^* e^* f^* a^* b^* c^* d^* e^* f^* a^* g^*` → `e^* j^* d^* i^* a^* b^* c^* d^* e^* j^* d^* i^* a^* g^* e^* j^* d^* i^* a^* g^* e^*` | z0 → ? (1382104..4091015); z1 → 1; z2 → ? (822673..822674); z3 → 1; z4 → ? (2014720..2014721); z5 → 1; z6 → ? (4144453..4144454); z7 → 1; z8 → 91723; z9 → 1; z10 → ? (25418..25419); z11 → 1; … | 302542140027560, 431833499500604 |
| 2 | 2 | L E→B | none | at N0: `e^* j^* d^* i^* a^* b^* c^* d^* e^* j^* d^* i^* a^* g^* e^* j^* d^* i^* a^* g^* e^*` → `a^* b^* c^* d^* e^* j^* d^* i^* a^* b^* c^* d^* e^* f^* a^* b^* c^* d^* e^* f^* a^* g^*` | z0 → ? (2510818..6303293); z1 → 1; z2 → ? (822673..822674); z3 → 1; z4 → ? (2014718..2014719); z5 → 1; z6 → ? (4144454..4144455); z7 → 1; z8 → 91723; z9 → 1; z10 → 25419; z11 → 1; … | 346223273822316, 599635726073748 |
| 3 | 1 | L C→C | N0 c, N4 d, F4 d, F2 a, F0 e | at N5: `i^* a^* b^* c^* h^*` → `k^* c^* d^* e^* j^*` | x0 at N0 → x0 + 190; x1 at N4 → x1 − 35; x2 at F4 → x2 + 1806; x3 at F2 → x3 − 24; x4 at F0 → x4 + 24; z0 → 1; z1 → 34; z2 → 1; z3 → 4348; z4 → 1 | 3276019284 |
| 4 | 1 | L C→C | N0 c, N2 e, N6 c, F2 a, F0 e | at N3: `j^* d^* k^*` → `f^* a^* b^*` | x0 at N0 → x0 + 1816; x1 at N2 → x1 − 16; x2 at N6 → x2 + 25391; x3 at F2 → x3 − 16; x4 at F0 → x4 + 16; z0 → 1; z1 → 16; z2 → 1 | 23926691600 |
| 5 | 1 | L C→C | N0 c, N4 a, F2 a, F0 e | at N1: `d^* e^* f^*` → `h^* d^* i^*` | x0 at N0 → x0 + 13091; x1 at N4 → x1 + 91702; x2 at F2 → x2 − 32; x3 at F0 → x3 + 32; z0 → 1; z1 → 12; z2 → 1 | 73564336384 |
| 6 | 1 | L C→A | none | at N0: `c^* h^* d^* i^* a^* b^* c^* d^* e^* j^* d^* i^* a^* g^* e^*` → `d^* i^* a^* b^* c^* d^* e^* j^* d^* k^* c^* d^* e^* f^* a^* g^*` | z0 → 21158; z1 → 1; z2 → 91718; z3 → 1; z4 → 25425; z5 → 1; z6 → 4348; z7 → 1; z8 → 1815; z9 → 1; z10 → 120; z11 → 1; … | 2601825500 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC` and `python3 tools/ruledraft/deepview.py 1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC`.
