# Draft rule table: `1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F07. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** The tape has a left part (100)^N, crossed by proved shift rules, and a right part of blocks 1^(6k+1) separated by 00, sorted into levels k = 1, 2, 3, ... with fewer blocks at each higher level: a counter-like hierarchy whose carry rule is not known.

**Why a rule table is or is not there yet.** At 10^9 steps the 9986 visits to the tape ends show 245 different kinds of change (40 of them first seen in the second half); the 10 most common cover only 97%. A visit often changes the tape far from the end the head came from (99% of visits change a word in the far half; median 2 words changed, 90th percentile 7): the interior is rewritten all the time, as in a gas of moving defects, not only at the ends. The number of words on the tape keeps growing (1 → 6556 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (rleaccel_rec, setting 6b) reached about 10^7 steps; between its phase starts there are 33 kinds of change in 38 phases.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 9988 of 9988 visits (from step 1). **Verdict: scattered** (many kinds of change, none dominant). Kinds: 245 in 9986 consecutive same-side pairs; top 5 cover 95%, top 10 97%, kinds seen 3 or more times 98%. Cells not in repeated words: 5.4%.

Words: `a = 10`, `b = 101011010`, `c = 101`, `d = 1`, `e = 111110011`, `f = 100`

Last tape (from the left): `c^70 0 d^2 0 a^3 d^2 0 a^3 d^2 0 a^3 d^2 0 a^3 d^2 0 a^3 d^2 0 a^3 d^2 0 a^3 d^2 0 a^3 d^2 0 a^3 d^2 0 a^3 d^2 0 a^3 d^2 0 a^3 d^2 0 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 6317 | L E→E | N0 c, M d |  | x0 at N0 → x0 + 2; x1 at M → x1 − 3 | 307, 391, 547, … |
| 2 | 1526 | L E→E | N0 c | at M: `d^*` → `∅` | x0 at N0 → x0 + 2 | 1183, 1375, 1663, … |
| 3 | 1485 | L E→E | N0 c, M a, M a, M d | at M: `0 d^* 0` → `∅` | x0 at N0 → x0 + 2; x1 at M → x1 + 1; x2 at M → x2 + 1; x3 at M → x3 − 3 | 1337, 1421, 1505, … |
| 4 | 111 | L E→E | N0 c, F1 d |  | x0 at N0 → x0 + 2; x1 at F1 → x1 − 3 | 475, 691, 715, … |
| 5 | 77 | L E→E | N0 c, M a, M d | at M: `d^* 0` → `∅` | x0 at N0 → x0 + 2; x1 at M → x1 + 1; x2 at M → x2 − 2 | 403, 739, 1459, … |
| 6 | 50 | L E→E | N0 c, F7 d |  | x0 at N0 → x0 + 2; x1 at F7 → x1 − 3 | 979, 1003, 1027, … |
| 7 | 34 | L E→E | N0 c, M a, M d | at M: `0 d^* 0 d^* 010` → `d^* 0 a^*` | x0 at N0 → x0 + 2; x1 at M → x1 + 1; x2 at M → x2 − 3; z0 → 2; z1 → 2 | 389, 1601, 1925, … |
| 8 | 30 | L E→E | N0 c, M a | at M: `0 d^* 0 d^* 0 a^* d^*` → `d^* 0 a^*` | x0 at N0 → x0 + 2; x1 at M → x1 + 1; z0 → 2; z1 → y2 + 1 | 749, 857, 965, … |
| 9 | 24 | R A→A | none | at N2: `00 d^* 0010` → `0100 d^* 0` | z0 → y0 + 4 | 59, 83, 95, … |
| 10 | 20 | L D→E | none | at N0: `d^* 0` → `10 d^* 00` | z0 → 2 | 16 |

**Phase level, side L.** 1325 phase starts (a change of a kind not seen in the last four), 85 kinds of change between consecutive starts, top 10 cover 94%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1156 | L E→E | N0 c, M a, M d, M a, M d | at M: `d^* 0 d^* 0` → `∅` | x0 at N0 → x0 + 2/3·x2 + 2; x1 at M → x1 + 1; x2 at M → 2; x3 at M → x3 + 1; x4 at M → x4 − 3 | 10360, 15861, 17102, … |
| 2 | 48 | L E→E | N0 c, M a, M d | at M: `d^* 0` → `∅` | x0 at N0 → x0 + 2/3·x2 − 2/3; x1 at M → x1 + 1; x2 at M → 2 | 7149, 10821, 21995, … |
| 3 | 15 | L E→E | N0 c, M a, M d, M d | at M: `d^* 0 d^* 0 a^* d^* 0 d^* 0 d^* 010` → `a^* d^* 0 a^*` | x0 at N0 → x0 + 2/3·x2 + 4; x1 at M → x1 + 1; x2 at M → 2; x3 at M → x3 − 3; z0 → y2 + 2; z1 → 2; z2 → 2 | 5856, 57052, 57710, … |
| 4 | 9 | L E→E | N0 c, M a, M d, M d | at M: `d^* 0 d^* 010` → `a^*` | x0 at N0 → x0 + 2/3·x2 + 2; x1 at M → x1 + 1; x2 at M → 2; x3 at M → x3 − 3; z0 → 2 | 44963, 53493, 74253, … |
| 5 | 4 | L E→E | N0 c, M d, F1 d |  | x0 at N0 → ? (Δ 6..32); x1 at M → 2; x2 at F1 → x2 − 3 | 1857, 29869, 572527, … |
| 6 | 3 | L E→E | N0 c | at M: `010 d^* 0` → `0 a^*` | x0 at N0 → ? (Δ 8..24); z0 → 2 | 3580, 74648, 1023204 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `6b` (block size and back symbol chosen by its probe), 1137864 macro steps, about 10^7 machine steps, ended by budget. Each token is a run of one 6-cell block. 429 end visits (10^6 to 10^7 steps); 111 kinds of change, top 10 cover 46%.

Blocks: `a = 011011`, `b = 011010`, `c = 101101`, `d = 010101`, `e = 101010`, `f = 110101`, `g = 010110`, `h = 101011`, `i = 010111`, `j = 111111`, `k = 111011`, `l = 111110`, `m = 110110`, `n = 101111`, `o = 100000`, `p = 010011`, `q = 011111`, `r = 011110`, `s = 010100`, `t = 101110`, `u = 001101`, `v = 011100`, `w = 010010`, `x = 111001`, `y = 001111`, `z = 001001`

Last tape: `c^86 e^1 f^1 g^1 e^1 f^1 g^1 e^1 f^1 g^1 e^1 f^1 g^1 e^1 f^1 g^1 e^1 f^1 g^1 e^1 f^1 g^1 e^1 f^1 g^1 e^1 f^1 g^1 e^1 f^1 g^1 e^1 f^1 g^1 e^1 f^1 g^1 e^1 f^1 g^1 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 46 | L E→E | N0 a | at M: `j^*` → `∅` | x0 at N0 → x0 + 2 | 16814, 17414, 17918, … |
| 2 | 35 | L C→C | N0 c | at M: `j^*` → `∅` | x0 at N0 → x0 + 2 | 21518, 22118, 22622, … |
| 3 | 21 | L E→E | N0 a, M j |  | x0 at N0 → x0 + 2; x1 at M → x1 − 1 | 20366, 21854, 21950, … |
| 4 | 20 | L D→D | N0 m | at M: `j^*` → `∅` | x0 at N0 → x0 + 2 | 18542, 19646, 20750, … |
| 5 | 18 | L D→D | N0 m, M j |  | x0 at N0 → x0 + 2; x1 at M → x1 − 1 | 21638, 22310, 23078, … |
| 6 | 17 | L E→E | N0 a | at M: `i^* k^*` → `p^*` | x0 at N0 → x0 + 2; z0 → 1 | 16910, 18014, 19118, … |
| 7 | 16 | L C→C | N0 c, M j |  | x0 at N0 → x0 + 2; x1 at M → x1 − 1 | 24902, 25670, 26534, … |
| 8 | 8 | L E→E | N0 a, M d, M e, M j | at M: `p^* b^*` → `∅` | x0 at N0 → x0 + 2; x1 at M → x1 + 1; x2 at M → x2 + 1; x3 at M → x3 − 1 | 17328, 18432, 22512, … |

**Phase level, side L.** 39 phase starts, 33 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 3 | L D→D | N0 m, M j | at M: `q^* j^* c^*` → `g^*` | x0 at N0 → x0 + 8; x1 at M → x1 − 1; z0 → 1 | 149154, 154914, 160674 |
| 2 | 2 | L E→E | N0 a, M j | at M: `q^* j^* c^*` → `g^*` | x0 at N0 → x0 + 8; x1 at M → x1 − 1; z0 → 1 | 114114, 119586 |
| 3 | 2 | L C→C | N0 c, M d, M e, M j | at M: `i^* j^* k^* b^*` → `∅` | x0 at N0 → x0 + 8; x1 at M → x1 + 1; x2 at M → x2 + 1; x3 at M → x3 − 1 | 123426, 129186 |
| 4 | 2 | L D→D | N0 m, M e, M j | at M: `h^* j^* c^* e^* h^*` → `f^* d^* q^*` | x0 at N0 → x0 + 6; x1 at M → x1 + 1; x2 at M → x2 − 1; z0 → 1; z1 → 4; z2 → 1 | 113932, 118252 |
| 5 | 1 | L D→D | N0 m, M e, M j | at M: `h^* c^* e^* h^* j^* c^* e^* h^* j^* c^* e^* h^* j^* c^* e^* h^* j^* c^* e^* h^* j^* c^* e^* h^* j^* c^* e^* n^* j^* l^* m^* e^* n^* j^* l^* m^* e^* n^* j^* l^* m^* e^* n^* j^* l^* m^* e^* n^* j^* l^* m^* e^* n^* j^* l^* m^* n^* j^* k^* b^* e^*` → `f^* d^* g^* e^* f^* d^* g^* e^* f^* d^* g^* e^* f^* d^* b^* e^* h^* d^* b^* e^* h^* d^* b^* e^* h^* d^* a^* d^* i^*` | x0 at N0 → x0 + 56; x1 at M → x1 + 1; x2 at M → x2 − 1; z0 → 1; z1 → 2; z2 → 1; z3 → 3; z4 → 1; z5 → 2; z6 → 1; z7 → 3; z8 → 1; … | 537546 |
| 6 | 1 | L D→D | N0 m, M d, M e, M j | at M: `i^* j^* k^* b^*` → `∅` | x0 at N0 → x0 + 8; x1 at M → x1 + 1; x2 at M → x2 + 1; x3 at M → x3 − 1 | 90210 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE` and `python3 tools/ruledraft/deepview.py 1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE`.
