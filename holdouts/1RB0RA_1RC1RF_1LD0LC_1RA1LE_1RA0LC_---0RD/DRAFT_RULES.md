# Draft rule table: `1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F11. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A bouncer whose right part is the word 1101 repeated, one more copy every sweep; it turns around at the left end on a short control word of blocks 110 and 100110 that keeps changing irregularly and grows very slowly; a block of 150 copies of 1101 stays frozen in between. Accelerated run: no halt in 5.54e13 steps.

**Why a rule table is or is not there yet.** At 10^9 steps the 13357 visits to the tape ends show 4476 different kinds of change (916 of them first seen in the second half); the 10 most common cover only 5%. A visit often changes the tape far from the end the head came from (73% of visits change a word in the far half; median 10 words changed, 90th percentile 23): the interior is rewritten all the time, as in a gas of moving defects, not only at the ends. The number of words on the tape keeps growing (1 → 37 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (rleaccel_rec, setting 4) reached about 10^7 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 13359 of 13359 visits (from step 1). **Verdict: scattered** (many kinds of change, none dominant). Kinds: 4476 in 13357 consecutive same-side pairs; top 5 cover 3%, top 10 5%, kinds seen 3 or more times 69%. Cells not in repeated words: 0.1%.

Words: `a = 1101`, `b = 101`, `c = 001101`, `d = 011011011010`, `e = 1`

Last tape (from the left): `b^4 00 e^2 0 e^2 0 e^2 0 e^2 0 e^2 0100 e^2 0 e^2 0 e^2 0 e^2 0 e^2 01 c^3 b^2 c^4 a^3 b^2 a^149 00 e^3 0 e^3 0 e^3 0 a^13137 e^3`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 79 | R F→F | N1 a | at M: `01 c^* a^* 00 a^* 00` → `0 e^* 0 e^* 0 e^* 0 e^* 0100 a^* b^* a^* 10` | x0 at N1 → x0 + 1; z0 → 2; z1 → 2; z2 → 2; z3 → 2; z4 → 4; z5 → 2; z6 → 149 | 36346, 37114, 38138, … |
| 2 | 76 | R F→F | N1 a | at M: `01 c^* b^* a^* 00 a^* 00` → `0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 a^* b^* a^* 10` | x0 at N1 → x0 + 1; z0 → 2; z1 → 2; z2 → 2; z3 → 2; z4 → 2; z5 → 4; z6 → 2; z7 → 149 | 37722, 38746, 39258, … |
| 3 | 75 | R F→F | N1 a | at M: `01 c^* a^* 00 a^* 10` → `0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 a^* 00 a^* 00` | x0 at N1 → x0 + 1; z0 → 2; z1 → 2; z2 → 2; z3 → 2; z4 → 2; z5 → 4; z6 → 150 | 37994, 38506, 42602, … |
| 4 | 74 | R F→F | N1 a | at M: `01 c^* a^* b^* a^* 00` → `0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 a^* 00 a^* 10` | x0 at N1 → x0 + 1; z0 → 2; z1 → 2; z2 → 2; z3 → 2; z4 → 2; z5 → 4; z6 → 150 | 36430, 37454, 38478, … |
| 5 | 73 | R F→F | none | at N2: `00` → `b^*` | z0 → 2 | 44, 60, 76, … |
| 6 | 70 | R F→F | N1 a | at M: `01 c^* a^* b^* a^* 10` → `0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 a^* b^* a^* 00` | x0 at N1 → x0 + 1; z0 → 2; z1 → 2; z2 → 2; z3 → 2; z4 → 2; z5 → 4; z6 → 2; z7 → 149 | 37786, 38298, 38810, … |
| 7 | 61 | R F→F | M c, N1 a | at M: `a^* b^* a^* 00` → `b^* a^* 00 a^* 10` | x0 at M → x0 − 3; x1 at N1 → x1 + 1; z0 → 6; z1 → 3; z2 → 150 | 37198, 40270, 41294, … |
| 8 | 60 | R F→F | M c, N1 a | at M: `a^* 00 a^* 10` → `b^* a^* 00 a^* 00` | x0 at M → x0 − 3; x1 at N1 → x1 + 1; z0 → 6; z1 → 3; z2 → 150 | 37226, 38250, 40298, … |
| 9 | 59 | R F→F | M b, N1 a | at M: `c^* a^* b^* a^* 10` → `a^* b^* a^* 00` | x0 at M → x0 + 6; x1 at N1 → x1 + 1; z0 → 3; z1 → 2; z2 → 149 | 39834, 40858, 41370, … |
| 10 | 58 | R F→F | M c, N1 a | at M: `a^* 00 a^* 00` → `b^* 00 a^* b^* a^* 10` | x0 at M → x0 − 3; x1 at N1 → x1 + 1; z0 → 4; z1 → 4; z2 → 2; z3 → 149 | 38906, 40954, 41978, … |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `4` (block size and back symbol chosen by its probe), 1065491 macro steps, about 10^7 machine steps, ended by budget. Each token is a run of one 4-cell block. 1327 end visits (10^6 to 10^7 steps); 487 kinds of change, top 10 cover 8%.

Blocks: `a = 1011`, `b = 0110`, `c = 1101`, `d = 0100`, `e = 0011`, `f = 0111`, `g = 1110`, `h = 1001`, `i = 0001`, `j = 0010`, `k = 1000`

Last tape: `a^1 b^1 c^1 e^1 d^1 c^1 e^1 d^1 c^1 e^1 d^1 c^1 a^1 b^1 c^1 e^1 d^1 c^1 e^1 d^1 c^4 a^1 f^149 d^1 g^4 c^1406`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 12 | R A→A | N0 c | at M: `d^* c^* a^* d^* c^* e^* d^* c^* a^* f^* d^*` → `b^* c^* a^* b^* c^* e^* d^* c^* a^* f^* b^*` | x0 at N0 → x0 + 1; z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 1; z5 → 1; z6 → 1; z7 → 4; z8 → 1; z9 → 149; z10 → 1 | 51140, 51732, 52500, … |
| 2 | 12 | R A→A | N0 c | at M: `d^* c^* e^* b^* c^* e^* b^* c^* e^* f^* b^*` → `b^* c^* a^* d^* c^* e^* b^* c^* a^* f^* d^*` | x0 at N0 → x0 + 1; z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 1; z5 → 1; z6 → 1; z7 → 4; z8 → 1; z9 → 149; z10 → 1 | 52380, 52972, 53740, … |
| 3 | 11 | R A→A | N0 c | at M: `d^* c^* e^* d^* c^* e^* d^* c^* a^* f^* d^*` → `b^* c^* e^* b^* c^* e^* d^* c^* a^* f^* b^*` | x0 at N0 → x0 + 1; z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 1; z5 → 1; z6 → 1; z7 → 4; z8 → 1; z9 → 149; z10 → 1 | 50884, 51476, 53268, … |
| 4 | 11 | R A→A | N0 c | at M: `d^* c^* a^* d^* c^* e^* b^* c^* e^* f^* d^*` → `b^* c^* a^* b^* c^* e^* b^* c^* e^* f^* b^*` | x0 at N0 → x0 + 1; z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 1; z5 → 1; z6 → 1; z7 → 4; z8 → 1; z9 → 149; z10 → 1 | 50900, 51492, 53284, … |
| 5 | 11 | R A→A | N0 c | at M: `d^* c^* e^* b^* c^* e^* b^* c^* a^* f^* b^*` → `b^* c^* a^* d^* c^* a^* d^* c^* e^* f^* d^*` | x0 at N0 → x0 + 1; z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 1; z5 → 1; z6 → 1; z7 → 4; z8 → 1; z9 → 149; z10 → 1 | 52188, 52780, 54572, … |
| 6 | 11 | R A→A | N0 c | at M: `d^* c^* e^* d^* c^* a^* d^* c^* a^* f^* d^*` → `b^* c^* e^* b^* c^* a^* d^* c^* a^* f^* b^*` | x0 at N0 → x0 + 1; z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 1; z5 → 1; z6 → 1; z7 → 4; z8 → 1; z9 → 149; z10 → 1 | 50948, 51540, 53332, … |
| 7 | 11 | R A→A | N0 c | at M: `d^* c^* a^* d^* c^* a^* b^* c^* e^* f^* d^*` → `b^* c^* a^* b^* c^* a^* b^* c^* e^* f^* b^*` | x0 at N0 → x0 + 1; z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 1; z5 → 1; z6 → 1; z7 → 4; z8 → 1; z9 → 149; z10 → 1 | 50964, 51556, 53348, … |
| 8 | 11 | R A→A | N0 c | at M: `d^* c^* e^* b^* c^* a^* b^* c^* a^* f^* b^*` → `b^* c^* a^* b^* c^* e^* d^* c^* e^* f^* d^*` | x0 at N0 → x0 + 1; z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 1; z5 → 1; z6 → 1; z7 → 4; z8 → 1; z9 → 149; z10 → 1 | 52264, 52856, 54648, … |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD` and `python3 tools/ruledraft/deepview.py 1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD`.
