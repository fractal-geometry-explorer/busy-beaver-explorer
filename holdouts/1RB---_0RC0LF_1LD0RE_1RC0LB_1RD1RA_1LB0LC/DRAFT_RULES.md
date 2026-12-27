# Draft rule table: `1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F07. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A list of counters: the tape is runs of 001 (even lengths) separated by 0001, recoded into 110/1110 and back by every sweep; over a cycle every entry grows by 2 and new small entries are pushed at the left. Accelerated run: no halt in 1.62e12 steps.

**Why a rule table is or is not there yet.** At 10^9 steps the 9778 visits to the tape ends show 1215 different kinds of change (381 of them first seen in the second half); the 10 most common cover only 65%. Changes stay near the ends (only 7% of visits reach the far half; median 1 words changed). The number of words on the tape keeps growing (1 → 9260 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (rleaccel_rec, setting 6b) reached about 10^7 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 9780 of 13099 visits (from step 1). **Verdict: scattered** (many kinds of change, none dominant). Kinds: 1215 in 9778 consecutive same-side pairs; top 5 cover 63%, top 10 65%, kinds seen 3 or more times 90%. Cells not in repeated words: 19.0%.

Words: `a = 101`, `b = 1011`, `c = 1011011011`, `d = 1101101`, `e = 1`

Last tape (from the left): `b^6 0 e^2 0 d^2 b^2 0 e^2 0 e^3 0 e^2 0 e^2 0 e^3 0 e^3 0 e^2 0 e^2 0 e^2 0 e^2 0 e^2 0 e^2 0 e^2 0 e^2 0 d^2 c^2 0 e^2 0 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 2966 | R C→C | N0 e | at N0: `∅` → `0 e^*` | x0 at N0 → x0 − 1; z0 → 3 | 35, 47, 59, … |
| 2 | 1515 | R C→C | none | at M: `100` → `e^* 0 e^* 0` | z0 → 2; z1 → 2 | 53, 65, 77, … |
| 3 | 1481 | R C→C | M a | at M: `∅` → `100 e^* 0` | x0 at M → x0 − 1; z0 → 2 | 63, 75, 87, … |
| 4 | 138 | R C→C | M e | at M: `00` → `0 e^* 0` | x0 at M → x0 + 1; z0 → 2 | 41, 53, 89, … |
| 5 | 72 | R C→C | M e | at M: `∅` → `00 e^*` | x0 at M → x0 − 1; z0 → 2 | 39, 51, 63, … |
| 6 | 34 | R C→C | none | at M: `a^* 100 e^* 0 e^*` → `c^*` | z0 → 2 | 149, 209, 257, … |
| 7 | 34 | R C→C | none | at M: `c^*` → `a^* 100 e^* 0 e^* 0 e^* 0 e^* 0 e^*` | z0 → 2; z1 → 2; z2 → 2; z3 → 2; z4 → 2; z5 → 2 | 159, 219, 267, … |
| 8 | 34 | R C→C | none | at M: `a^*` → `10 e^* 00 e^* 0` | z0 → 2; z1 → 2 | 183, 243, 291, … |
| 9 | 34 | R C→C | none | at M: `10 e^* 00` → `b^* 0` | z0 → 2 | 197, 257, 305, … |
| 10 | 34 | R C→C | none | at M: `b^*` → `100 e^* 0 e^* 0 e^*` | z0 → 2; z1 → 2; z2 → 2 | 207, 267, 315, … |

**Phase level, side R.** 103 phase starts (a change of a kind not seen in the last four), 94 kinds of change between consecutive starts, top 10 cover 18%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 3 | R C→C | none | at M: `d^* a^* 100` → `e^* 0 e^* 0 e^* 00 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0` | z0 → 2; z1 → 2; z2 → 3; z3 → 2; z4 → 2; z5 → 2; z6 → 2; z7 → 2; z8 → 2; z9 → 2; z10 → 2; z11 → 2 | 7921, 8341, 11281 |
| 2 | 2 | R C→C | none | at M: `d^* a^* 100` → `e^* 0 e^* 0 e^* 00 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0` | z0 → 2; z1 → 2; z2 → 3; z3 → 2; z4 → 2; z5 → 2; z6 → 2; z7 → 2; z8 → 2; z9 → 2; z10 → 2; z11 → 2 | 11247, 11739 |
| 3 | 2 | R C→C | none | at M: `d^* a^* 100` → `e^* 0 e^* 0 e^* 00 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0` | z0 → 2; z1 → 2; z2 → 3; z3 → 2; z4 → 2; z5 → 2; z6 → 2; z7 → 2; z8 → 2; z9 → 2; z10 → 2; z11 → 2 | 17719, 18991 |
| 4 | 2 | R C→C | none | at M: `d^* a^* 100` → `e^* 0 e^* 0 e^* 00 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0` | z0 → 2; z1 → 2; z2 → 3; z3 → 2; z4 → 2; z5 → 2; z6 → 2; z7 → 2; z8 → 2; z9 → 2; z10 → 2; z11 → 2 | 32257, 33109 |
| 5 | 2 | R C→C | none | at M: `d^* a^* 100` → `e^* 0 e^* 0 e^* 00 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0` | z0 → 2; z1 → 2; z2 → 3; z3 → 2; z4 → 2; z5 → 2; z6 → 2; z7 → 2; z8 → 2; z9 → 2; z10 → 2; z11 → 2 | 262991, 268007 |
| 6 | 2 | R C→C | none | at M: `d^* a^* 100` → `e^* 0 e^* 0 e^* 00 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0 e^* 0` | z0 → 2; z1 → 2; z2 → 3; z3 → 2; z4 → 2; z5 → 2; z6 → 2; z7 → 2; z8 → 2; z9 → 2; z10 → 2; z11 → 2 | 332335 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `6b` (block size and back symbol chosen by its probe), 2249284 macro steps, about 10^7 machine steps, ended by budget. Each token is a run of one 6-cell block. 163 end visits (10^6 to 10^7 steps); 67 kinds of change, top 10 cover 52%.

Blocks: `a = 010001`, `b = 000100`, `c = 100100`, `d = 010010`, `e = 001001`, `f = 000001`, `g = 011101`, `h = 110111`, `i = 011011`, `j = 101101`, `k = 110110`, `l = 100110`, `m = 101100`, `n = 101110`, `o = 011100`, `p = 011110`, `q = 000101`, `r = 001011`, `s = 111011`, `t = 110011`, `u = 101011`, `v = 010100`, `w = 100000`, `x = 000010`, `y = 001101`, `z = 011001`

Last tape: `a^1 b^1 a^1 b^1 c^2 d^3 a^1 e^2 b^1 c^2 d^1 a^1 e^2 b^1 c^1 d^8 a^1 e^3 b^1 c^3 d^3 a^1 e^3 b^1 c^5 d^4 a^1 e^3 b^1 c^6 d^6 a^1 e^6 b^1 c^6 d^6 a^1 e^6 b^1 c^6 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 11 | R C→C | N0 i | at N1: `s^*` → `∅` | x0 at N0 → x0 + 2 | 1406, 1502, 1694, … |
| 2 | 11 | R D→D | N0 j | at N1: `g^*` → `y^*` | x0 at N0 → x0 + 1; z0 → 1 | 1622, 1718, 1790, … |
| 3 | 10 | R E→E | N0 k | at N1: `n^*` → `l^*` | x0 at N0 → x0 + 1; z0 → 1 | 1478, 1742, 1838, … |
| 4 | 10 | R C→C | N0 i | at N1: `t^*` → `s^*` | x0 at N0 → x0 + 1; z0 → 1 | 1468, 1660, 1756, … |
| 5 | 7 | R E→E | N0 k | at N2: `j^* l^*` → `m^*` | x0 at N0 → x0 + 2; z0 → 1 | 1412, 1772, 2012, … |
| 6 | 7 | R E→E | N0 k | at N1: `m^*` → `n^*` | x0 at N0 → x0 + 1; z0 → 1 | 1444, 1804, 2044, … |
| 7 | 7 | R C→C | N0 i | at N1: `k^*` → `t^*` | x0 at N0 → x0 + 1; z0 → 1 | 1436, 1724, 1772, … |
| 8 | 7 | R D→D | N0 j | at N2: `i^* y^*` → `z^*` | x0 at N0 → x0 + 2; z0 → 1 | 1652, 1724, 1892, … |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC` and `python3 tools/ruledraft/deepview.py 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC`.
