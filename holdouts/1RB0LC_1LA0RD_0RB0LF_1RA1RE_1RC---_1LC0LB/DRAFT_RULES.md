# Draft rule table: `1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RC---_1LC0LB`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F07. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A long staircase of runs of 001 separated by 0001: the run lengths form a slowly rising sequence of plateaus (4, 6, ..., 120 across the tape), each sweep rewriting it; a small counter of 0001s sits at the left end. The width grows like the square root of the step count. Not understood; halting open. Accelerated run: no halt in 8.72e11 steps.

**Why a rule table is or is not there yet.** At 10^9 steps the 9932 visits to the tape ends show 851 different kinds of change (289 of them first seen in the second half); the 10 most common cover only 60%. Changes stay near the ends (only 7% of visits reach the far half; median 1 words changed). The number of words on the tape keeps growing (1 → 8788 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (rleaccel_rec, setting 6) reached about 10^7 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 9934 of 13066 visits (from step 1). **Verdict: open-ended** (new kinds of change keep appearing). Kinds: 851 in 9932 consecutive same-side pairs; top 5 cover 58%, top 10 60%, kinds seen 3 or more times 94%. Cells not in repeated words: 15.3%.

Words: `a = 101`, `b = 010`, `c = 1011011011`, `d = 1011`, `e = 1000`, `f = 0010010010`, `g = 1`, `h = 1101101`

Last tape (from the left): `d^14 0 g^2 0 h^2 d^2 0 g^2 0 g^3 0 g^2 0 g^2 0 g^2 0 g^2 0 h^2 c^2 0 g^2 0 g^3 0 g^2 0 g^2 0 h^2 d^2 0 g^2 0 g^2 0 g^2 0 g^2 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 3001 | R B→B | N0 g | at N0: `∅` → `0 g^*` | x0 at N0 → x0 − 1; z0 → 3 | 23, 35, 47, … |
| 2 | 1231 | R B→B | none | at M: `100` → `g^* 0 g^* 0` | z0 → 2; z1 → 2 | 41, 53, 65, … |
| 3 | 1196 | R B→B | M a | at M: `∅` → `100 g^* 0` | x0 at M → x0 − 1; z0 → 2 | 51, 63, 75, … |
| 4 | 151 | L A→A | N2 e, F1 b |  | x0 at N2 → x0 + 1; x1 at F1 → x1 − 1 | 255, 265, 275, … |
| 5 | 139 | R B→B | M g | at M: `00` → `0 g^* 0` | x0 at M → x0 + 1; z0 → 2 | 41, 65, 89, … |
| 6 | 71 | R B→B | M g | at M: `∅` → `00 g^*` | x0 at M → x0 − 1; z0 → 2 | 51, 75, 99, … |
| 7 | 35 | R B→B | none | at M: `a^*` → `10 g^* 00 g^* 0` | z0 → 2; z1 → 2 | 63, 123, 183, … |
| 8 | 35 | R B→B | none | at M: `10 g^* 00` → `d^* 0` | z0 → 2 | 77, 137, 197, … |
| 9 | 35 | R B→B | none | at M: `d^*` → `100 g^* 0 g^* 0 g^*` | z0 → 2; z1 → 2; z2 → 2 | 87, 147, 207, … |
| 10 | 34 | R B→B | none | at M: `a^* 100 g^* 0 g^*` → `c^*` | z0 → 2 | 89, 149, 209, … |

**Phase level, side L.** 17 phase starts (a change of a kind not seen in the last four), 15 kinds of change between consecutive starts, top 10 cover 69%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 2 | L A→A | many F b, many M b, many N b | at N5: `∅` → `f^* b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^*` | z0 → 4; z1 → 4; z2 → 5; z3 → 5; z4 → 5; z5 → 5; z6 → 5; z7 → 5 | 1056442, 2988874 |
| 2 | 1 | L A→A | N4 b, N6 b, F3 b, F1 b | at F2: `∅` → `0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^*` | x0 at N4 → x0 + 8; x1 at N6 → x1 + 12; x2 at F3 → x2 + 4; x3 at F1 → x3 + 1; z0 → 9; z1 → 9; z2 → 9; z3 → 9; z4 → 13; z5 → 11; z6 → 11; z7 → 11; … | 1084558 |
| 3 | 1 | L A→A | many F b, many M b, many N b | at F2: `∅` → `0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^*` | z0 → 17; z1 → 17; z2 → 17; z3 → 17; z4 → 21; z5 → 19; z6 → 19; z7 → 19; z8 → 19 | 683725 |
| 4 | 1 | L A→A | many F b, many M b, many N b | at N5: `f^*` → `0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0` | z0 → 5; z1 → 5; z2 → 5; z3 → 5; z4 → 5; z5 → 5; z6 → 5; z7 → 9; z8 → 7; z9 → 7; z10 → 7; z11 → 7 | 4566619 |
| 5 | 1 | L A→A | many F b, many M b, many N f | at F2: `∅` → `0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^* 0 b^*` | z0 → 35; z1 → 31; z2 → 31; z3 → 31; z4 → 31; z5 → 31; z6 → 31; z7 → 31; z8 → 31; z9 → 31; z10 → 31; z11 → 31 | 8587802 |
| 6 | 1 | L A→A | many F b, many M b, many N b, many N e | at M: `0 b^* 0 b^* 0 b^* 0 b^*` → `∅` |  | 4971824 |

**Phase level, side R.** 102 phase starts (a change of a kind not seen in the last four), 94 kinds of change between consecutive starts, top 10 cover 17%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 3 | R B→B | none | at M: `h^* a^* 100` → `g^* 0 g^* 0 g^* 00 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0` | z0 → 2; z1 → 2; z2 → 3; z3 → 2; z4 → 2; z5 → 2; z6 → 2; z7 → 2; z8 → 2; z9 → 2; z10 → 2; z11 → 2 | 8341, 9181 |
| 2 | 2 | R B→B | none | at M: `h^* a^* 100` → `g^* 0 g^* 0 g^* 00 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0` | z0 → 2; z1 → 2; z2 → 3; z3 → 2; z4 → 2; z5 → 2; z6 → 2; z7 → 2; z8 → 2; z9 → 2; z10 → 2; z11 → 2 | 5867, 7259 |
| 3 | 2 | R B→B | none | at M: `h^* a^* 100` → `g^* 0 g^* 0 g^* 00 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0` | z0 → 2; z1 → 2; z2 → 3; z3 → 2; z4 → 2; z5 → 2; z6 → 2; z7 → 2; z8 → 2; z9 → 2; z10 → 2; z11 → 2 | 50047 |
| 4 | 2 | R B→B | none | at M: `h^* a^* 100` → `g^* 0 g^* 0 g^* 00 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0` | z0 → 2; z1 → 2; z2 → 3; z3 → 2; z4 → 2; z5 → 2; z6 → 2; z7 → 2; z8 → 2; z9 → 2; z10 → 2; z11 → 2 | 106677 |
| 5 | 2 | R B→B | none | at M: `h^* a^* 100` → `g^* 0 g^* 0 g^* 00 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0` | z0 → 2; z1 → 2; z2 → 3; z3 → 2; z4 → 2; z5 → 2; z6 → 2; z7 → 2; z8 → 2; z9 → 2; z10 → 2; z11 → 2 | 160087, 162019 |
| 6 | 2 | R B→B | none | at M: `h^* a^* 100` → `g^* 0 g^* 0 g^* 00 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0 g^* 0` | z0 → 2; z1 → 2; z2 → 3; z3 → 2; z4 → 2; z5 → 2; z6 → 2; z7 → 2; z8 → 2; z9 → 2; z10 → 2; z11 → 2 | 349497, 360969 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `6` (block size and back symbol chosen by its probe), 2279797 macro steps, about 10^7 machine steps, ended by budget. Each token is a run of one 6-cell block. 216 end visits (10^6 to 10^7 steps); 82 kinds of change, top 10 cover 51%.

Blocks: `a = 010111`, `b = 011011`, `c = 011101`, `d = 101101`, `e = 110110`, `f = 110111`, `g = 100110`, `h = 101100`, `i = 101110`, `j = 011100`, `k = 011110`, `l = 100100`, `m = 010010`, `n = 010001`, `o = 001001`, `p = 000100`, `q = 100101`, `r = 110010`, `s = 110001`, `t = 111011`, `u = 110011`, `v = 101011`, `w = 001000`, `x = 100010`, `y = 100000`, `z = 010000`

Last tape: `w30^1 t^1 i^1 t^1 i^1 t^1 b^2 d^1 i^1 e^1 t^1 b^1 d^1 i^1 e^1 t^1 b^1 d^1 i^1 e^3 t^1 b^2 d^4 i^1 e^3 t^1 b^3 d^3 i^1 e^3 t^1 b^3 d^3 i^1 e^4 t^1 b^9 d^5 i^1 e^5 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 22 | L C→A | none | at N0: `n^*` → `s^*` | z0 → 1 | 2 |
| 2 | 12 | R D→D | N0 e | at N1: `i^*` → `g^*` | x0 at N0 → x0 + 1; z0 → 1 | 1550, 1790, 1886, … |
| 3 | 12 | R B→B | N0 b | at N1: `t^*` → `∅` | x0 at N0 → x0 + 2 | 1622, 1718, 1742, … |
| 4 | 12 | R B→B | N0 b | at N1: `u^*` → `t^*` | x0 at N0 → x0 + 1; z0 → 1 | 1684, 1804, 1876, … |
| 5 | 12 | R A→A | N0 d | at N1: `c^*` → `w27^*` | x0 at N0 → x0 + 1; z0 → 1 | 1742, 1838, 1862, … |
| 6 | 8 | R D→D | N0 e | at N2: `d^* g^*` → `h^*` | x0 at N0 → x0 + 2; z0 → 1 | 1484, 1820, 2012, … |
| 7 | 8 | R D→D | N0 e | at N1: `h^*` → `i^*` | x0 at N0 → x0 + 1; z0 → 1 | 1516, 1852, 2044, … |
| 8 | 8 | R B→B | N0 b | at N1: `e^*` → `u^*` | x0 at N0 → x0 + 1; z0 → 1 | 1652, 1772, 1940, … |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RC---_1LC0LB` and `python3 tools/ruledraft/deepview.py 1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RC---_1LC0LB`.
