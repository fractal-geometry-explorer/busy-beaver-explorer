# Draft rule table: `1RB1RA_0LC0RF_1LD1LC_1RE1LB_---0RA_1RF0RD`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F08. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** The tape is an irregular word W and a run of 1s that counts the visits (Lean); it halts iff W eats the whole run between two visits (Lean: halt only at the right edge). Exact simulation with the run as a number: no halt in 3·10^7 visits (8.6·10^14 steps), the run gains 0.96 a visit, W eats at most 14 cells in a visit with a geometric tail. Mirror-image sibling of 1RB1RA_1LC1RE_---0LD_1LE1LD_0RA0LF_1LF0LB. Accelerated run: no halt in 6.20e13 steps.

**Why a rule table is or is not there yet.** At 10^9 steps the 19999 visits to the tape ends show 7897 different kinds of change (3615 of them first seen in the second half); the 10 most common cover only 31%. Changes stay near the ends (only 0% of visits reach the far half; median 7 words changed). The number of words on the tape keeps growing (250 → 671 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (rleaccel_rec, setting 6b) reached about 10^8 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 20000 of 32427 visits (from step 147679998). **Verdict: open-ended** (new kinds of change keep appearing). Kinds: 7897 in 19999 consecutive same-side pairs; top 5 cover 23%, top 10 31%, kinds seen 3 or more times 61%. Cells not in repeated words: 1.7%.

Words: `a = 1`, `b = 10`, `c = 101`, `d = 1011`, `e = 10101`, `f = 11101`, `g = 1010101`, `h = 10010`, `i = 11100101`, `j = 110110101010`

Last tape (from the left): `10 a^2 00 b^4 a^3 00 c^2 a^2 0 a^2 00 b^2 0 a^2 0 b^4 010 a^8 0 b^4 0 a^2 0 b^3 a^2 00 c^2 100 b^4 a^2 0 b^2 010 a^3 00 c^3 0 a^2 0 a^2 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1790 | R A→A | N4 a, N2 b, N1 a | at N3: `00` → `0` | x0 at N4 → x0 + 2; x1 at N2 → x1 − 1; x2 at N1 → x2 + 2 | 23603, 23611, 23645, … |
| 2 | 903 | R A→A | N2 b, N1 a | at N6: `a^* 0 a^* 00` → `f^* 0` | x0 at N2 → x0 − 2; x1 at N1 → x1 + 2; z0 → 2 | 23595, 23679, 23711, … |
| 3 | 669 | R A→A | N3 a | at N4: `010010` → `0 a^* 0 a^* 0` | x0 at N3 → x0 − 1; z0 → 2; z1 → 3 | 23581, 23651, 23681, … |
| 4 | 639 | R A→A | N2 b, N1 a | at N3: `00` → `a^* 0` | x0 at N2 → x0 − 1; x1 at N1 → x1 + 2; z0 → 2 | 23637, 23703, 23855, … |
| 5 | 607 | R A→A | N7 a, N2 b, N1 a | at N6: `00 d^* a^* 0` → `0 a^* 0 a^* 00` | x0 at N7 → x0 + 1; x1 at N2 → x1 + 1; x2 at N1 → x2 + 2; z0 → 3; z1 → 2 | 23713, 23897, 23931, … |
| 6 | 419 | R A→A | N5 c, N3 a | at N4: `0010` → `a^* 0` | x0 at N5 → x0 + 1; x1 at N3 → x1 − 1; z0 → 2 | 23831, 23917, 24019, … |
| 7 | 374 | R A→A | N2 b, N1 a | at N7: `a^* 00 c^* a^*` → `f^*` | x0 at N2 → x0 − 1; x1 at N1 → x1 + 1; z0 → 3 | 23847, 24089, 24109, … |
| 8 | 262 | R A→A | N2 b, N1 a | at N3: `100` → `a^* 0` | x0 at N2 → x0 − 1; x1 at N1 → x1 + 2; z0 → 3 | 23775, 23829, 23987, … |
| 9 | 236 | R A→A | N7 a, N4 a, N1 a | at N6: `00 c^*` → `0 a^* 0` | x0 at N7 → x0 + 1; x1 at N4 → x1 + 1; x2 at N1 → x2 + 1; z0 → 4 | 23901, 24059, 24217, … |
| 10 | 231 | R A→A | N3 a | at N5: `b^* 010` → `c^* a^* 0` | x0 at N3 → x0 − 1; z0 → 2; z1 → 2 | 23889, 24005, 24169, … |

**Phase level, side R.** 76 phase starts (a change of a kind not seen in the last four), 75 kinds of change between consecutive starts, top 10 cover 13%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1 | R A→A | N1 a | at M: `g^* 0 a^* 0 a^* 0 b^* 010 a^* 0 a^* 0010 a^* 0 b^* 010 a^* 00 c^* a^* 0 a^* 0 a^* 0010 a^* 0 c^* a^* 0 a^* 0 a^* 0010 a^* 0 c^* 0010 a^* 0 a^* 00 b^* a^* 00 b^* a^* 010010 a^* 00 a^* 0 b^* a^* 0 a^* 0 b^* 010 a^* 0010 a^* 00 b^* 010 a^* 00 d^*` → `c^* 0 b^* a^* 0 a^* 0 b^* 010 a^* 00 b^* a^* 0 a^* 0 b^* 0 a^* 0 c^* 0010 a^* 00 b^* 010 a^* 0 a^* 0 e^* 0 c^* a^* 0 a^* 0 a^* 0 a^* 00 b^* a^* 00 a^* 0 c^* 0010 a^* 00 a^* 0 b^* a^* 0 a^* 0 a^* 0 a^* 0010 a^* 0 b^* a^* 0 b^* a^* 0010 a^* 0 a^*` | x0 at N1 → x0 + 53; z0 → 2; z1 → 3; z2 → 2; z3 → 4; z4 → 4; z5 → 3; z6 → 3; z7 → 2; z8 → 4; z9 → 4; z10 → 2; … | 1440179 |
| 2 | 1 | R A→A | M a, N2 b, N1 a | at M: `00 a^* 0 c^* 0010 a^* 0010 a^* 0 e^* 0 d^* 0 c^* a^* 0 a^* 00 a^* 0 b^* a^* 0100 b^* a^* 010010 a^* 0 a^* 0 a^* 00 c^* 0 b^* a^* 0 a^* 0 b^* 010 a^* 00 b^* a^* 0 a^* 0 b^* 0 a^* 0 c^* 0010 a^* 00 b^* 010 a^* 0 a^* 0 e^* 0 c^* a^* 0 a^* 0 a^* 0 a^* 00 b^* a^* 00 a^* 0 c^* 0010 a^* 00 a^* 0 b^* a^* 0 a^* 0 a^* 0 a^* 0010 a^* 0 b^* a^* 0 b^* a^* 0010 a^* 0 a^* 00` → `0 a^* 00 a^* 0 b^* a^* 00 a^* 0100 a^* 0 b^* a^* 0 a^* 0 a^* 00 b^* a^* 0 a^* 0 a^* 0 b^* 010 a^* 0 b^* a^* 0 c^* 0010 a^* 0 c^* a^* 0 a^* 0 a^* 00 b^* 0 c^* a^* 0100 a^* 0100 c^* a^* 0 b^* a^* 0 c^* 0 b^* 010 a^* 0010 a^* 0 b^* a^* 0 a^* 00 c^* a^* 0 a^* 00 b^* 010 a^* 00 a^* 0 e^* 0 a^* 010010 a^* 00 a^* 0 b^* f^* 0 c^* 0 b^* 010 a^* 0 a^* 00 a^* 0 b^* a^* 0 a^* 0 a^* 00 c^* 100 b^* 0 a^* 0 c^* a^* 0 a^* 00 d^* a^* 0` | x0 at M → x0 + 1; x1 at N2 → x1 − 1; x2 at N1 → x2 + 110; z0 → 3; z1 → 2; z2 → 3; z3 → 2; z4 → 2; z5 → 2; z6 → 4; z7 → 2; z8 → 2; … | 3850793 |
| 3 | 1 | R A→A | M a, N2 b, N1 a | at M: `00 b^* 010 a^* 00 a^* 0 e^* 0 a^* 010010 a^* 00 a^* 0 b^* f^* 0 c^* 0 b^* 010 a^* 0 a^* 00 a^* 0 b^* a^* 0 a^* 0 a^* 00 c^* 100 b^* 0 a^* 0 c^* a^* 0 a^* 00 d^* a^* 0` → `0 a^* 0 a^* 00 b^* a^* 0 c^* a^* 0 b^* a^* 0 f^* 0 b^* a^* 0 a^* 00 b^* 0 c^* 010 a^* 00 b^* 0 d^* 00 c^* 100 a^* 0 b^* a^* 0010 a^* 00 d^* 00` | x0 at M → x0 + 1; x1 at N2 → x1 + 1; x2 at N1 → x2 + 6; z0 → 3; z1 → 2; z2 → 4; z3 → 6; z4 → 3; z5 → 3; z6 → 3; z7 → 2; z8 → 2; … | 74155 |
| 4 | 1 | R A→A | M b, N6 a, N1 a | at M: `00 a^* 0100 a^* 0 b^* a^* 0 a^* 0 a^* 00 b^* a^* 0 a^* 0 a^* 0 b^* 010 a^* 0 b^* a^* 0 c^* 0010 a^* 0 c^* a^* 0 a^* 0 a^* 00 b^* 0 c^* a^* 0100 a^* 0100 c^* a^* 0 b^* a^* 0 c^* 0 b^* 010 a^* 0010 a^* 0 b^* a^* 0 a^* 00 c^* a^* 0 a^* 0 a^* 0 a^* 00 b^* a^* 0 c^* a^* 0 b^* a^* 0 f^* 0 b^* a^* 0 a^* 00 b^* 0 c^* 010 a^* 00 b^* 0 d^* 00 c^* 100 a^* 0 b^* a^* 0010` → `0100 a^* 0 a^* 0 b^* a^* 0 e^* 010 a^* 0010 a^* 0 a^* 00 b^* a^* 0 a^* 0 c^* 00 a^* 0 b^* a^* 0 a^* 0010 a^* 0010 a^* 0 e^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 00 a^* 0 e^* 0 a^* 0 a^* 0 a^* 0 a^* 00 d^* 00 b^* 010 a^* 0 a^* 0 c^* 0010 a^* 0 a^* 00 b^* 0 c^* a^* 0 a^* 00 d^* a^* 0 b^* a^* 0 a^* 00 b^* a^* 010010 a^* 0010 a^* 0 b^* a^* 0 a^* 0 a^* 00 c^* a^* 0 b^* a^* 00 b^* 010 a^* 0010 a^* 00 c^* a^* 0 a^* 00 c^* a^* 0` | x0 at M → x0 − 1; x1 at N6 → x1 − 1; x2 at N1 → x2 + 571; z0 → 2; z1 → 3; z2 → 3; z3 → 9; z4 → 2; z5 → 2; z6 → 5; z7 → 2; z8 → 4; … | 15652883 |
| 5 | 1 | R A→A | N2 b, N1 a | at M: `e^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 00 a^* 0 e^* 0 a^* 0 a^* 0 a^* 0 a^* 00 d^* 00 b^* 010 a^* 0 a^* 0 c^* 0010 a^* 0 a^* 00 b^* 0 c^* a^* 0 a^* 00 d^* a^* 0 b^* a^* 0 a^* 00 b^* a^* 010010 a^* 0010 a^* 0 b^* a^* 0 a^* 0 a^* 00 c^* a^* 0 b^* a^* 00 b^* 010 a^* 0010 a^* 00 c^* a^* 0 a^* 00 c^* a^* 0 a^* 00 d^* 00` → `c^* 0010 a^* 0 a^* 0 f^* 0 b^* a^* 0010 a^* 0 b^* a^* 0 c^* a^* 0 a^* 0 a^* 0 a^* 00 b^* a^* 010010 a^* 0 a^* 0 c^* 00 a^* 0 b^* a^* 00 c^* a^* 0 a^* 0010 a^* 0 b^* 010 a^* 00 b^* 0 b^* a^* 010010 a^* 0 a^* 00 b^* a^* 0100 a^* 0 b^* a^* 00 c^* a^* 0 c^* 0010 a^* 00 d^* a^* 0` | x0 at N2 → x0 − 1; x1 at N1 → x1 + 191; z0 → 2; z1 → 5; z2 → 3; z3 → 2; z4 → 2; z5 → 2; z6 → 3; z7 → 3; z8 → 5; z9 → 3; … | 4104340 |
| 6 | 1 | R A→A | M d, N2 b, N1 a | at M: `0 b^* 010 a^* 0 b^* 010 a^* 0 a^* 0 a^* 00 a^* 0 b^* a^* 0100 a^* 0 a^* 0 b^* a^* 0 e^* 010 a^* 0010 a^* 0 a^* 00 b^* a^* 0 a^* 0 c^* 00 a^* 0 b^* a^* 0 a^* 0010 a^* 0010 a^* 0 c^* 0010 a^* 0 a^* 0 f^* 0 b^* a^* 0010 a^* 0 b^* a^* 0 c^* a^* 0 a^* 0 a^* 0 a^* 00 b^* a^* 010010 a^* 0 a^* 0 c^* 00 a^* 0 b^* a^* 00 c^* a^* 0 a^* 0010 a^* 0 b^* 010 a^* 00 b^* 0 b^* a^* 010010 a^* 0 a^* 00 b^* a^* 0100 a^* 0 b^* a^* 00 c^* a^* 0 c^* 0010 a^* 00 d^* a^* 0` → `a^* 010010 a^* 0010 a^* 0 b^* a^* 0 c^* 0010 a^* 0 b^* 010 a^* 00 b^* 010 a^* 0 a^* 0 a^* 0 b^* 010 a^* 0 a^* 0010 a^* 00 a^* 0 b^* a^* 010010 a^* 0 a^* 0 c^* a^* 0 a^* 00 a^* 0 b^* a^* 0 b^* a^* 0 a^* 0 a^* 0 a^* 00 g^* 0 a^* 0 a^* 00 c^* a^* 0 a^* 0 a^* 0 a^* 00 b^* 0 d^* 00 b^* a^* 0 a^* 00 a^* 0 b^* a^* 0 a^* 0 a^* 00 c^* a^* 0 e^* 0 c^* 010010 a^* 0 a^* 0 b^* 010 a^* 00 a^* 0 b^* a^* 0 a^* 0 b^* a^* 0 a^* 010010 a^* 0 a^* 0 a^* 00 a^* 0 e^* 010 a^* 0010 a^* 0 a^* 00` | x0 at M → x0 − 1; x1 at N2 → x1 + 1; x2 at N1 → x2 + 35; z0 → 2; z1 → 4; z2 → 4; z3 → 3; z4 → 11; z5 → 2; z6 → 3; z7 → 2; z8 → 3; … | 838574 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `6b` (block size and back symbol chosen by its probe), 478033 macro steps, about 10^8 machine steps, ended by budget. Each token is a run of one 6-cell block. 4000 end visits (10^6 to 10^8 steps); 3126 kinds of change, top 10 cover 12%.

Blocks: `a = 000010`, `b = 110010`, `c = 101010`, `d = 111001`, `e = 101011`, `f = 010101`, `g = 101100`, `h = 101110`, `i = 100110`, `j = 111101`, `k = 110110`, `l = 100101`, `m = 110011`, `n = 101001`, `o = 011100`, `p = 111011`, `q = 010110`, `r = 101111`, `s = 010010`, `t = 011001`, `u = 011111`, `v = 011011`, `w = 110101`, `x = 010100`, `y = 110111`, `z = 011101`

Last tape: `a^1 b^1 c^1 d^1 v^1 g^1 n^1 c^1 n^1 u^1 w36^1 c^1 w33^1 e^1 w34^1 t^1 f^1 w33^1 l^1 b^1 k^1 w29^1 c^1 w29^1 k^1 w31^1 i^1 e^1 f^1 n^1 s^1 k^1 l^1 p^1 w37^1 w31^1 w^1 n^1 w27^1 b^1 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 68 | R B→A | none | at N3: `k^* f^* w31^*` → `y^* c^* r^*` | z0 → 1; z1 → 1; z2 → 1 | 3136, 3160, 3460, … |
| 2 | 68 | R B→A | none | at N2: `b^* c^*` → `j^* f^*` | z0 → 1; z1 → 1 | 3322, 3562, 3646, … |
| 3 | 66 | R B→A | none | at N2: `l^* f^*` → `w36^* e^*` | z0 → 1; z1 → 1 | 3480, 3888, 3948, … |
| 4 | 56 | R B→A | N0 w26 | at N3: `t^* f^* u^*` → `w27^* c^*` | x0 at N0 → x0 + 1; z0 → 1; z1 → 1 | 5804, 5936, 6104, … |
| 5 | 54 | R B→A | none | at N3: `g^* c^* r^*` → `r^* f^* u^*` | z0 → 1; z1 → 1; z2 → 1 | 3594, 4674, 4782, … |
| 6 | 54 | R B→A | none | at N2: `w37^* e^*` → `w^* w31^*` | z0 → 1; z1 → 1 | 3626, 3770, 3794, … |
| 7 | 27 | R B→A | N0 w26 | at N2: `l^* b^*` → `y^* t^* u^*` | x0 at N0 → x0 − 1; z0 → 1; z1 → 1; z2 → 1 | 6412, 8116, 8488, … |
| 8 | 25 | R B→A | none | at N2: `w34^* l^*` → `h^* b^*` | z0 → 1; z1 → 1 | 5262, 5442, 5838, … |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB1RA_0LC0RF_1LD1LC_1RE1LB_---0RA_1RF0RD` and `python3 tools/ruledraft/deepview.py 1RB1RA_0LC0RF_1LD1LC_1RE1LB_---0RA_1RF0RD`.
