# Draft rule table: `1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RA---`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F07. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** The mirror image of 1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB--- started in state B, and it follows the same level map: blocks loaded three for one (proved in Lean), converted y → 5y−14 (13, 51, 241, 1191, 5941). Accelerated run: no halt in 1.75e15 steps.

**Why a rule table is or is not there yet.** At 10^9 steps the visits to the tape ends follow 56 kinds of change, and the 10 most common cover 98% of them, so the run inside a phase is a short rule table (below). Changes stay near the ends (only 0% of visits reach the far half; median 3 words changed). The accelerated run (rleaccel_rec, setting 6b) reached about 10^9 steps; between its phase starts there are 20 kinds of change in 34 phases.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 20000 of 28699 visits (from step 136022702). **Verdict: mostly** (a short table covers most of the run, with rare exceptions). Kinds: 56 in 19999 consecutive same-side pairs; top 5 cover 91%, top 10 98%, kinds seen 3 or more times 100%. Cells not in repeated words: 1.4%.

Words: `a = 110`

Last tape (from the left): `0 a^10 0 a^2 1010 a^13 0 a^2 1010 a^13 0 a^2 1010 a^13 0 a^2 1010 a^13 0 a^2 1010 a^13 0 a^2 1010 a^13 0 a^2 1010 a^13 0 a^2 1010 a^13 0 a^2 1010 a^13 0 a^2 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 6433 | R B→B | N1 a | at N2: `1` → `0` | x0 at N1 → x0 + 1 | 45, 69, 93, … |
| 2 | 6431 | R B→B | N3 a, N1 a | at N2: `0` → `1` | x0 at N3 → x0 − 1; x1 at N1 → x1 + 2 | 55, 79, 103, … |
| 3 | 1918 | R B→B | M a, M a, N1 a | at M: `0` → `1` | x0 at M → x0 − 1; x1 at M → x1 + 3; x2 at N1 → x2 − 1 | 22595, 22619, 22643, … |
| 4 | 1917 | R B→B | M a, N1 a | at M: `1` → `0` | x0 at M → x0 + 2; x1 at N1 → x1 − 1 | 22609, 22633, 22657, … |
| 5 | 1412 | R B→B | N7 a, N5 a, N1 a | at N6: `0` → `1` | x0 at N7 → x0 − 1; x1 at N5 → x1 + 3; x2 at N1 → x2 − 1 | 16809, 16833, 16857, … |
| 6 | 1412 | R B→B | N5 a, N1 a | at N6: `1` → `0` | x0 at N5 → x0 + 2; x1 at N1 → x1 − 1 | 16823, 16847, 16871, … |
| 7 | 66 | R B→B | M a, M a, N1 a |  | x0 at M → x0 − 2; x1 at M → x1 + 4; x2 at N1 → x2 − 1 | 22515, 22539, 28301, … |
| 8 | 33 | R B→B | M a, N1 a | at M: `10 a^* 10` → `1011010` | x0 at M → x0 + 4; x1 at N1 → x1 − 1 | 22563, 28349, 34135, … |
| 9 | 33 | R B→B | M a, N1 a | at M: `1011010` → `0` | x0 at M → x0 + 4; x1 at N1 → x1 − 1 | 22587, 28373, 34159, … |
| 10 | 31 | R B→B | M a, N1 a | at M: `1010 a^* 0` → `10101101` | x0 at M → x0 + 3; x1 at N1 → x1 − 1 | 28139, 33925, 39711, … |

**Phase level, side R.** 37 phase starts (a change of a kind not seen in the last four), 6 kinds of change between consecutive starts, top 10 cover 100%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 29 | R B→B | M a, M a, M a, N1 a | at M: `1010 a^* 0` → `0 a^* 1010` | x0 at M → x0 − 9; x1 at M → x1 + 21; x2 at M → 5·y0 + 31; x3 at N1 → x3 − 2·y0 − 11; z0 → 2 | 1139937, 1145903, 1151869, … |
| 2 | 2 | R B→B | N7 a, N5 a, N1 a | at N4: `1010 a^* 1` → `0 a^* 1010` | x0 at N7 → x0 − 9; x1 at N5 → x1 + 21; x2 at N1 → ? (Δ 2065..3565); z0 → 2 | 11679554, 34421554 |
| 3 | 2 | R B→B | M a, M a, N5 a, N1 a | at M: `1010 a^* 0` → `0 a^* 1010` | x0 at M → x0 − 9; x1 at M → x1 + 21; x2 at N5 → ? (Δ 1168..5918); x3 at N1 → ? (Δ -2375..-475); z0 → 2 | 9347823, 102311023 |
| 4 | 1 | R B→B | M a, N1 a | at M: `0 a^* 1010 a^* 0 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010` → `1 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 0 a^* 1010 a^* 1` | x0 at M → x0 − 11; x1 at N1 → x1 − 13; z0 → 31; z1 → 2; z2 → 51; z3 → 2; z4 → 51; z5 → 2; z6 → 51; z7 → 2; z8 → 51; z9 → 2; … | 1417307 |
| 5 | 1 | R B→B | M a, M a, N5 a, N1 a | at N4: `0 a^* 1010` → `1` | x0 at M → x0 − 87; x1 at M → x1 + 435; x2 at N5 → x2 − 2; x3 at N1 → x3 − 165 | 7136921 |
| 6 | 1 | R B→B | M a, N1 a | at M: `0 a^* 0 a^* 1010 a^* 0 a^* 1010` → `1 a^* 0 a^* 1010 a^* 1` | x0 at M → x0 − 600; x1 at N1 → x1 − 1190; z0 → 3021; z1 → 2; z2 → 5939 | 77465128 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `6b` (block size and back symbol chosen by its probe), 1059594 macro steps, about 10^9 machine steps, ended by budget. Each token is a run of one 6-cell block. 2937 end visits (10^7 to 10^9 steps); 310 kinds of change, top 10 cover 65%.

Blocks: `a = 001001`, `b = 001010`, `c = 010010`, `d = 100100`, `e = 101001`, `f = 000010`, `g = 110110`, `h = 011011`, `i = 010101`, `j = 101101`, `k = 100110`, `l = 110101`, `m = 011001`, `n = 010110`, `o = 110011`, `p = 011010`, `q = 101100`, `r = 110010`, `s = 010011`, `t = 000101`, `u = 101011`, `v = 001011`, `w = 001100`, `x = 010000`, `y = 100001`, `z = 000001`

Last tape: `w26^1 h^4 m^1 j^1 n^1 g^6 h^1 i^1 j^6 k^1 l^1 h^6 m^1 j^1 n^1 g^6 h^1 i^1 j^6 k^1 l^1 h^6 m^1 j^1 n^1 g^6 h^1 i^1 j^6 k^1 l^1 h^6 m^1 j^1 n^1 g^6 h^1 i^1 j^6 k^1 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 212 | R B→B | M j, N0 h | at M: `w27^*` → `∅` | x0 at M → x0 + 3; x1 at N0 → x1 − 1 | 68096, 68192, 68288, … |
| 2 | 199 | R B→B | M h, M j, N0 h | at M: `∅` → `w27^*` | x0 at M → x0 − 1; x1 at M → x1 + 2; x2 at N0 → x2 − 1; z0 → 1 | 68144, 68240, 68336, … |
| 3 | 195 | R B→B | M j, N0 h | at M: `m^*` → `w30^*` | x0 at M → x0 + 2; x1 at N0 → x1 − 1; z0 → 1 | 60716, 60812, 62636, … |
| 4 | 192 | R B→B | M h, N0 h | at M: `o^*` → `∅` | x0 at M → x0 + 3; x1 at N0 → x1 − 1 | 65668, 67588, 80380, … |
| 5 | 191 | R B→B | M g, N0 h | at M: `q^*` → `k^*` | x0 at M → x0 + 2; x1 at N0 → x1 − 1; z0 → 1 | 70572, 70668, 70764, … |
| 6 | 188 | R B→B | M g, N0 h | at M: `w35^*` → `∅` | x0 at M → x0 + 3; x1 at N0 → x1 − 1 | 63240, 65160, 77952, … |
| 7 | 183 | R B→B | M j, M g, N0 h | at M: `k^*` → `q^*` | x0 at M → ? (Δ -114..-1); x1 at M → ? (Δ 3..568); x2 at N0 → ? (Δ -227..-1); z0 → 1 | 70524, 70620, 70716, … |
| 8 | 182 | R B→B | M g, M h, N0 h | at M: `∅` → `o^*` | x0 at M → ? (Δ -114..-1); x1 at M → ? (Δ 2..567); x2 at N0 → ? (Δ -227..-1); z0 → 1 | 65620, 65716, 80332, … |

**Phase level, side R.** 35 phase starts, 20 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 4 | R B→B | M j, M j, N0 h | at M: `l^* h^* w27^*` → `g^* o^* p^*` | x0 at M → x0 − 5; x1 at M → x1 + 106; x2 at N0 → x2 − 47; z0 → 13; z1 → 1; z2 → 1 | 3257858, 3949322, 4640786, … |
| 2 | 4 | R B→B | M g, M g, N0 h | at M: `h^* i^* j^* k^*` → `w31^* h^* w30^* w29^*` | x0 at M → x0 − 6; x1 at M → x1 + 107; x2 at N0 → x2 − 48; z0 → 1; z1 → 15; z2 → 1; z3 → 1 | 3444934, 4151110, 4857286, … |
| 3 | 3 | R B→B | M h, M j, M h, N0 h | at M: `n^* g^* w31^*` → `q^* g^* u^*` | x0 at M → x0 − 5; x1 at M → x1 + 12; x2 at M → x2 + 105; x3 at N0 → x3 − 47; z0 → 1; z1 → 1; z2 → 1 | 3488346, 4179810, 4871274 |
| 4 | 3 | R B→B | M j, M j, N0 h | at M: `k^* l^* h^* m^*` → `g^* o^* p^*` | x0 at M → x0 − 5; x1 at M → x1 + 107; x2 at N0 → x2 − 48; z0 → 15; z1 → 1; z2 → 1 | 3680326, 4386502, 5092678 |
| 5 | 3 | R B→B | M g, M h, M g, N0 h | at M: `i^* j^*` → `w30^* w29^*` | x0 at M → x0 − 5; x1 at M → x1 + 13; x2 at M → x2 + 105; x3 at N0 → x3 − 47; z0 → 1; z1 → 1 | 3718834, 4410298, 5101762 |
| 6 | 3 | R B→B | M h, M h, N0 h | at M: `m^* j^* n^* g^*` → `w27^* j^* q^* g^* u^*` | x0 at M → x0 − 5; x1 at M → x1 + 106; x2 at N0 → x2 − 48; z0 → 1; z1 → 14; z2 → 1; z3 → 1; z4 → 1 | 3915718, 4621894, 5328070 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RA---` and `python3 tools/ruledraft/deepview.py 1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RA---`.

## Visit rules proved in Lean

`lean/VisitRules.lean` (generated by `tools/ruledraft/autoprove.py`): 4 rules, each for every value of its variables and any tape beyond its window; together they apply to 12872 of the 19999 observed consecutive visits.

- `visit_R_1` (6433 visits): `L (110)^v3+2 1 (110)^v1+2 1 1 B> 1 0^inf` → `L (110)^v3+2 0 (110)^v1+3 1 1 B> 1 0^inf`
- `visit_R_2` (6433 visits): `L 1 0 1 0 (110)^v3+2 0 (110)^v1+2 1 1 B> 1 0^inf` → `L 1 0 1 0 (110)^v3+1 1 (110)^v1+4 1 1 B> 1 0^inf`
- `visit_R_3` (3 visits): `L 1 0 1 0 (110)^v1+2 0 C> 1 0^inf` → `L 1 0 1 0 (110)^v1+1 0 1 1 0 1 1 B> 1 0^inf`
- `visit_R_4` (3 visits): `L 1 0 1 0 (110)^v1+2 0 1 1 0 1 1 B> 1 0^inf` → `L 1 0 1 0 (110)^v1+1 1 1 1 0 1 1 0 1 1 0 1 1 B> 1 0^inf`
