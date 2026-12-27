# Draft rule table: `1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F06. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A bouncer on the left feeds a list of counters (01)^n separated by 1 1 1: at each new cell on the right, the j-th counter from the right loses exactly 2^j, up to a point where the list is rebuilt; when the whole list pays, a new counter is born and the wall is 2^(k+3) - 3.

**Why a rule table is or is not there yet.** At 10^9 steps the 19998 visits to the tape ends show 45 different kinds of change (11 of them first seen in the second half); the 10 most common cover only 100%. Changes stay near the ends (only 2% of visits reach the far half; median 3 words changed). The accelerated run (rleaccel_rec, setting 6b) reached about 10^8 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 20000 of 39943 visits (from step 166689836). **Verdict: scattered** (many kinds of change, none dominant). Kinds: 45 in 19998 consecutive same-side pairs; top 5 cover 97%, top 10 100%, kinds seen 3 or more times 100%. Cells not in repeated words: 0.0%.

Words: `a = 10`

Last tape (from the left): `1 a^2260 0 a^2632 0 a^9667 1 a^3329 0 a^55 1 a^7197 0 a^1712 0 a^5887 1 a^1264 1 a^2572 1 a^289 0 a^2766 1 a^372 1100`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 9994 | L C→C | N1 a, N3 a | at N2: `1` → `0` | x0 at N1 → x0 + 2; x1 at N3 → x1 − 1 | 28, 52, 76, … |
| 2 | 4990 | L C→C | N1 a, N5 a | at N2: `0 a^* 1` → `1 a^* 0` | x0 at N1 → x0 + 2; x1 at N5 → x1 − 1; z0 → y0 | 14818, 14854, 14890, … |
| 3 | 2494 | L C→C | N1 a, N7 a | at N2: `0 a^* 0 a^* 1` → `1 a^* 1 a^* 0` | x0 at N1 → x0 + 2; x1 at N7 → x1 − 1; z0 → y0; z1 → y1 | 27250, 27310, 27370, … |
| 4 | 1247 | L C→C | N1 a, M a | at N2: `0 a^* 0 a^* 0 a^* 1` → `1 a^* 1 a^* 1 a^* 0` | x0 at N1 → x0 + 2; x1 at M → x1 − 1; z0 → y0; z1 → y1; z2 → y2 | 29650, 29758, 29866, … |
| 5 | 624 | L C→C | N1 a, M a | at N2: `0 a^* 0 a^* 0 a^* 0 a^* 1` → `1 a^* 1 a^* 1 a^* 1 a^* 0` | x0 at N1 → x0 + 2; x1 at M → x1 − 1; z0 → y0; z1 → y1; z2 → y2; z3 → y3 | 38926, 39130, 39334, … |
| 6 | 311 | L C→C | N1 a, M a | at N2: `0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 1` → `1 a^* 1 a^* 1 a^* 1 a^* 1 a^* 0` | x0 at N1 → x0 + 2; x1 at M → x1 − 1; z0 → y0; z1 → y1; z2 → y2; z3 → y3; z4 → y4 | 41626, 42022, 42418, … |
| 7 | 143 | L C→C | N1 a, M a | at N2: `0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 1` → `1 a^* 1 a^* 1 a^* 1 a^* 1 a^* 1 a^* 0` | x0 at N1 → x0 + 2; x1 at M → x1 − 1; z0 → y0; z1 → y1; z2 → y2; z3 → y3; z4 → y4; z5 → y5 | 75130, 75910, 76690, … |
| 8 | 40 | L C→C | N1 a, F7 a | at N2: `0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 1` → `1 a^* 1 a^* 1 a^* 1 a^* 1 a^* 1 a^* 1 a^* 0` | x0 at N1 → x0 + 2; x1 at F7 → x1 − 1; z0 → y0; z1 → y1; z2 → y2; z3 → y3; z4 → y4; z5 → y5; z6 → 2·x1 − 3881 | 83890, 85438, 86986, … |
| 9 | 31 | L C→C | N1 a, M a | at N2: `0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 1` → `1 a^* 1 a^* 1 a^* 1 a^* 1 a^* 1 a^* 1 a^* 0` | x0 at N1 → x0 + 2; x1 at M → x1 − 1; z0 → y0; z1 → y1; z2 → y2; z3 → y3; z4 → y4; z5 → y5; z6 → y6 | 118162, 119710, 121258, … |
| 10 | 20 | L C→C | N1 a, F5 a | at N2: `0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 1` → `1 a^* 1 a^* 1 a^* 1 a^* 1 a^* 1 a^* 1 a^* 1 a^* 0` | x0 at N1 → x0 + 2; x1 at F5 → x1 − 1; z0 → y0; z1 → y1; z2 → y2; z3 → y3; z4 → y4; z5 → y5; z6 → 4·x1 + 106; z7 → 2·x1 + 1993 | 100486, 103570, 106654, … |

**Phase level, side L.** 4981 phase starts (a change of a kind not seen in the last four), 35 kinds of change between consecutive starts, top 10 cover 99%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 2488 | L C→C | N1 a, N3 a, N5 a, N7 a | at N6: `1` → `0` | x0 at N1 → x0 + 8; x1 at N3 → x1 − 2; x2 at N5 → x2 − 1; x3 at N7 → x3 − 1 | 46096, 46420, 46744, … |
| 2 | 1242 | L C→C | N1 a, N3 a, N5 a, M a | at N6: `0 a^* 1` → `1 a^* 0` | x0 at N1 → x0 + 8; x1 at N3 → x1 − 2; x2 at N5 → x2 − 1; x3 at M → x3 − 1; z0 → y0 | 55444, 56080, 56716, … |
| 3 | 622 | L C→C | N1 a, N3 a, N5 a, M a | at N6: `0 a^* 0 a^* 1` → `1 a^* 1 a^* 0` | x0 at N1 → x0 + 8; x1 at N3 → x1 − 2; x2 at N5 → x2 − 1; x3 at M → x3 − 1; z0 → y0; z1 → y1 | 64984, 66244, 67504, … |
| 4 | 310 | L C→C | N1 a, N3 a, N5 a, M a | at N6: `0 a^* 0 a^* 0 a^* 1` → `1 a^* 1 a^* 1 a^* 0` | x0 at N1 → x0 + 8; x1 at N3 → x1 − 2; x2 at N5 → x2 − 1; x3 at M → x3 − 1; z0 → y0; z1 → y1; z2 → y2 | 69664, 72172, 74680, … |
| 5 | 143 | L C→C | N1 a, N3 a, N5 a, M a | at N6: `0 a^* 0 a^* 0 a^* 0 a^* 1` → `1 a^* 1 a^* 1 a^* 1 a^* 0` | x0 at N1 → x0 + 8; x1 at N3 → x1 − 2; x2 at N5 → x2 − 1; x3 at M → x3 − 1; z0 → y0; z1 → y1; z2 → y2; z3 → y3 | 101716, 106720, 109624, … |
| 6 | 40 | L C→C | N1 a, N3 a, N5 a, F7 a | at N6: `0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 1` → `1 a^* 1 a^* 1 a^* 1 a^* 1 a^* 0` | x0 at N1 → x0 + 8; x1 at N3 → x1 − 2; x2 at N5 → x2 − 1; x3 at F7 → x3 − 1; z0 → y0; z1 → y1; z2 → y2; z3 → y3; z4 → 2·x3 − 3881 | 112588, 120304, 122584, … |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `6b` (block size and back symbol chosen by its probe), 176560 macro steps, about 10^8 machine steps, ended by budget. Each token is a run of one 6-cell block. 4000 end visits (10^7 to 10^8 steps); 616 kinds of change, top 10 cover 28%.

Blocks: `a = 101010`, `b = 110101`, `c = 010101`, `d = 010100`, `e = 101101`, `f = 011010`, `g = 101011`, `h = 010110`, `i = 101100`, `j = 101001`, `k = 010010`, `l = 001010`, `m = 100101`, `n = 011001`, `o = 101000`, `p = 001101`, `q = 101111`, `r = 011110`, `s = 111101`, `t = 111010`, `u = 000001`, `v = 010111`, `w = 110000`, `x = 100000`, `y = 001011`, `z = 011011`

Last tape: `a^324 m^1 c^397 k^1 a^259 j^1 c^578 f^1 a^188 b^1 c^1866 l^1 a^472 j^1 c^883 l^1 a^108 j^1 c^928 h^1 a^127 w^1`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 176 | L D→D | N1 c | at N2: `h^* a^* b^*` → `k^* a^* m^*` | x0 at N1 → x0 + 2; z0 → 1; z1 → y1 − 1; z2 → 1 | 714, 1110, 1506, … |
| 2 | 166 | L D→D | N1 c | at N2: `f^* a^* e^*` → `l^* a^* j^*` | x0 at N1 → x0 + 2; z0 → 1; z1 → y1 − 1; z2 → 1 | 834, 1230, 1626, … |
| 3 | 144 | L D→D | N1 c | at N2: `h^* a^* e^*` → `k^* a^* j^*` | x0 at N1 → x0 + 2; z0 → 1; z1 → y1 − 1; z2 → 1 | 1962, 2250, 2358, … |
| 4 | 127 | L C→C | N0 a, N3 a | at N1: `b^* c^*` → `c^* l^*` | x0 at N0 → x0 + 2; x1 at N3 → x1 − 1; z0 → y1; z1 → 1 | 1062, 1458, 1854, … |
| 5 | 95 | L C→C | N0 a | at N1: `e^* c^* f^*` → `m^* c^* k^*` | x0 at N0 → x0 + 2; z0 → 1; z1 → y1 − 1; z2 → 1 | 738, 1134, 1530, … |
| 6 | 90 | L D→D | N1 c, N6 a | at N2: `k^* a^* e^* c^*` → `h^* a^* b^* c^* l^*` | x0 at N1 → x0 + 2; x1 at N6 → x1 − 1; z0 → 1; z1 → y1; z2 → 1; z3 → y3 − 1; z4 → 1 | 11820, 12504, 13188, … |
| 7 | 87 | L D→D | N1 c | at N2: `h^* a^* c^* h^*` → `k^* a^* e^* c^* d^*` | x0 at N1 → x0 + 2; z0 → 1; z1 → y1 − 1; z2 → 1; z3 → y2 − 1; z4 → 1 | 8118, 8874, 9630, … |
| 8 | 87 | L D→D | N1 c | at N2: `k^* a^* m^* c^* f^*` → `h^* a^* c^* k^*` | x0 at N1 → x0 + 2; z0 → 1; z1 → y1; z2 → y3; z3 → 1 | 12336, 13020, 13704, … |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC` and `python3 tools/ruledraft/deepview.py 1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC`.

## Visit rules proved in Lean

`lean/VisitRules.lean` (generated by `tools/ruledraft/autoprove.py`): 2 rules, each for every value of its variables and any tape beyond its window; together they apply to 9988 of the 19998 observed consecutive visits.

- `visit_L_1` (4991 visits): `0^inf C> 1 (10)^v1+2 1 (10)^v3+2 1 R` → `0^inf C> 1 (10)^v1+4 0 (10)^v3+1 1 R`
- `visit_L_2` (4997 visits): `0^inf C> 1 (10)^v1+2 1 (10)^v3+2 0 R` → `0^inf C> 1 (10)^v1+4 0 (10)^v3+1 0 R`
