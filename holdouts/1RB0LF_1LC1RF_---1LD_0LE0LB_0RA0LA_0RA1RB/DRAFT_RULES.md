# Draft rule table: `1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F07. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** Between long reorganising sweeps the tape is a list of digits in which each round trip inserts a 2 at the front and takes 1 off the last digit (proved in Lean for every list); at each reorganisation nearly every digit d becomes 3d&minus;2 (a base-3 carry), and the sweeps grow fast: the seventh takes 2.9·10^10 steps, the tenth about 1.8·10^15; no halt so far. The rule for a whole reset is proved in Lean as a map on digit lists, and Lean's kernel follows the orbit through 101 resets: no halt in the first 10^95 steps. Some other digit lists do halt in a reset.

**Why a rule table is or is not there yet.** At 10^9 steps the visits to the tape ends follow 105 kinds of change, and the 10 most common cover 98% of them, so the run inside a phase is a short rule table (below). Changes stay near the ends (only 5% of visits reach the far half; median 3 words changed). The number of words on the tape keeps growing (1 → 680 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (rleaccel_rec, setting 6b) reached about 10^10 steps; between its phase starts there are 28 kinds of change in 46 phases.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 19855 of 19855 visits (from step 1). **Verdict: mostly** (a short table covers most of the run, with rare exceptions). Kinds: 105 in 19853 consecutive same-side pairs; top 5 cover 95%, top 10 98%, kinds seen 3 or more times 100%. Cells not in repeated words: 1.6%.

Words: `a = 110`, `b = 0101111`, `c = 0110110`, `d = 1`

Last tape (from the left): `b^99 0 a^2 10 d^4 0 a^2 10 d^4 0 a^2 10 d^4 0 a^2 10 d^4 0 a^2 10 d^4 0 a^2 10 d^4 0 a^2 10 d^4 0 a^2 10 d^4 0 a^2 10 d^4 0 a^2 10 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 8177 | R B→B | N3 a, N1 a |  | x0 at N3 → x0 − 1; x1 at N1 → x1 + 2 | 57, 81, 105, … |
| 2 | 5871 | R B→B | M a, M a, N1 a |  | x0 at M → x0 − 1; x1 at M → x1 + 3; x2 at N1 → x2 − 1 | 945, 969, 993, … |
| 3 | 4263 | R B→B | N7 a, N5 a, N1 a |  | x0 at N7 → x0 − 1; x1 at N5 → x1 + 3; x2 at N1 → x2 − 1 | 285, 309, 333, … |
| 4 | 265 | L D→D | N0 c, F1 a |  | x0 at N0 → x0 + 1; x1 at F1 → x1 − 1 | 1505, 1517, 1529, … |
| 5 | 262 | R B→B | F0 b, N1 a |  | x0 at F0 → x0 + 1; x1 at N1 → x1 − 1 | 1503, 1515, 1527, … |
| 6 | 169 | R B→B | M a, N1 a | at M: `0 d^*` → `∅` | x0 at M → x0 + 3; x1 at N1 → x1 − 1 | 1185, 1809, 3249, … |
| 7 | 166 | R B→B | M d, M a, N1 a | at M: `010` → `0` | x0 at M → x0 − 1; x1 at M → x1 + 3; x2 at N1 → x2 − 1 | 1209, 1833, 3273, … |
| 8 | 150 | R B→B | F0 b, M a, M a, M a, N5 a, N1 a | at N0: `∅` → `10 d^* 0 a^*` | x0 at F0 → x0 − 1; x1 at M → x1 − 6; x2 at M → x2 − 28; x3 at M → x3 + 10; x4 at N5 → x4 − 54; x5 at N1 → 80; z0 → 4; z1 → x0 + 95 | 12361, 12397, 12433, … |
| 9 | 96 | R B→B | M d, N1 a | at M: `∅` → `d^* 010` | x0 at M → x0 + 1; x1 at N1 → x1 − 1; z0 → 2 | 4225, 4309, 4393, … |
| 10 | 80 | R B→B | M a, N1 a | at M: `a^* 10` → `d^* 010` | x0 at M → x0 + 3; x1 at N1 → x1 − 1; z0 → 2 | 1161, 1785, 3225, … |

**Phase level, side R.** 115 phase starts (a change of a kind not seen in the last four), 20 kinds of change between consecutive starts, top 10 cover 91%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 68 | R B→B | M a, M a, N1 a | at M: `d^* 0 a^* 10` → `a^* 10 d^* 0` | x0 at M → x0 − 2; x1 at M → x1 + 3·y1 + 3; x2 at N1 → ? (Δ -735..-9); z0 → 5; z1 → 4 | 16093, 61453, 63505, … |
| 2 | 13 | R B→B | N7 a, N1 a | at N5: `d^* 0 a^* 10` → `a^* 10 d^* 0` | x0 at N7 → x0 − 2; x1 at N1 → 2·y1 + 4; z0 → 5; z1 → 4 | 1621, 10639, 84349, … |
| 3 | 10 | R B→B | M a, N5 a, N1 a | at M: `d^* 0 a^* 10` → `a^* 10 d^* 0` | x0 at M → x0 − 2; x1 at N5 → 3·y1 + 8; x2 at N1 → x2 − y1 − 3; z0 → 5; z1 → 4 | 7561, 46711, 63451, … |
| 4 | 3 | R B→B | F0 b, N5 a, N1 a | at N3: `d^* 0` → `∅` | x0 at F0 → x2 + 5; x1 at N5 → x1 − 2; x2 at N1 → 4 | 39765, 928290, 1769277 |
| 5 | 3 | R B→B | M a, M a, N5 a, N1 a | at N3: `d^* 0` → `∅` | x0 at M → ? (Δ -49..-12); x1 at M → 3·x3 + 11; x2 at N5 → x2 − 2; x3 at N1 → 4 | 281028, 1895241, 3589686 |
| 6 | 2 | R B→B | M a, N1 a | at M: `a^* 10 d^* 0 a^* 10` → `d^* 010 a^* 10 d^* 0` | x0 at M → x0 + 21; x1 at N1 → x1 − 8; z0 → 2; z1 → 2; z2 → 4 | 33016, 380152 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `6b` (block size and back symbol chosen by its probe), 992858 macro steps, about 10^10 machine steps, ended by budget. Each token is a run of one 6-cell block. 2022 end visits (10^6 to 10^10 steps); 156 kinds of change, top 10 cover 65%.

Blocks: `a = 001011`, `b = 110101`, `c = 111010`, `d = 111101`, `e = 011110`, `f = 101111`, `g = 010111`, `h = 101011`, `i = 101101`, `j = 110110`, `k = 011011`, `l = 111011`, `m = 011010`, `n = 001101`, `o = 100110`, `p = 110011`, `q = 011001`, `r = 101100`, `s = 011000`, `t = 000010`, `u = 110111`, `v = 101110`, `w = 010110`, `x = 011101`, `y = 101010`

Last tape: `t^1 d^1 e^1 f^1 g^1 h^1 b^1 c^1 d^1 e^1 f^1 g^1 i^1 h^1 j^1 b^1 l^1 m^1 d^1 i^1 e^1 j^1 f^1 k^1 g^1 i^1 h^1 j^1 b^1 l^1 m^1 d^1 i^1 e^1 j^1 f^1 k^1 g^1 i^1 h^1 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 358 | R F→F | M k, M j, N0 k |  | x0 at M → x0 − 1; x1 at M → x1 + 3; x2 at N0 → x2 − 1 | 264594, 264690, 264786, … |
| 2 | 344 | R F→F | M j, M i, N0 k |  | x0 at M → x0 − 1; x1 at M → x1 + 3; x2 at N0 → x2 − 1 | 276234, 276330, 276426, … |
| 3 | 261 | R F→F | M i, M k, N0 k |  | x0 at M → x0 − 1; x1 at M → x1 + 3; x2 at N0 → x2 − 1 | 37578, 287970, 288066, … |
| 4 | 64 | R A→A | M j, M i, N0 j |  | x0 at M → ? (Δ -1064..-1); x1 at M → ? (Δ 3..3192); x2 at N0 → ? (Δ -1064..-1) | 114042, 133602, 133698, … |
| 5 | 53 | R B→B | M i, M k, N0 i |  | x0 at M → ? (Δ -36..-1); x1 at M → ? (Δ 3..108); x2 at N0 → ? (Δ -36..-1) | 8106, 69354, 77274, … |
| 6 | 53 | R B→B | M j, M i, N0 i |  | x0 at M → ? (Δ -11..-1); x1 at M → ? (Δ 3..33); x2 at N0 → ? (Δ -11..-1) | 10650, 77250, 81162, … |
| 7 | 48 | R B→B | M k, M j, N0 i |  | x0 at M → ? (Δ -21..-1); x1 at M → ? (Δ 3..63); x2 at N0 → ? (Δ -21..-1) | 9378, 73218, 75882, … |
| 8 | 46 | R F→F | M k, N0 k | at M: `i^*` → `∅` | x0 at M → x0 + 3; x1 at N0 → x1 − 1 | 264282, 295074, 299754, … |

**Phase level, side R.** 47 phase starts, 28 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 11 | R F→F | M j, M i, N0 k | at M: `b^* l^* k^* m^* d^* i^* e^* j^* f^* k^* g^* i^* h^* j^*` → `i^* h^* j^* b^* l^* k^* m^* d^* i^* e^* j^* f^* k^* g^*` | x0 at M → x0 − 1; x1 at M → x1 + 9; x2 at N0 → x2 − 27; z0 → 4; z1 → 1; z2 → 13; z3 → 1; z4 → 1; z5 → 12; z6 → 1; z7 → 1; z8 → 13; … | 55611762, 55685634, 55759506, … |
| 2 | 2 | R B→B | M k, M k, N0 i | at M: `g^* i^*` → `w^* j^* f^*` | x0 at M → x0 − 2; x1 at M → x1 + 36; x2 at N0 → x2 − 14; z0 → 1; z1 → 5; z2 → 1 | 1109440, 1220320 |
| 3 | 2 | R B→B | M j, M j, N0 i | at M: `f^* k^* w^*` → `b^* i^* e^*` | x0 at M → x0 − 2; x1 at M → x1 + 35; x2 at N0 → x2 − 13; z0 → 1; z1 → 4; z2 → 1 | 1047346, 1150306 |
| 4 | 2 | R B→B | M i, M i, N0 i | at M: `e^* j^* b^*` → `k^* m^* d^*` | x0 at M → x0 − 2; x1 at M → x1 + 36; x2 at N0 → x2 − 14; z0 → 5; z1 → 1; z2 → 1 | 1146400, 1257280 |
| 5 | 2 | R B→B | M k, M k, N0 i | at M: `m^* d^* i^*` → `w^* j^* b^* l^*` | x0 at M → x0 − 2; x1 at M → x1 + 34; x2 at N0 → x2 − 14; z0 → 1; z1 → 6; z2 → 1; z3 → 1 | 1165564, 1276444 |
| 6 | 2 | R B→B | M j, M j, N0 i | at M: `l^* k^* w^*` → `i^* h^*` | x0 at M → x0 − 2; x1 at M → x1 + 34; x2 at N0 → x2 − 13; z0 → 5; z1 → 1 | 1099462, 1202422 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB` and `python3 tools/ruledraft/deepview.py 1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB`.
