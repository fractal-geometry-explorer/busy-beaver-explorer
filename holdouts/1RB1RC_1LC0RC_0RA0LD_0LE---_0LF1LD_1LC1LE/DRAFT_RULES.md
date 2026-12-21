# Draft rule table: `1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F07. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** Separators on a lattice of 10s move like particles (half of them one cell pair per bounce, walls at half speed) and collide; whole bounces proved in Lean for every list of blocks, no halt in 9.1·10^40 steps (exact accelerated simulation); open.

**Why a rule table is or is not there yet.** At 10^9 steps the 19999 visits to the tape ends show 100 different kinds of change (14 of them first seen in the second half); the 10 most common cover only 94%. Changes stay near the ends (only 1% of visits reach the far half; median 3 words changed). The accelerated run (rleaccel_rec, setting 2) reached about 10^9 steps; between its phase starts there are 28 kinds of change in 38 phases, and 10 exponent laws of the common kinds are not affine in one or two old exponents (with residues up to 8).

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 20000 of 59774 visits (from step 578100041). **Verdict: scattered** (many kinds of change, none dominant). Kinds: 100 in 19999 consecutive same-side pairs; top 5 cover 84%, top 10 94%, kinds seen 3 or more times 100%. Cells not in repeated words: 0.1%.

Words: `a = 10`

Last tape (from the left): `0 a^3812 0 a^5532 0 a^3246 0 a^4 01 a^2474 0 a^262 01 a^1202 0 a^567 01 a^1555 0 a^1062 0 a^3783 0 a^718 0 a^1314 0 a^349 00 a^319 0 a^81 0 a^228 0 a^10 0 a^258 0 a^1955 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 5778 | L E→E | N1 a, N3 a | at N4: `00` → `01` | x0 at N1 → x0 + 2; x1 at N3 → x1 − 1 | 48, 60, 72, … |
| 2 | 5776 | L E→E | N1 a, N5 a | at N4: `01` → `00` | x0 at N1 → x0 + 2; x1 at N5 → x1 − 1 | 54, 66, 78, … |
| 3 | 2285 | L E→E | N1 a, N3 a, N5 a, M a | at M: `01` → `00` | x0 at N1 → x0 + 2; x1 at N3 → x1 − 1; x2 at N5 → x2 + 1; x3 at M → x3 − 1 | 6374, 6386, 6398, … |
| 4 | 2285 | L E→E | N1 a, N3 a, N5 a, N7 a | at M: `00` → `01` | x0 at N1 → x0 + 2; x1 at N3 → x1 − 1; x2 at N5 → x2 + 1; x3 at N7 → x3 − 1 | 6368, 6380, 6392, … |
| 5 | 763 | L E→E | N1 a, N3 a, N5 a, N7 a, M a, M a | at M: `00` → `01` | x0 at N1 → x0 + 2; x1 at N3 → x1 − 1; x2 at N5 → x2 + 1; x3 at N7 → x3 − 1; x4 at M → x4 + 1; x5 at M → x5 − 1 | 24816, 24828, 24840, … |
| 6 | 762 | L E→E | N1 a, N3 a, N5 a, N7 a, M a, M a | at M: `01` → `00` | x0 at N1 → x0 + 2; x1 at N3 → x1 − 1; x2 at N5 → x2 + 1; x3 at N7 → x3 − 1; x4 at M → x4 + 1; x5 at M → x5 − 1 | 24822, 24834, 24846, … |
| 7 | 339 | L E→E | N1 a, N3 a, N5 a, N7 a, M a, M a, M a, M a | at M: `00` → `01` | x0 at N1 → x0 + 2; x1 at N3 → x1 − 1; x2 at N5 → x2 + 1; x3 at N7 → x3 − 1; x4 at M → x4 + 1; x5 at M → x5 − 1; x6 at M → x6 + 1; x7 at M → x7 − 1 | 28436, 28448, 28460, … |
| 8 | 338 | L E→E | N1 a, N3 a, N5 a, N7 a, M a, M a, M a, M a | at M: `01` → `00` | x0 at N1 → x0 + 2; x1 at N3 → x1 − 1; x2 at N5 → x2 + 1; x3 at N7 → x3 − 1; x4 at M → x4 + 1; x5 at M → x5 − 1; x6 at M → x6 + 1; x7 at M → x7 − 1 | 28442, 28454, 28466, … |
| 9 | 275 | L E→E | many M a, many N a | at M: `00` → `01` |  | 47796, 47808, 47820, … |
| 10 | 275 | L E→E | many M a, many N a | at M: `01` → `00` |  | 47802, 47814, 47826, … |

**Phase level, side L.** 34 phase starts (a change of a kind not seen in the last four), 26 kinds of change between consecutive starts, top 10 cover 52%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 3 | L E→E | N3 a, N5 a, N7 a, M a | at N4: `00` → `0` | x0 at N3 → ? (Δ 2172..5577); x1 at N5 → ? (Δ -1855..-261); x2 at N7 → x2 − 1; x3 at M → ? (Δ -2..-1) | 15521801, 23475805, 69273601 |
| 2 | 2 | L E→E | N3 a, N5 a, N7 a, M a, M a, M a, M a, M a, M a, M a, M a, M a | at N4: `00` → `0` | x0 at N3 → ? (Δ 21..183); x1 at N5 → ? (Δ -57..-3); x2 at N7 → x2 − 2; x3 at M → x3 + 2; x4 at M → x4 − 2; x5 at M → x5 + 2; x6 at M → x6 − 2; x7 at M → x7 + 2; x8 at M → x8 − 2; x9 at M → x9 + 2; x10 at M → x10 − 1; x11 at M → x11 − 1 | 77793, 154857 |
| 3 | 2 | L E→E | many M a, many N a | at N4: `0` → `00` |  | 6561499, 6775189 |
| 4 | 2 | L E→E | many M a, many N a | at N4: `00` → `0` |  | 1167537, 1670257 |
| 5 | 2 | L E→E | many M a, many N a | at M: `0` → `00` |  | 5745467, 11155723 |
| 6 | 2 | L E→E | N3 a, N5 a, N7 a, M a | at N4: `0` → `00` | x0 at N3 → ? (Δ 442..932); x1 at N5 → ? (Δ 434..924); x2 at N7 → ? (Δ -463..-218); x3 at M → ? (Δ -463..-218) | 3364791, 19748981 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `2` (block size and back symbol chosen by its probe), 387713 macro steps, about 10^9 machine steps, ended by budget. Each token is a run of one 2-cell block. 4000 end visits (10^8 to 10^9 steps); 205 kinds of change, top 10 cover 80%.

Blocks: `a = 01`, `b = 00`, `c = 10`, `d = 11`

Last tape: `a^434 b^1 c^148 a^370 b^1 c^60 a^927 b^1 c^880 a^8651 b^1 c^1672 a^5579 b^1 c^3200 a^2524 b^1 c^1410 a^1651 b^1 c^399 a^4446 b^1 c^55 a^2088 b^1 c^110 a^1 c^140 a^1945 b^1 c^1095 a^1404 b^1 c^633 a^3677 b^1 c^1338 a^943 b^1 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 778 | L F→F | many M a, many M c, many N a, many N c | at M: `b^*` → `a^*` | z0 → 1 | 47796, 47808, 47820, … |
| 2 | 772 | L F→F | many M a, many M c, many N a, many N c | at M: `a^*` → `b^*` | z0 → 1 | 47802, 47814, 47826, … |
| 3 | 318 | L E→E | many M a, many M c, many N a, many N c | at M: `∅` → `d^*` | z0 → 1 | 38188, 38272, 38284, … |
| 4 | 279 | L F→F | N0 a, N2 c, N3 a, N5 c, N6 a, M c, M a, M c, M a, M c | at M: `b^*` → `a^*` | x0 at N0 → x0 + 2; x1 at N2 → x1 − 1; x2 at N3 → x2 + 1; x3 at N5 → x3 − 1; x4 at N6 → x4 + 1; x5 at M → x5 − 1; x6 at M → x6 + 1; x7 at M → x7 − 1; x8 at M → x8 + 1; x9 at M → x9 − 1; z0 → 1 | 4568, 4580, 4592, … |
| 5 | 277 | L F→F | N0 a, N2 c, N3 a, N5 c, N6 a, M c, M a, M c, M a, M c | at M: `a^*` → `b^*` | x0 at N0 → x0 + 2; x1 at N2 → x1 − 1; x2 at N3 → x2 + 1; x3 at N5 → x3 − 1; x4 at N6 → x4 + 1; x5 at M → x5 − 1; x6 at M → x6 + 1; x7 at M → x7 − 1; x8 at M → x8 + 1; x9 at M → x9 − 1; z0 → 1 | 4574, 4586, 4918, … |
| 6 | 187 | L E→E | N0 c, N1 a, N3 c, N4 a, N6 c, N7 a, M c, M a, M c, M a, M a | at M: `∅` → `d^*` | x0 at N0 → x0 + 2; x1 at N1 → x1 − 1; x2 at N3 → x2 + 1; x3 at N4 → x3 − 1; x4 at N6 → x4 + 1; x5 at N7 → x5 − 1; x6 at M → x6 + 1; x7 at M → x7 − 1; x8 at M → x8 + 1; x9 at M → x9 − 1; x10 at M → x10 − 1; z0 → 1 | 8636, 8648, 8660, … |
| 7 | 187 | L E→E | N0 c, N1 a, N3 c, N4 a, N6 c, N7 a, M c, M a, M c | at M: `d^*` → `∅` | x0 at N0 → x0 + 2; x1 at N1 → x1 − 1; x2 at N3 → x2 + 1; x3 at N4 → x3 − 1; x4 at N6 → x4 + 1; x5 at N7 → x5 − 1; x6 at M → x6 + 1; x7 at M → x7 − 1; x8 at M → x8 + 1 | 8642, 8654, 8666, … |
| 8 | 184 | L E→E | N0 c, N1 a, N3 c, N4 a, N6 c, N7 a, M c, M a, M c, M a, M c | at M: `d^*` → `∅` | x0 at N0 → x0 + 2; x1 at N1 → x1 − 1; x2 at N3 → x2 + 1; x3 at N4 → x3 − 1; x4 at N6 → x4 + 1; x5 at N7 → x5 − 1; x6 at M → x6 + 1; x7 at M → x7 − 1; x8 at M → x8 + 1; x9 at M → x9 − 1; x10 at M → x10 + 1 | 38278, 38290, 38302, … |

**Phase level, side L.** 39 phase starts, 28 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 6 | L F→F | many M a, many M c, many N a, many N c |  |  | 2465012, 7942726, 8231756, … |
| 2 | 3 | L F→F | N2 c, N3 a, N5 c, N6 a, M c, M a, M c, M a, M c, M c |  | x0 at N2 → ? (Δ 30..1348); x1 at N3 → ? (Δ -25..221); x2 at N5 → ? (Δ -357..67); x3 at N6 → ? (Δ 6..358); x4 at M → ? (Δ -358..-7); x5 at M → ? (Δ 8..358); x6 at M → ? (Δ -358..-8); x7 at M → ? (Δ 8..358); x8 at M → ? (Δ -179..-4); x9 at M → ? (Δ -179..-4) | 54526, 175348, 18876920 |
| 3 | 2 | L E→E | N1 a, N3 c, N4 a, N6 c, N7 a, M c, M a, M c, M a, M a | at M: `∅` → `d^*` | x0 at N1 → ? (Δ -441..1812); x1 at N3 → ? (Δ 485..1212); x2 at N4 → ? (Δ 1253..3550); x3 at N6 → ? (Δ -522..838); x4 at N7 → ? (Δ -239..1084); x5 at M → ? (Δ -212..239); x6 at M → ? (Δ -239..-12); x7 at M → ? (Δ 13..239); x8 at M → ? (Δ -120..-7); x9 at M → ? (Δ -120..-7); z0 → 1 | 35139944, 78572234 |
| 4 | 2 | L E→E | many M a, many M c, many N a, many N c |  |  | 1343320, 5519870 |
| 5 | 2 | L E→E | many F a, many F c, many M a, many M c, many N a, many N c |  |  | 3896210, 5231794 |
| 6 | 1 | L F→F | many M a, many M c, many N a, many N c | at M: `b^*` → `a^*` | z0 → 1 | 2618844 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE` and `python3 tools/ruledraft/deepview.py 1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE`.
