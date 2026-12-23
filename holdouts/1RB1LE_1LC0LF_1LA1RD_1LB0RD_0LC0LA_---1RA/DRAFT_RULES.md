# Draft rule table: `1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F03. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A counter of counters: overflows at the left end grow a block by 4 cells and double in time exactly (gap 2D + 20), first two blocks grow together, then higher digits walk through runs of 01; epochs restart at 3.3·10^5, 3.8·10^8 and 5.1·10^8. Accelerated run: no halt in 4.31e10 steps.

**Why a rule table is or is not there yet.** At 10^9 steps the 163 visits to the tape ends show 69 different kinds of change (22 of them first seen in the second half); the 10 most common cover only 62%. A visit often changes the tape far from the end the head came from (27% of visits change a word in the far half; median 3 words changed, 90th percentile 11): the interior is rewritten all the time, as in a gas of moving defects, not only at the ends. The number of words on the tape keeps growing (1 → 51 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (setting 2b, about 10^7 steps) gave too few end visits to compare.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 165 of 165 visits (from step 1). **Verdict: scattered** (many kinds of change, none dominant). Kinds: 69 in 163 consecutive same-side pairs; top 5 cover 53%, top 10 62%, kinds seen 3 or more times 61%. Cells not in repeated words: 3.3%.

Words: `a = 1`, `b = 01`, `c = 101111`, `d = 10111110`, `e = 0`, `f = 1000`

Last tape (from the left): `a^94 0 a^61 b^6 a^16 0 a^5 0 a^5 b^3 a^8 b^2 a^4 0 a^5 0 a^5 b^2 a^4 b^10 a^12 0 a^5 0 a^5 b^2 a^4 b^2 a^4 0 a^9 b^2 a^4 b^7 a^4 0 a^5 b^3 a^4 0 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 47 | L A→E | N1 a | at N0: `10` → `∅` | x0 at N1 → x0 + 5 | 15 |
| 2 | 20 | L E→A | N0 a, N2 a, N3 b | at N0: `∅` → `10` | x0 at N0 → x0 − 1; x1 at N2 → x1 + 4; x2 at N3 → x2 − 2 | 141, 317, 669, … |
| 3 | 9 | L E→E | N2 a, N4 a, N5 b |  | x0 at N2 → x0 + 4; x1 at N4 → x1 + 4; x2 at N5 → x2 − 2 | 156, 332, 684, … |
| 4 | 5 | R D→B | N2 a | at N1: `e^* 1` → `∅` | x0 at N2 → x0 + 9 | 68 |
| 5 | 5 | L E→E | N2 a, N6 a, N7 b |  | x0 at N2 → x0 + 4; x1 at N6 → x1 + 4; x2 at N7 → x2 − 2 | 5612, 11244, 180204, … |
| 6 | 4 | L A→E | N1 b | at N0: `1` → `a^*` | x0 at N1 → x0 − 1; z0 → 6 | 15 |
| 7 | 3 | L E→A | N1 b | at N0: `a^*` → `c^* 1` | x0 at N1 → x0 − 3; z0 → 2 | 53 |
| 8 | 3 | L A→E | none | at N0: `c^* 1` → `a^* 0 a^*` | z0 → 10; z1 → 5 | 15 |
| 9 | 3 | L E→A | N0 a, F7 b, F5 b | at N0: `∅` → `10` | x0 at N0 → x0 − 1; x1 at F7 → x1 + 2; x2 at F5 → x2 − 2 | 842141, 1684301, 3368621 |
| 10 | 2 | L E→A | N4 a | at N0: `a^* 0 a^* b^*` → `10 a^* 0` | x0 at N4 → ? (Δ 13..61); z0 → ? (13..61) | 317, 1441757 |

**Phase level, side L.** 7 phase starts (a change of a kind not seen in the last four), 6 kinds of change between consecutive starts, top 10 cover 100%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1 | L E→E | N0 a, F0 a | at N3: `b^* a^* b^* a^* b^* a^* b^* a^* 0 a^* b^*` → `0 a^* b^* a^* 0 a^* 0 a^* 0 a^* b^* a^* 0 a^* b^* a^* 0 a^* 0` | x0 at N0 → x0 − 12; x1 at F0 → x1 + 1; z0 → 9; z1 → 14; z2 → 24; z3 → 9; z4 → 5; z5 → 5; z6 → 3; z7 → 4; z8 → 13; z9 → 14; … | 100261 |
| 2 | 1 | L E→E | N2 a, N4 a, N5 b, N6 a, M a | at N7: `0 a^* 0 a^* 0 a^* b^*` → `b^* a^* 0 a^* 0 a^* 0` | x0 at N2 → x0 + 40; x1 at N4 → x1 + 28; x2 at N5 → x2 − 12; x3 at N6 → x3 − 16; x4 at M → x4 + 5; z0 → 7; z1 → 8; z2 → 5; z3 → 5 | 360168 |
| 3 | 1 | L E→A | F0 a | at N0: `a^* 0 a^* 0 a^* b^* a^* b^* a^* 0 a^* 0 a^* 0 a^* 0 a^* b^* a^* 0 a^* 0` → `10 a^* b^* a^* b^* a^* b^* a^* b^* a^* 0 a^* b^* a^* 0 a^* b^* a^* 0 a^* b^* a^* b^* a^* b^* a^* 0 a^* b^*` | x0 at F0 → x0 − 1; z0 → 13; z1 → 3; z2 → 8; z3 → 5; z4 → 20; z5 → 4; z6 → 20; z7 → 9; z8 → 4; z9 → 37; z10 → 13; … | 377644960 |
| 4 | 1 | L A→A | N1 a, N3 a, M a, F7 b, F5 b | at N4: `b^* a^* b^* a^* b^* a^* 0 a^* b^* a^* 0 a^* b^* a^* 0 a^* b^*` → `0 a^* b^* a^* b^* a^* 0 a^* b^* a^* 0 a^* b^* a^* 0 a^* 0 a^* 0 a^* 0` | x0 at N1 → x0 + 24; x1 at N3 → x1 + 8; x2 at M → x2 + 1; x3 at F7 → x3 + 1; x4 at F5 → x4 − 4; z0 → 21; z1 → 4; z2 → 20; z3 → 9; z4 → 4; z5 → 37; z6 → 13; … | 1581052 |
| 5 | 1 | L A→E | F6 a, F5 b | at N0: `10 a^* b^* a^* 0 a^* b^* a^* b^* a^* 0 a^* b^* a^* 0 a^* b^* a^* 0 a^* 0 a^* 0 a^* 0 a^* b^*` → `a^* 0 a^* b^* a^* b^* a^* 0 a^* b^* a^* b^* a^* 0 a^* 0 a^* b^* a^* b^* a^* 0 a^* 0 a^* b^* a^* b^* a^* 0 a^* b^* a^* b^* a^* 0 a^* b^* a^* 0 a^* 0 a^* 0` | x0 at F6 → x0 + 1; x1 at F5 → x1 + 9; z0 → 14; z1 → 9; z2 → 26; z3 → 4; z4 → 4; z5 → 16; z6 → 5; z7 → 6; z8 → 8; z9 → 2; … | 133960434 |
| 6 | 1 | L E→A | N0 a, N2 a, N3 b, N4 a, N5 b, N6 a, M b | at N0: `∅` → `10` | x0 at N0 → x0 + 67; x1 at N2 → x1 + 52; x2 at N3 → x2 − 20; x3 at N4 → x3 + 4; x4 at N5 → x4 + 1; x5 at N6 → x5 − 12; x6 at M → x6 − 3 | 92274117 |

Accelerated run: too few events (setting 2b, 10^7 steps).

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA` and `python3 tools/ruledraft/deepview.py 1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA`.
