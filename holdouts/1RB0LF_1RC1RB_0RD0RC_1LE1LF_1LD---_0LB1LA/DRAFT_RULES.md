# Draft rule table: `1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F08. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A bouncer that rewrites the long block on every sweep while a counter on the left ticks like an odometer; when the block is used up the zeros become the next block, so K doubles each phase (K' = 2K + 2, plus 8 at rare events) and each phase lasts about 4 times longer.

**Why a rule table is or is not there yet.** At 10^9 steps the 15996 visits to the tape ends show 185 different kinds of change (32 of them first seen in the second half); the 10 most common cover only 93%. Changes stay near the ends (only 9% of visits reach the far half; median 3 words changed). The number of words on the tape keeps growing (1 → 13 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (rleaccel_rec, setting 2b) reached about 10^9 steps; between its phase starts there are 51 kinds of change in 995 phases, a candidate phase map.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 15998 of 15998 visits (from step 1). **Verdict: scattered** (many kinds of change, none dominant). Kinds: 185 in 15996 consecutive same-side pairs; top 5 cover 85%, top 10 93%, kinds seen 3 or more times 99%. Cells not in repeated words: 0.0%.

Words: `a = 0`, `b = 1`, `c = 0011`

Last tape (from the left): `b^13 a^3 b^10 a^3 b^9 a^3 b^3 a^4 b^26 a^3 b^21817 a^10155 1`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 7625 | R C→C | N3 a, N2 b, N1 a |  | x0 at N3 → ? (Δ -1..5); x1 at N2 → ? (Δ -3..-1); x2 at N1 → x2 + 4 | 74, 82, 114, … |
| 2 | 3295 | R C→C | N4 b, N2 b, N1 a |  | x0 at N4 → x0 + 1; x1 at N2 → x1 − 3; x2 at N1 → x2 + 4 | 1698, 1714, 1730, … |
| 3 | 1320 | R C→C | N5 a, N3 a, N2 b, N1 a |  | x0 at N5 → ? (Δ -4..-1); x1 at N3 → ? (Δ 2..5); x2 at N2 → x2 − 3; x3 at N1 → x3 + 4 | 242, 1722, 1754, … |
| 4 | 670 | R C→C | N5 a, N4 b, N3 a, N2 b, N1 a | at N0: `∅` → `b^* a^*` | x0 at N5 → x0 − 4; x1 at N4 → 2; x2 at N3 → x2 + 1; x3 at N2 → x1 − 2; x4 at N1 → 4; z0 → x3 − 3; z1 → x4 + 4 | 1762, 1826, 1890, … |
| 5 | 669 | R C→C | N3 a, N2 b, N1 a | at N0: `∅` → `b^* a^*` | x0 at N3 → x0 − 4; x1 at N2 → 2; x2 at N1 → 3; z0 → x1 − 3; z1 → x2 + 4 | 94, 206, 238, … |
| 6 | 333 | R C→C | N2 b, N1 a | at N5: `a^* b^* a^*` → `c^*` | x0 at N2 → x0 − 3; x1 at N1 → x1 + 4; z0 → 2 | 226, 418, 450, … |
| 7 | 330 | R C→C | N6 b, N5 a, N4 b, N3 a | at N2: `b^* a^*` → `∅` | x0 at N6 → x0 + 1; x1 at N5 → x1 + 4; x2 at N4 → y0 − 3; x3 at N3 → y1 + 4 | 430, 462, 494, … |
| 8 | 320 | R C→C | N4 b, N3 a, N2 b, N1 a | at N7: `a^* b^* a^*` → `c^*` | x0 at N4 → x0 − 2; x1 at N3 → x1 + 2; x2 at N2 → x2 − 3; x3 at N1 → x3 + 4; z0 → 2 | 1786, 1914, 2042, … |
| 9 | 159 | R C→C | N6 b, N4 b, N3 a, N2 b, N1 a |  | x0 at N6 → x0 + 1; x1 at N4 → x1 − 2; x2 at N3 → x2 + 2; x3 at N2 → x3 − 3; x4 at N1 → x4 + 4 | 151426, 151490, 151554, … |
| 10 | 149 | R C→C | N7 a, N3 a, N2 b, N1 a | at N5: `c^*` → `a^*` | x0 at N7 → x0 − 1; x1 at N3 → x1 + 2; x2 at N2 → x2 − 3; x3 at N1 → x3 + 4; z0 → 8 | 1958, 3594, 3850, … |

**Phase level, side R.** 3941 phase starts (a change of a kind not seen in the last four), 129 kinds of change between consecutive starts, top 10 cover 86%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1303 | R C→C | N5 a, N4 b, N2 b, N1 a |  | x0 at N5 → x0 − 1; x1 at N4 → x1 + 1; x2 at N2 → x2 − 8; x3 at N1 → x3 + 16 | 6824, 6952, 7208, … |
| 2 | 720 | R C→C | N5 a, N4 b, N3 a, N2 b, N1 a | at N0: `∅` → `b^* a^*` | x0 at N5 → x0 − 4; x1 at N4 → ? (Δ -29..-1); x2 at N3 → ? (Δ -4..-1); x3 at N2 → ? (Δ -13390..17); x4 at N1 → ? (Δ -26867..-51); z0 → ? (18..26882); z1 → ? (23..26823) | 3748, 4260, 6912, … |
| 3 | 327 | R C→C | N4 b, N3 a, N2 b, N1 a |  | x0 at N4 → x0 + 1; x1 at N3 → x1 − 1; x2 at N2 → x2 − 8; x3 at N1 → x3 + 16 | 1672, 1800, 1928, … |
| 4 | 320 | R C→C | N4 b, N2 b, N1 a | at N7: `a^* b^* a^*` → `c^*` | x0 at N4 → x0 − 1; x1 at N2 → x1 − 8; x2 at N1 → x2 + 16; z0 → 2 | 7080, 7592, 8104, … |
| 5 | 158 | R C→C | N6 b, N4 b, N2 b, N1 a |  | x0 at N6 → x0 + 1; x1 at N4 → x1 − 1; x2 at N2 → x2 − 8; x3 at N1 → x3 + 16 | 605184, 605440, 605696, … |
| 6 | 144 | R C→C | N7 a, N4 b, N2 b, N1 a | at N5: `c^*` → `a^*` | x0 at N7 → x0 − 1; x1 at N4 → x1 + 1; x2 at N2 → x2 − 8; x3 at N1 → x3 + 16; z0 → 8 | 7588, 108108, 109132, … |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `2b` (block size and back symbol chosen by its probe), 213649 macro steps, about 10^9 machine steps, ended by budget. Each token is a run of one 2-cell block. 4000 end visits (10^8 to 10^9 steps); 64 kinds of change, top 10 cover 94%.

Blocks: `a = 11`, `b = 00`, `c = 01`, `d = 10`

Last tape: `a^6 d^1 c^1 a^5 b^2 a^4 b^2 a^1 b^2 a^13 b^1 c^1 a^10732 b^5430`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 679 | R C→C | N2 b, N1 a, N0 b | at N1: `∅` → `c^*` | x0 at N2 → x0 − 1; x1 at N1 → x1 − 1; x2 at N0 → x2 + 2; z0 → 1 | 150498, 150514, 150530, … |
| 2 | 678 | R C→C | N1 a, N0 b | at N3: `b^* c^*` → `d^* b^*` | x0 at N1 → x0 − 1; x1 at N0 → x1 + 2; z0 → 1; z1 → 1 | 150530, 150546, 150562, … |
| 3 | 678 | R C→C | N1 a, N0 b | at N2: `b^*` → `c^*` | x0 at N1 → x0 − 1; x1 at N0 → x1 + 2; z0 → 1 | 150506, 150522, 150538, … |
| 4 | 641 | R D→D | N0 b | at N3: `c^*` → `∅` | x0 at N0 → x0 + 2 | 53786, 53794, 53802, … |
| 5 | 321 | R D→D | N5 a, N2 a, N0 b | at N4: `d^* b^*` → `b^* c^*` | x0 at N5 → x0 + 1; x1 at N2 → x1 − 2; x2 at N0 → x2 + 2; z0 → 1; z1 → 1 | 53810, 53826, 53842, … |
| 6 | 170 | R C→C | N1 a, N0 b | at N6: `b^* c^* a^* d^* c^*` → `d^* b^* a^* b^*` | x0 at N1 → x0 − 1; x1 at N0 → x1 + 2; z0 → 1; z1 → 1; z2 → 13; z3 → 2 | 150722, 150786, 150850, … |
| 7 | 170 | R C→C | N1 a, N0 b | at N5: `b^* a^* d^* c^*` → `c^* a^* b^*` | x0 at N1 → x0 − 1; x1 at N0 → x1 + 2; z0 → 1; z1 → 13; z2 → 2 | 150686, 150750, 150814, … |
| 8 | 169 | R C→C | N5 b, N1 a, N0 b | at N4: `a^* d^* c^*` → `c^* a^* b^*` | x0 at N5 → x0 − 1; x1 at N1 → x1 − 1; x2 at N0 → x2 + 2; z0 → 1; z1 → 13; z2 → 2 | 150718, 150782, 150846, … |

**Phase level, side R.** 996 phase starts, 51 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 169 | R C→C | N4 b, N1 a, N0 b | at N3: `∅` → `c^*` | x0 at N4 → x0 − 1; x1 at N1 → x1 − 4; x2 at N0 → x2 + 8; z0 → 1 | 602412, 602668, 602924, … |
| 2 | 169 | R C→C | N1 a, N0 b | at N5: `b^* c^*` → `d^* b^*` | x0 at N1 → x0 − 4; x1 at N0 → x1 + 8; z0 → 1; z1 → 1 | 602368, 602624, 602880, … |
| 3 | 169 | R C→C | N1 a, N0 b | at N4: `b^*` → `c^*` | x0 at N1 → x0 − 4; x1 at N0 → x1 + 8; z0 → 1 | 602284, 602540, 602796, … |
| 4 | 159 | R D→D | N6 a, N2 a, N0 b | at N7: `c^*` → `∅` | x0 at N6 → x0 + 1; x1 at N2 → x1 − 4; x2 at N0 → x2 + 8 | 215416, 215544, 215672, … |
| 5 | 79 | R D→D | N7 b, N6 a, N2 a, N0 b | at N5: `∅` → `b^* c^* a^*` | x0 at N7 → x0 − 2; x1 at N6 → x1 − 13; x2 at N2 → x2 − 4; x3 at N0 → x3 + 8; z0 → 1; z1 → 1; z2 → 13 | 215632, 215888, 216144, … |
| 6 | 43 | R C→C | N1 a, N0 b | at N7: `b^* a^* d^* c^*` → `c^* a^* b^*` | x0 at N1 → x0 − 4; x1 at N0 → x1 + 8; z0 → 1; z1 → 1; z2 → 2 | 602500, 603524, 604548, … |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA` and `python3 tools/ruledraft/deepview.py 1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA`.
