# Draft rule table: `1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F07. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A marker 0 drifts through a long alternating sea one cell per sweep while a base-3 counter at the right end counts the sweeps; when the marker reaches the far end a reset sweep starts the next round, one cell wider.

**Why a rule table is or is not there yet.** At 10^9 steps the 1484 visits to the tape ends show 636 different kinds of change (261 of them first seen in the second half); the 10 most common cover only 50%. A visit often changes the tape far from the end the head came from (85% of visits change a word in the far half; median 3 words changed, 90th percentile 12): the interior is rewritten all the time, as in a gas of moving defects, not only at the ends. The number of words on the tape keeps growing (1 → 17 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (rleaccel_rec, setting 2b) reached about 10^8 steps; between its phase starts there are 12 kinds of change in 24 phases, and 9 exponent laws of the common kinds are not affine in one or two old exponents (with residues up to 8).

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 1486 of 1486 visits (from step 1). **Verdict: open-ended** (new kinds of change keep appearing). Kinds: 636 in 1484 consecutive same-side pairs; top 5 cover 42%, top 10 50%, kinds seen 3 or more times 57%. Cells not in repeated words: 0.1%.

Words: `a = 01`, `b = 1`, `c = 101011`, `d = 1011`, `e = 0`, `f = 110101010101`, `g = 001`, `h = 1001`

Last tape (from the left): `a^801 e^2 1 a^1441 b^2 a^9 b^2 a^2 b^2 a^3 b^2 a^2 b^2 0 b^3 a^2 b^2`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 230 | R B→B | F0 a, F3 a | at N0: `∅` → `0 b^*` | x0 at F0 → ? (Δ 243..729); x1 at F3 → ? (Δ -729..-243); z0 → 3 | 137312, 153068, 155456, … |
| 2 | 155 | R A→B | F0 a, F3 a | at N1: `0` → `a^*` | x0 at F0 → ? (Δ 81..729); x1 at F3 → ? (Δ -729..-81); z0 → 2 | 21527, 43871, 50711, … |
| 3 | 134 | R B→A | none | at N0: `1` → `b^* 0 b^*` | z0 → 2; z1 → 2 | 16 |
| 4 | 55 | R B→B | F0 a, N7 a | at N0: `∅` → `0 b^*` | x0 at F0 → ? (Δ 81..729); x1 at N7 → ? (Δ -729..-81); z0 → 3 | 17036, 24404, 28412, … |
| 5 | 51 | R B→A | N0 b | at N1: `10` → `b^* 0 b^* 0` | x0 at N0 → x0 − 1; z0 → 2; z1 → 3 | 24 |
| 6 | 37 | R A→B | F0 a, N7 a | at N1: `0` → `a^*` | x0 at F0 → ? (Δ 27..243); x1 at N7 → ? (Δ -243..-27); z0 → 2 | 3659, 4139, 6731, … |
| 7 | 30 | R D→B | F0 a, F3 a | at N0: `∅` → `b^*` | x0 at F0 → ? (Δ 81..729); x1 at F3 → ? (Δ -729..-81); z0 → 3 | 31687, 184399, 193903, … |
| 8 | 21 | R D→D | F0 a, F3 a, N0 b | at N0: `∅` → `0` | x0 at F0 → ? (Δ 81..243); x1 at F3 → ? (Δ -243..-81); x2 at N0 → x2 − 1 | 38248, 51712, 165088, … |
| 9 | 15 | R D→D | F0 a, N7 a, N0 b | at N0: `∅` → `0` | x0 at F0 → ? (Δ 27..243); x1 at N7 → ? (Δ -243..-27); x2 at N0 → x2 − 1 | 5092, 16396, 67300, … |
| 10 | 14 | R B→B | F0 a, N5 a | at N0: `∅` → `0 b^*` | x0 at F0 → x0 + 27; x1 at N5 → x1 − 27; z0 → 3 | 8648, 13964, 15776, … |

**Phase level, side R.** 51 phase starts (a change of a kind not seen in the last four), 44 kinds of change between consecutive starts, top 10 cover 32%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 3 | R B→B | F0 a, F3 a, N7 a, N5 a, N3 a, N0 b | at N1: `0` → `a^*` | x0 at F0 → ? (Δ 3..29); x1 at F3 → ? (Δ -15..16); x2 at N7 → ? (Δ 1..8); x3 at N5 → ? (Δ -2..6); x4 at N3 → ? (Δ 1..4); x5 at N0 → x5 − 1; z0 → 2 | 7801779, 17921446, 51447320 |
| 2 | 2 | R A→B | F0 a, F3 a, N7 a, N5 a, N3 a, N0 b |  | x0 at F0 → ? (Δ 50..76); x1 at F3 → ? (Δ -38..-10); x2 at N7 → ? (Δ -3..2); x3 at N5 → ? (Δ -2..1); x4 at N3 → 2; x5 at N0 → x5 + 1 | 10147004, 30684055 |
| 3 | 2 | R B→A | F0 a, F3 a, N7 a, N5 a, N0 b | at N1: `∅` → `a^* b^*` | x0 at F0 → ? (Δ -110..45); x1 at F3 → ? (Δ -35..112); x2 at N7 → ? (Δ 5..11); x3 at N5 → ? (Δ -4..2); x4 at N0 → x4 − 1; z0 → 5; z1 → 2 | 6272367, 21780942 |
| 4 | 2 | R A→B | F0 a, F3 a, N7 a, N5 a, N3 a | at N1: `0` → `a^*` | x0 at F0 → ? (Δ 11..53); x1 at F3 → ? (Δ -28..11); x2 at N7 → 4; x3 at N5 → ? (Δ -2..1); x4 at N3 → ? (Δ -1..1); z0 → 2 | 3899090, 4850758 |
| 5 | 2 | R B→B | F0 a, F3 a |  | x0 at F0 → ? (Δ 2..4); x1 at F3 → ? (Δ 6..8) | 7901155, 7965711 |
| 6 | 1 | R B→A | N5 a | at N3: `10 b^* a^*` → `1 a^* b^* a^* b^* a^* b^* 0` | x0 at N5 → x0 + 15; z0 → 105; z1 → 2; z2 → 11; z3 → 2; z4 → 4; z5 → 2 | 324653 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `2b` (block size and back symbol chosen by its probe), 3067157 macro steps, about 10^8 machine steps, ended by budget. Each token is a run of one 2-cell block. 1097 end visits (10^6 to 10^8 steps); 388 kinds of change, top 10 cover 52%.

Blocks: `a = 10`, `b = 00`, `c = 01`, `d = 11`

Last tape: `c^1194 b^1 a^980 d^1 a^2 d^1 a^2 d^1 a^3 d^1 a^3 d^1 a^2 d^1 a^1 d^1 a^1`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 197 | R E→E | F0 c, F2 a | at N0: `∅` → `d^* a^*` | x0 at F0 → ? (Δ 81..729); x1 at F2 → ? (Δ -729..-81); z0 → 1; z1 → 1 | 129024, 144168, 153600, … |
| 2 | 121 | R D→D | F0 a, F1 c | at N0: `∅` → `c^* d^*` | x0 at F0 → ? (Δ 243..729); x1 at F1 → ? (Δ -729..-243); z0 → 1; z1 → 1 | 216440, 235580, 258908, … |
| 3 | 63 | R A→D | F0 a, F1 c | at N0: `∅` → `d^*` | x0 at F0 → ? (Δ 81..729); x1 at F1 → ? (Δ -729..-81); z0 → 1 | 124630, 170566, 188518, … |
| 4 | 51 | R D→E | none | at N0: `∅` → `a^*` | z0 → 2 | 16 |
| 5 | 49 | R E→A | none | at N0: `a^*` → `d^* c^*` | z0 → 1; z1 → 2 | 16 |
| 6 | 28 | R D→D | F0 a, N7 c | at N0: `∅` → `c^* d^*` | x0 at F0 → x0 + 81; x1 at N7 → x1 − 81; z0 → 1; z1 → 1 | 131012, 138788, 144188, … |
| 7 | 17 | R D→E | none | at N1: `c^* d^*` → `a^* d^* a^*` | z0 → 1; z1 → 1; z2 → 2 | 24 |
| 8 | 16 | R D→D | none | at F0: `a^* c^* d^* c^* d^* c^* d^* c^* d^* c^* d^* c^* d^* c^*` → `c^* b^* a^* d^* a^* d^* a^* d^* a^* d^* a^*` | z0 → ? (2..78); z1 → 1; z2 → ? (986..2050); z3 → 1; z4 → ? (2..13); z5 → 1; z6 → ? (1..10); z7 → 1; z8 → ? (1..6); z9 → 1; z10 → ? (2..5) | 124352, 216668, 239976, … |

**Phase level, side R.** 25 phase starts, 12 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 7 | R E→E | F0 c, F2 a, F4 a, N6 a, N4 a, N2 a |  | x0 at F0 → ? (Δ -27..43); x1 at F2 → ? (Δ -29..170); x2 at F4 → ? (Δ -13..8); x3 at N6 → ? (Δ -9..5); x4 at N4 → ? (Δ -2..7); x5 at N2 → ? (no small affine law) | 5663886, 12674524, 17370606, … |
| 2 | 4 | R E→E | F0 c, F2 a, F4 a, N6 a, N4 a |  | x0 at F0 → ? (no small affine law); x1 at F2 → ? (Δ -20..102); x2 at F4 → ? (Δ -3..11); x3 at N6 → ? (Δ -4..3); x4 at N4 → ? (Δ -5..3) | 11887870, 11934514, 34168154, … |
| 3 | 2 | R E→E | F0 c, F2 a, F4 a, N4 a, N2 a |  | x0 at F0 → x0 + 21; x1 at F2 → ? (Δ 10..84); x2 at F4 → ? (Δ -3..-1); x3 at N4 → 2; x4 at N2 → x4 − 1 | 5441034, 89766542 |
| 4 | 2 | R E→E | F0 c, F2 a, N6 a, N4 a, N2 a |  | x0 at F0 → ? (Δ -27..-19); x1 at F2 → ? (Δ 32..53); x2 at N6 → x2 − 1; x3 at N4 → ? (Δ -2..3); x4 at N2 → ? (Δ -1..1) | 7232118, 8070826 |
| 5 | 2 | R E→E | F0 c, F2 a, F4 a, N6 a, N2 a |  | x0 at F0 → ? (Δ 21..38); x1 at F2 → ? (Δ -15..26); x2 at F4 → ? (Δ 9..12); x3 at N6 → 2; x4 at N2 → x4 + 1 | 11494882, 71104798 |
| 6 | 1 | R E→E | F0 c, F2 a, N6 a, N4 a, N2 a | at N0: `∅` → `d^* a^*` | x0 at F0 → x0 + 17; x1 at F2 → x1 + 282; x2 at N6 → x2 − 6; x3 at N4 → x3 − 4; x4 at N2 → x4 + 3; z0 → 1; z1 → 1 | 78644372 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---` and `python3 tools/ruledraft/deepview.py 1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---`.

## Visit rules proved in Lean

`lean/VisitRules.lean` (generated by `tools/ruledraft/autoprove.py`): 1 rules, each for every value of its variables and any tape beyond its window; together they apply to 134 of the 1484 observed consecutive visits.

- `visit_R_1` (134 visits): `L (01)^v1+2 B> 1 0^inf` → `L (01)^v1+2 1 1 0 1 A> 1 0^inf`
