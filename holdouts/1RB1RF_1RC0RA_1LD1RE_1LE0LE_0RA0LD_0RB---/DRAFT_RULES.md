# Draft rule table: `1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F07. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A marker 0 drifts through a long alternating sea one cell per sweep while a base-3 counter at the right end counts the sweeps; when the marker reaches the far end a reset sweep starts the next round, one cell wider.

**Why a rule table is or is not there yet.** At 10^9 steps the 1474 visits to the tape ends show 648 different kinds of change (273 of them first seen in the second half); the 10 most common cover only 49%. A visit often changes the tape far from the end the head came from (84% of visits change a word in the far half; median 3 words changed, 90th percentile 12): the interior is rewritten all the time, as in a gas of moving defects, not only at the ends. The number of words on the tape keeps growing (1 → 17 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (rleaccel_rec, setting 2b) reached about 10^8 steps; between its phase starts there are 11 kinds of change in 24 phases, and 9 exponent laws of the common kinds are not affine in one or two old exponents (with residues up to 8).

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 1476 of 1476 visits (from step 1). **Verdict: open-ended** (new kinds of change keep appearing). Kinds: 648 in 1474 consecutive same-side pairs; top 5 cover 43%, top 10 49%, kinds seen 3 or more times 56%. Cells not in repeated words: 0.1%.

Words: `a = 01`, `b = 101011`, `c = 1`, `d = 1011`, `e = 100`, `f = 0`, `g = 0010`

Last tape (from the left): `a^735 f^2 1 a^1527 c^2 a^2 c^2 a^10 c^2 0 c^3 a^4 c^2 0 c^3 a^2 c^2`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 215 | R C→C | F0 a, F3 a | at N0: `∅` → `0 c^*` | x0 at F0 → ? (Δ 243..729); x1 at F3 → ? (Δ -729..-243); z0 → 3 | 127436, 132656, 162464, … |
| 2 | 160 | R B→C | F0 a, F3 a | at N1: `0` → `a^*` | x0 at F0 → ? (Δ 81..729); x1 at F3 → ? (Δ -729..-81); z0 → 2 | 19355, 27995, 48827, … |
| 3 | 155 | R C→B | none | at N0: `1` → `c^* 0 c^*` | z0 → 2; z1 → 2 | 16 |
| 4 | 60 | R C→C | F0 a, N7 a | at N0: `∅` → `0 c^*` | x0 at F0 → x0 + 81; x1 at N7 → x1 − 81; z0 → 3 | 16784, 17864, 25352, … |
| 5 | 41 | R B→C | F0 a, N7 a | at N1: `0` → `a^*` | x0 at F0 → x0 + 27; x1 at N7 → x1 − 27; z0 → 2 | 10535, 11423, 14279, … |
| 6 | 29 | R C→B | N0 c | at N1: `10` → `c^* 0 c^* 0` | x0 at N0 → x0 − 1; z0 → 2; z1 → 3 | 24 |
| 7 | 21 | R C→C | N4 a | at N3: `f^* c^* 0 c^*` → `1` | x0 at N4 → x0 + 6 | 36 |
| 8 | 16 | R E→C | F0 a, F3 a | at N0: `∅` → `c^*` | x0 at F0 → ? (Δ 81..243); x1 at F3 → ? (Δ -243..-81); z0 → 3 | 200347, 217843, 235915, … |
| 9 | 11 | R C→B | F0 a, F3 a | at N4: `01 f^* c^* a^*` → `a^* c^* 0` | x0 at F0 → ? (Δ 18..486); x1 at F3 → ? (Δ -486..-18); z0 → 6; z1 → 2 | 11744, 31472, 33272, … |
| 10 | 10 | R C→C | F0 a, N5 a | at N0: `∅` → `0 c^*` | x0 at F0 → x0 + 27; x1 at N5 → x1 − 27; z0 → 3 | 3788, 5876, 9536, … |

**Phase level, side R.** 77 phase starts (a change of a kind not seen in the last four), 69 kinds of change between consecutive starts, top 10 cover 22%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 2 | R C→C | F0 a, N7 a, N5 a, N3 a, N1 a |  | x0 at F0 → 18; x1 at N7 → ? (Δ 101..136); x2 at N5 → ? (Δ 5..11); x3 at N3 → ? (Δ -1..7); x4 at N1 → ? (Δ -4..7) | 11376114, 20129012 |
| 2 | 2 | R B→C | F0 a, F3 a, F5 a, N7 a, N5 a | at N2: `c^* 0 c^*` → `1` | x0 at F0 → ? (Δ -12..2); x1 at F3 → ? (Δ 13..17); x2 at F5 → ? (Δ -15..12); x3 at N7 → ? (Δ -3..8); x4 at N5 → ? (Δ -4..-2) | 2891279, 4275603 |
| 3 | 2 | R C→C | F0 a, F3 a, N7 a, N5 a, N3 a | at N2: `c^* a^*` → `∅` | x0 at F0 → x0 − 54; x1 at F3 → ? (Δ 55..65); x2 at N7 → ? (Δ 1..22); x3 at N5 → 2; x4 at N3 → 3 | 4553439, 6385779 |
| 4 | 2 | R C→B | F0 a, F3 a, N7 a, N5 a, N3 a, N0 c |  | x0 at F0 → ? (Δ -66..-54); x1 at F3 → ? (Δ 78..113); x2 at N7 → ? (Δ -14..-12); x3 at N5 → 2; x4 at N3 → x4 + 2; x5 at N0 → x5 − 1 | 15417430, 15445751 |
| 5 | 2 | R B→B | F0 a, F3 a, N7 a |  | x0 at F0 → ? (Δ -174..-114); x1 at F3 → ? (Δ 115..175); x2 at N7 → x2 + 7 | 5425583, 7218151 |
| 6 | 2 | R B→B | F0 a, F3 a, N7 a, N5 a, N3 a | at N1: `∅` → `a^* c^*` | x0 at F0 → ? (Δ 108..136); x1 at F3 → ? (Δ -127..-101); x2 at N7 → 2; x3 at N5 → ? (Δ 1..2); x4 at N3 → 2; z0 → 3; z1 → 2 | 8148127, 8836671 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `2b` (block size and back symbol chosen by its probe), 2238868 macro steps, about 10^8 machine steps, ended by budget. Each token is a run of one 2-cell block. 926 end visits (10^6 to 10^8 steps); 357 kinds of change, top 10 cover 50%.

Blocks: `a = 01`, `b = 00`, `c = 10`, `d = 11`

Last tape: `a^1073 b^1 c^773 d^1 c^3 d^1 c^2 d^1 c^3 d^1 c^2 d^1 c^1 d^1 c^1 d^1 c^1`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 164 | R A→A | F0 a, F2 c | at N0: `∅` → `d^* c^*` | x0 at F0 → ? (Δ 81..729); x1 at F2 → ? (Δ -729..-81); z0 → 1; z1 → 1 | 120108, 124136, 141084, … |
| 2 | 76 | R E→E | F0 c, F1 a | at N0: `∅` → `a^* d^*` | x0 at F0 → ? (Δ 243..729); x1 at F1 → ? (Δ -729..-243); z0 → 1; z1 → 1 | 162464, 192704, 234764, … |
| 3 | 56 | R B→E | F0 c, F1 a | at N0: `∅` → `d^*` | x0 at F0 → ? (Δ 81..729); x1 at F1 → ? (Δ -729..-81); z0 → 1 | 130738, 135874, 145486, … |
| 4 | 54 | R E→A | none | at N0: `∅` → `c^*` | z0 → 2 | 16 |
| 5 | 46 | R A→B | none | at N0: `c^*` → `d^* a^*` | z0 → 1; z1 → 2 | 16 |
| 6 | 20 | R E→E | F0 c, N7 a | at N0: `∅` → `a^* d^*` | x0 at F0 → x0 + 81; x1 at N7 → x1 − 81; z0 → 1; z1 → 1 | 106640, 116720, 141416, … |
| 7 | 16 | R A→A | F0 a, N6 c | at N0: `∅` → `d^* c^*` | x0 at F0 → x0 + 27; x1 at N6 → x1 − 27; z0 → 1; z1 → 1 | 47208, 62160, 72288, … |
| 8 | 14 | R B→E | N7 c, N6 a | at N0: `∅` → `d^*` | x0 at N7 → x0 + 27; x1 at N6 → x1 − 27; z0 → 1 | 41374, 44734, 52966, … |

**Phase level, side R.** 25 phase starts, 11 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 7 | R A→A | F0 a, F2 c, F4 c, N6 c, N4 c |  | x0 at F0 → ? (Δ -60..13); x1 at F2 → ? (Δ 5..69); x2 at F4 → ? (Δ -12..13); x3 at N6 → ? (Δ -3..8); x4 at N4 → ? (Δ -10..11) | 6374874, 12029318, 15856360, … |
| 2 | 6 | R A→A | F0 a, F2 c, F4 c, N6 c, N4 c, N2 c |  | x0 at F0 → ? (Δ -9..33); x1 at F2 → ? (Δ -20..63); x2 at F4 → ? (Δ -17..13); x3 at N6 → ? (Δ -7..5); x4 at N4 → by x0 mod 2: x0≡0: -1/2·x0 + 58, x0≡1: 2; x5 at N2 → ? (no small affine law) | 9965620, 10325394, 10868914, … |
| 3 | 2 | R A→A | F0 a, F2 c, F4 c, N6 c |  | x0 at F0 → ? (Δ -6..4); x1 at F2 → ? (Δ 36..47); x2 at F4 → ? (Δ 2..10); x3 at N6 → ? (Δ -6..-3) | 10465204, 34858278 |
| 4 | 2 | R A→A | F0 a, F2 c, F4 c, N6 c, N4 c, N0 c |  | x0 at F0 → ? (Δ 9..93); x1 at F2 → ? (Δ -67..9); x2 at F4 → ? (Δ -7..-4); x3 at N6 → ? (Δ -1..3); x4 at N4 → ? (Δ -2..-1); x5 at N0 → ? (Δ -1..1) | 7454346, 14963520 |
| 5 | 1 | R A→A | F0 a, F2 c, N4 c, N2 c | at N0: `∅` → `d^* c^*` | x0 at F0 → x0 + 69; x1 at F2 → x1 + 594; x2 at N4 → x2 − 2; x3 at N2 → x3 + 5; z0 → 1; z1 → 1 | 114026650 |
| 6 | 1 | R A→A | F0 a, F2 c, F4 c, N6 c, N4 c, N2 c, N0 c |  | x0 at F0 → x0 − 72; x1 at F2 → x1 + 89; x2 at F4 → x2 + 10; x3 at N6 → x3 − 3; x4 at N4 → x4 + 2; x5 at N2 → x5 + 1; x6 at N0 → x6 + 1 | 13675268 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---` and `python3 tools/ruledraft/deepview.py 1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---`.

## Visit rules proved in Lean

`lean/VisitRules.lean` (generated by `tools/ruledraft/autoprove.py`): 1 rules, each for every value of its variables and any tape beyond its window; together they apply to 155 of the 1474 observed consecutive visits.

- `visit_R_1` (155 visits): `L (01)^v1+2 C> 1 0^inf` → `L (01)^v1+2 1 1 0 1 B> 1 0^inf`
