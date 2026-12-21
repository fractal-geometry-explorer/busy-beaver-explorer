# Draft rule table: `1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F10. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** Tape of 10s and 110s holding three counters; in long phases one counter is drained into the other two at fixed rates (+6, +1, −2 per cycle), and each phase sets up the next about 3.9 times larger. Accelerated run: no halt in 6.91e21 steps.

**Why a rule table is or is not there yet.** At 10^9 steps the 1288 visits to the tape ends show 132 different kinds of change (24 of them first seen in the second half); the 10 most common cover only 80%. A visit often changes the tape far from the end the head came from (60% of visits change a word in the far half; median 3 words changed, 90th percentile 7): the interior is rewritten all the time, as in a gas of moving defects, not only at the ends. The accelerated run (rleaccel_rec, setting 2b) reached about 10^8 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 1290 of 1290 visits (from step 1). **Verdict: scattered** (many kinds of change, none dominant). Kinds: 132 in 1288 consecutive same-side pairs; top 5 cover 76%, top 10 80%, kinds seen 3 or more times 92%. Cells not in repeated words: 0.7%.

Words: `a = 10`, `b = 101`, `c = 1`

Last tape (from the left): `c^2 00 b^3 0 a^1524 0 b^255 0 a^725 0 b^275`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 492 | L D→C | N0 a | at N0: `∅` → `c^* 00 b^* 0` | x0 at N0 → x0 − 4; z0 → 2; z1 → 3 | 54 |
| 2 | 449 | L C→D | N4 a, N6 b, F2 a | at N0: `c^* 00 b^* 0` → `∅` | x0 at N4 → x0 + 10; x1 at N6 → x1 + 1; x2 at F2 → x2 − 2 | 609, 1159, 1889, … |
| 3 | 16 | L C→D | N2 a, N4 b | at N0: `c^* 0` → `00` | x0 at N2 → x0 − 1; x1 at N4 → x1 + 1 | 258, 378, 1710, … |
| 4 | 15 | R B→D | N3 c, N1 a, N0 c |  | x0 at N3 → ? (Δ -201..15); x1 at N1 → ? (Δ -4..107); x2 at N0 → x2 − 1 | 547, 5285, 17569, … |
| 5 | 12 | R D→D | N1 a |  | x0 at N1 → x0 + 3 | 2866, 6866, 14296, … |
| 6 | 12 | L C→C | N4 a, N6 b | at N1: `00 b^*` → `∅` | x0 at N4 → ? (Δ 6..108); x1 at N6 → 1/6·x0 + 2/3 | 4245, 8865, 204997, … |
| 7 | 11 | R B→B | N1 a | at N2: `100` → `c^* 0` | x0 at N1 → 3/4·x0 + 2; z0 → 1/2·x0 − 1 | 1515, 4659, 12615, … |
| 8 | 10 | L C→D | N6 b | at N0: `c^* 00 b^* 0 a^* 0` → `100` | x0 at N6 → x0 + 2/3·y2 + 17/3 | 703, 13087, 178903, … |
| 9 | 10 | R D→D | N1 a | at N2: `100` → `c^* 0` | x0 at N1 → 3/4·x0 + 5/2; z0 → 1/2·x0 − 1 | 3140, 7292, 218516, … |
| 10 | 9 | R D→D | N1 a | at N3: `c^* 0` → `10010 c^* 00` | x0 at N1 → ? (Δ 7..313); z0 → 4 | 1014, 9954, 204888, … |

**Phase level, side L.** 4 phase starts (a change of a kind not seen in the last four), 3 kinds of change between consecutive starts, top 10 cover 100%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1 | L D→D | N0 a, N2 b | at N3: `0 a^* 0 b^*` → `∅` | x0 at N0 → x0 + 324; x1 at N2 → x1 + 49 | 7080774 |
| 2 | 1 | L D→D | N0 a, N2 b | at N2: `∅` → `0 a^* 0 b^*` | x0 at N0 → x0 − 324; x1 at N2 → x1 − 49; z0 → 316; z1 → 72 | 893586 |
| 3 | 1 | L D→D | N4 a, N6 b |  | x0 at N4 → x0 + 913; x1 at N6 → x1 + 203 | 493308403 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `2b` (block size and back symbol chosen by its probe), 645922 macro steps, about 10^8 machine steps, ended by budget. Each token is a run of one 2-cell block. 329 end visits (10^7 to 10^8 steps); 52 kinds of change, top 10 cover 87%.

Blocks: `a = 10`, `b = 01`, `c = 11`, `d = 00`

Last tape: `a^1 b^2 a^1 c^1 b^1 a^1 c^1 b^1 a^1 c^1 b^1 a^1 c^1 b^1 a^1 c^1 b^1 a^1 c^1 b^1 a^1 c^1 b^1 a^1 c^1 b^1 a^1 c^1 b^1 a^1 c^1 b^1 a^1 c^1 b^1 a^1 c^1 b^1 a^1 c^1 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 95 | L B→B | N0 b | at N0: `∅` → `a^* c^*` | x0 at N0 → x0 − 1; z0 → 2; z1 → 1 | 12 |
| 2 | 48 | L C→B | N0 a | at N0: `∅` → `b^* a^* c^* b^*` | x0 at N0 → x0 − 2; z0 → 2; z1 → 1; z2 → 1; z3 → 1 | 60 |
| 3 | 46 | L B→C | N0 a, N2 b | at N3: `∅` → `a^* c^* b^*` | x0 at N0 → x0 − 1; x1 at N2 → 1; z0 → 1; z1 → 1; z2 → x1 − 2 | 46 |
| 4 | 42 | L B→B | N7 b, M b | at N0: `a^* c^* b^* a^* c^* b^* a^*` → `b^* d^* a^* c^*` | x0 at N7 → x0 − 1; x1 at M → x1 − 2; z0 → -3·x1 + 973; z1 → 1; z2 → 1; z3 → 1 | 541342, 569622, 598622, … |
| 5 | 42 | L C→C | N0 a, M b | at N1: `c^* b^* a^* c^* b^* d^*` → `b^*` | x0 at N0 → -3·x1 + 973; x1 at M → x1 − 2; z0 → 2 | 555404, 584044, 613404, … |
| 6 | 3 | R D→D | N2 c, N1 a | at N3: `b^*` → `∅` | x0 at N2 → ? (Δ -83..88); x1 at N1 → ? (Δ -84..90) | 2996294, 5732344, 6066354 |
| 7 | 2 | R D→D | N1 a | at N2: `c^*` → `d^*` | x0 at N1 → ? (Δ 278..340); z0 → 1 | 2950764, 5659874 |
| 8 | 2 | R D→D | N1 a | at N2: `d^*` → `c^*` | x0 at N1 → ? (Δ -337..-335); z0 → ? (337..339) | 2764900, 2797580 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA` and `python3 tools/ruledraft/deepview.py 1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA`.

## Visit rules proved in Lean

`lean/VisitRules.lean` (generated by `tools/ruledraft/autoprove.py`): 1 rules, each for every value of its variables and any tape beyond its window; together they apply to 491 of the 1288 observed consecutive visits.

- `visit_L_1` (491 visits): `0^inf D> 1 0 1 0 (10)^v0 1 0 1 0 0 R` → `0^inf C> 1 1 0 0 1 0 1 1 0 1 1 0 1 0 (10)^v0 0 R`
