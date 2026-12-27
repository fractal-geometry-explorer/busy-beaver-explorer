# Draft rule table: `1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family R15. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** The tape is blocks of 1s separated by single 0s, with block lengths roughly doubling from left to right (97, 198, 397, 795, ...); sweeps merge neighbouring blocks and split them again in an irregular way. Accelerated run: no halt in 1.94e22 steps.

**Why a rule table is or is not there yet.** At 10^9 steps the 2430 visits to the tape ends show 177 different kinds of change (43 of them first seen in the second half); the 10 most common cover only 70%. A visit often changes the tape far from the end the head came from (45% of visits change a word in the far half; median 3 words changed, 90th percentile 5): the interior is rewritten all the time, as in a gas of moving defects, not only at the ends. The number of words on the tape keeps growing (1 → 13 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (rleaccel_rec, setting 1b) reached about 10^10 steps; between its phase starts there are 73 kinds of change in 412 phases, a candidate phase map, and 41 exponent laws of the common kinds are not affine in one or two old exponents (with residues up to 8).

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 2432 of 2432 visits (from step 1). **Verdict: scattered** (many kinds of change, none dominant). Kinds: 177 in 2430 consecutive same-side pairs; top 5 cover 55%, top 10 70%, kinds seen 3 or more times 95%. Cells not in repeated words: 0.2%.

Words: `a = 1`

Last tape (from the left): `a^31 0 a^26 0 a^55 0 a^589 0 a^2174 0 a^1695 0 a^42`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 545 | R F→F | N2 a, N0 a |  | x0 at N2 → x0 + 1/2·x1 + 7/2; x1 at N0 → 1/2·x1 − 3/2 | 58, 82, 110, … |
| 2 | 303 | R F→F | N4 a, N2 a, N0 a |  | x0 at N4 → ? (Δ 8..1700); x1 at N2 → 1/2·x1 + 1/4·x2 − 3/2; x2 at N0 → 1/2·x2 | 106, 242, 260, … |
| 3 | 221 | R F→F | N3 a, N1 a | at N0: `01` → `00` | x0 at N3 → x0 + 1; x1 at N1 → x1 + 4 | 33, 35, 37, … |
| 4 | 148 | R F→F | N6 a, N4 a, N2 a, N0 a |  | x0 at N6 → ? (Δ 24..1790); x1 at N4 → ? (Δ -1617..399); x2 at N2 → 1/2·x2 + 1/4·x3; x3 at N0 → 1/2·x3 | 1644, 2210, 4508, … |
| 5 | 118 | R F→B | N2 a | at N1: `0 a^*` → `∅` | x0 at N2 → x0 + 6 | 22 |
| 6 | 103 | R F→F | N3 a, N1 a | at N0: `00` → `∅` | x0 at N3 → x0 + 1/2·x1 + 7/2; x1 at N1 → 1/2·x1 − 3/2 | 54, 78, 106, … |
| 7 | 75 | R F→F | N2 a | at N1: `0 a^*` → `01` | x0 at N2 → x0 + 6 | 38 |
| 8 | 74 | R F→F | N4 a, N2 a | at N1: `0 a^*` → `01` | x0 at N4 → x0 + 1/2·x1 + 4; x1 at N2 → 1/2·x1 − 1 | 68, 92, 152, … |
| 9 | 61 | R B→F | N2 a, N0 a |  | x0 at N2 → x0 + 1/2·x1 + 3; x1 at N0 → 1/2·x1 − 2 | 107, 175, 539, … |
| 10 | 54 | R F→F | N5 a, N3 a, N1 a | at N0: `00` → `∅` | x0 at N5 → ? (Δ 11..1095); x1 at N3 → 1/2·x1 + 1/4·x2 − 3/2; x2 at N1 → 1/2·x2 | 216, 400, 760, … |

**Phase level, side L.** 7 phase starts (a change of a kind not seen in the last four), 5 kinds of change between consecutive starts, top 10 cover 100%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 2 | L A→A | N0 a, N2 a, N4 a |  | x0 at N0 → ? (Δ 418..420); x1 at N2 → ? (Δ 276..840); x2 at N4 → ? (Δ 66..154) | 27744031, 195077846 |
| 2 | 1 | L A→A | N0 a, N2 a | at N2: `∅` → `0 a^* 0 a^*` | x0 at N0 → x0 + 206; x1 at N2 → x1 + 232; z0 → 74; z1 → 8 | 2396253 |
| 3 | 1 | L A→A | N0 a, N2 a, N4 a | at N5: `0 a^*` → `∅` | x0 at N0 → x0 + 203; x1 at N2 → x1 − 75; x2 at N4 → x2 − 72 | 544261 |
| 4 | 1 | L A→A | N0 a, N2 a, N4 a | at N4: `∅` → `0 a^* 0 a^*` | x0 at N0 → x0 − 457; x1 at N2 → x1 − 757; x2 at N4 → x2 + 519; z0 → 1060; z1 → 63 | 116039753 |
| 5 | 1 | L A→A | N0 a, N2 a, N4 a, N6 a | at N7: `0 a^*` → `∅` | x0 at N0 → x0 + 1862; x1 at N2 → x1 + 8; x2 at N4 → x2 − 551; x3 at N6 → x3 − 1030 | 78359887 |

**Phase level, side R.** 136 phase starts (a change of a kind not seen in the last four), 46 kinds of change between consecutive starts, top 10 cover 58%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 14 | R F→F | N6 a, N4 a, N2 a | at N1: `0 a^*` → `∅` | x0 at N6 → ? (Δ -481..1534); x1 at N4 → ? (Δ -711..716); x2 at N2 → ? (Δ -1423..-103) | 108457, 392543, 679739, … |
| 2 | 11 | R F→F | N6 a, N4 a, N2 a, N0 a |  | x0 at N6 → ? (Δ -215..1407); x1 at N4 → ? (Δ -680..752); x2 at N2 → ? (Δ -799..269); x3 at N0 → ? (Δ -996..68) | 723407, 770196, 2701566, … |
| 3 | 10 | R F→F | F0 a, N6 a, N4 a, N2 a | at N1: `0 a^*` → `∅` | x0 at F0 → ? (Δ -931..1764); x1 at N6 → ? (Δ -437..1205); x2 at N4 → ? (Δ -1878..700); x3 at N2 → ? (Δ -1900..-48) | 1037431, 2334341, 2461377, … |
| 4 | 9 | R F→F | N4 a, N2 a | at N1: `0 a^*` → `∅` | x0 at N4 → ? (Δ 109..1043); x1 at N2 → ? (Δ -962..-80) | 12485, 31785, 62281, … |
| 5 | 8 | R F→F | N4 a, N2 a, N0 a |  | x0 at N4 → ? (Δ -910..403); x1 at N2 → ? (Δ -396..964); x2 at N0 → ? (Δ -142..28) | 29430, 219598, 340328, … |
| 6 | 7 | R F→F | N6 a, N4 a, N2 a, N0 a | at N0: `∅` → `0 a^*` | x0 at N6 → ? (Δ -1457..-119); x1 at N4 → ? (Δ -783..-64); x2 at N2 → ? (Δ -49..1382); x3 at N0 → ? (Δ 214..540); z0 → ? (14..129) | 141464, 3429223, 7267619, … |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `1b` (block size and back symbol chosen by its probe), 157181 macro steps, about 10^10 machine steps, ended by budget. Each token is a run of one 1-cell block. 4000 end visits (10^9 to 10^10 steps); 109 kinds of change, top 10 cover 82%.

Blocks: `a = 1`, `b = 0`

Last tape: `a^5468 b^1 a^4091 b^1 a^3118 b^1 a^927 b^1 a^24`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1238 | R F→F | N2 a, N0 a |  | x0 at N2 → x0 + 1/2·x1 + 7/2; x1 at N0 → 1/2·x1 − 3/2 | 38, 58, 82, … |
| 2 | 730 | R F→F | N4 a, N2 a, N0 a |  | x0 at N4 → ? (Δ 11..5430); x1 at N2 → 1/2·x1 + 1/4·x2 − 3/2; x2 at N0 → 1/2·x2 | 188, 692, 848, … |
| 3 | 336 | R F→F | N6 a, N4 a, N2 a, N0 a |  | x0 at N6 → ? (Δ 193..5580); x1 at N4 → ? (Δ -5295..1312); x2 at N2 → 1/2·x2 + 1/4·x3; x3 at N0 → 1/2·x3 | 75656, 86386, 103622, … |
| 4 | 289 | R F→B | N2 a | at N1: `b^* a^*` → `∅` | x0 at N2 → x0 + 4 | 10 |
| 5 | 289 | R B→F | N2 a |  | x0 at N2 → x0 + 1 | 27, 39, 41, … |
| 6 | 148 | R F→F | N2 a | at N0: `a^*` → `∅` | x0 at N2 → x0 + 5 | 22 |
| 7 | 74 | R F→F | N3 a, N1 a | at N0: `b^*` → `∅` | x0 at N3 → x0 + 1/2·x1 + 7/2; x1 at N1 → 1/2·x1 − 3/2 | 1295, 1619, 1855, … |
| 8 | 65 | L A→A | N0 a, N4 a, N6 a, F0 a | at F0: `∅` → `b^* a^*` | x0 at N0 → ? (Δ -5741..1232); x1 at N4 → ? (Δ -2853..4535); x2 at N6 → ? (Δ -2784..5230); x3 at F0 → ? (Δ -198..5496); z0 → 1; z1 → ? (1..901) | 3883677, 5879013, 6811733, … |

**Phase level, side L.** 24 phase starts, 12 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 5 | L A→A | N0 a, N4 a, N6 a, F0 a |  | x0 at N0 → ? (Δ -2284..2679); x1 at N4 → ? (Δ -1707..1981); x2 at N6 → ? (Δ -1751..700); x3 at F0 → ? (Δ -892..344) | 148991835, 480480842, 546338907, … |
| 2 | 3 | L A→A | N0 a, N4 a, N6 a | at N7: `b^* a^*` → `∅` | x0 at N0 → ? (Δ 1068..1924); x1 at N4 → ? (Δ -1241..-583); x2 at N6 → ? (Δ -595..-6) | 138069850, 1147453967, 1162384597 |
| 3 | 3 | L A→A | N0 a, N4 a, N6 a, F2 a | at F1: `b^* a^*` → `∅` | x0 at N0 → ? (Δ 1944..5463); x1 at N4 → ? (Δ -82..327); x2 at N6 → ? (Δ -2274..-1484); x3 at F2 → ? (Δ -3013..101) | 357054916, 1092866768, 2920236072 |
| 4 | 2 | L A→A | N0 a, N4 a, N6 a | at N6: `∅` → `b^* a^*` | x0 at N0 → ? (Δ -1873..-1253); x1 at N4 → ? (Δ 1083..1237); x2 at N6 → ? (Δ 135..751); z0 → 1; z1 → ? (41..127) | 200556744, 518053749 |
| 5 | 2 | L A→A | N0 a, N4 a, N6 a | at N6: `∅` → `b^* a^* b^* a^*` | x0 at N0 → ? (Δ -4456..-3008); x1 at N4 → ? (Δ 602..1447); x2 at N6 → ? (Δ 1474..2847); z0 → 1; z1 → ? (456..1007); z2 → 1; z3 → ? (16..51) | 348772370, 1097358139 |
| 6 | 2 | L A→A | N0 a, N4 a, N6 a, F0 a | at F0: `∅` → `b^* a^*` | x0 at N0 → ? (Δ -4734..-1924); x1 at N4 → ? (Δ -663..103); x2 at N6 → ? (Δ 1352..2745); x3 at F0 → ? (Δ 600..3028); z0 → 1; z1 → ? (14..19) | 753360386, 1733499826 |

**Phase level, side R.** 390 phase starts, 61 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 46 | R F→F | N6 a, N4 a, N2 a | at N1: `b^* a^*` → `∅` | x0 at N6 → ? (Δ -1744..8695); x1 at N4 → ? (Δ -7320..1796); x2 at N2 → ? (Δ -4357..212) | 776155, 1025075, 1345795, … |
| 2 | 43 | R F→F | N4 a, N2 a | at N1: `b^* a^*` → `∅` | x0 at N4 → ? (Δ 1..4252); x1 at N2 → ? (Δ -4168..38) | 1335, 1543, 1733, … |
| 3 | 35 | R F→F | N4 a, N2 a, N0 a |  | x0 at N4 → ? (Δ -2179..3095); x1 at N2 → ? (Δ -2503..2032); x2 at N0 → ? (Δ -1255..556) | 290894, 373480, 539932, … |
| 4 | 32 | R F→F | N6 a, N4 a, N2 a, N0 a |  | x0 at N6 → ? (Δ -2442..5602); x1 at N4 → ? (Δ -3867..2002); x2 at N2 → ? (Δ -4088..2568); x3 at N0 → ? (Δ -785..256) | 3588390, 8379382, 8912562, … |
| 5 | 24 | R F→F | F0 a, N6 a, N4 a, N2 a, N0 a |  | x0 at F0 → ? (Δ -1793..3690); x1 at N6 → ? (Δ -4246..5589); x2 at N4 → ? (Δ -4064..2003); x3 at N2 → ? (Δ -2932..4752); x4 at N0 → ? (Δ -629..335) | 17280115, 24741051, 25645220, … |
| 6 | 21 | R F→F | F0 a, N6 a, N4 a, N2 a | at N1: `b^* a^*` → `∅` | x0 at F0 → ? (Δ -788..6066); x1 at N6 → ? (Δ -3023..5219); x2 at N4 → ? (Δ -6942..769); x3 at N2 → ? (Δ -5223..210) | 12074415, 14820275, 19389897, … |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF` and `python3 tools/ruledraft/deepview.py 1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF`.

## Visit rules proved in Lean

`lean/VisitRules.lean` (generated by `tools/ruledraft/autoprove.py`): 2 rules, each for every value of its variables and any tape beyond its window; together they apply to 221 of the 2430 observed consecutive visits.

- `visit_R_1` (206 visits): `L 0 (1)^v3+2 0 (1)^v1+2 0 F> 1 0^inf` → `L 0 (1)^v3+3 0 (1)^v1+6 0 F> 0 0^inf`
- `visit_R_2` (15 visits): `0^inf (1)^v3+2 0 (1)^v1+2 0 F> 1 0^inf` → `0^inf (1)^v3+3 0 (1)^v1+6 0 F> 0 0^inf`
