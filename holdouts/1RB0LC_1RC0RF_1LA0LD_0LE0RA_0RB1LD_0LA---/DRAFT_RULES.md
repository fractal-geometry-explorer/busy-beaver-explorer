# Draft rule table: `1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F10. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** The tape is an alternating stretch 1 0 1 0 … with one or two extra 1s (markers) in it; the markers move so that the stretch is cut in halves, thirds and back to one piece. Width ~ t^(1/3). Accelerated run: no halt in 1.09e22 steps.

**Why a rule table is or is not there yet.** At 10^9 steps the visits to the tape ends follow 51 kinds of change, and the 10 most common cover 99% of them, so the run inside a phase is a short rule table (below). A visit often changes the tape far from the end the head came from (59% of visits change a word in the far half; median 2 words changed, 90th percentile 2): the interior is rewritten all the time, as in a gas of moving defects, not only at the ends. The accelerated run (rleaccel_rec, setting 2b) reached about 10^11 steps; between its phase starts there are 15 kinds of change in 81 phases, a candidate phase map, and 14 exponent laws of the common kinds are not affine in one or two old exponents (with residues up to 8).

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 20000 of 93749 visits (from step 699689969). **Verdict: mostly** (a short table covers most of the run, with rare exceptions). Kinds: 51 in 19998 consecutive same-side pairs; top 5 cover 99%, top 10 99%, kinds seen 3 or more times 100%. Cells not in repeated words: 0.1%.

Words: `a = 01`

Last tape (from the left): `11 a^890 1 a^886 11`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 19650 | L E→E | N1 a, N3 a |  | x0 at N1 → x0 − 1; x1 at N3 → x1 + 1 | 22, 28, 34, … |
| 2 | 36 | L E→E | N3 a | at N0: `0 a^* 00` → `00100` | x0 at N3 → x0 + 1 | 16 |
| 3 | 36 | L E→E | N1 a | at N0: `00100` → `000` | x0 at N1 → x0 + 1 | 10 |
| 4 | 35 | L D→E | none | at N0: `a^* 00011` → `0 a^* 00 a^* 1` | z0 → y0 − 1; z1 → 2 | 599, 1175, 1193, … |
| 5 | 21 | R C→C | N3 a, N1 a | at N2: `1` → `0` | x0 at N3 → x0 + 1/2·x1 − 1/2; x1 at N1 → 1/2·x1 + 3/2 | 4742, 15690, 17586, … |
| 6 | 17 | L D→D | none | at N0: `11 a^* 00011` → `a^* 00011 a^* 1` | z0 → 1/2·y0 + 1; z1 → 1/2·y0 | 230883, 237999, 813275, … |
| 7 | 15 | L E→D | N3 a | at N0: `000 a^* 1` → `11 a^* 00011` | x0 at N3 → 1/2·x0 − 1/2; z0 → 1/2·x0 + y0 + 1/2 | 941653, 955969, 984925, … |
| 8 | 12 | L C→D | none | at N0: `0 a^*` → `11 a^* 0001` | z0 → y0 − 1 | 9633, 9651, 9723, … |
| 9 | 11 | L D→D | none | at N0: `11 a^* 0001` → `a^* 00011 a^*` | z0 → 1/2·y0 + 1; z1 → 1/2·y0 | 3774675, 3889755, 3947943, … |
| 10 | 11 | R C→C | N1 a | at N0: `∅` → `1 a^*` | x0 at N1 → 1/2·x0 + 3; z0 → 1/2·x0 − 1 | 5671534, 5844298, 5931652, … |

**Phase level, side L.** 35 phase starts (a change of a kind not seen in the last four), 10 kinds of change between consecutive starts, top 10 cover 100%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 8 | L E→E | N1 a, N5 a | at N6: `1 a^*` → `∅` | x0 at N1 → ? (Δ -330..372); x1 at N5 → ? (Δ 102..957) | 1944753, 2064273, 2313255, … |
| 2 | 8 | L E→E | N1 a, N5 a | at N5: `∅` → `1 a^*` | x0 at N1 → 1/2·x0 + 1/4·x1 + 3/4; x1 at N5 → 1/4·x1 + 1/2·x0 + 7/4; z0 → 1/2·x1 − 1/2 | 4623015, 4806563, 4857413, … |
| 3 | 6 | L E→E | N1 a, N5 a |  | x0 at N1 → ? (Δ 3..555); x1 at N5 → ? (Δ -549..6) | 7777712, 8190728, 9774410, … |
| 4 | 3 | L E→E | N1 a, N5 a | at N5: `∅` → `1 a^* 0001` | x0 at N1 → ? (Δ -642..61); x1 at N5 → ? (Δ -953..-419); z0 → ? (845..1294) | 11300987, 11408129, 14904175 |
| 5 | 3 | L E→E | N1 a, N5 a | at N6: `1 a^* 0001` → `∅` | x0 at N1 → ? (Δ -212..651); x1 at N5 → ? (Δ 651..1353) | 2295795, 3739465, 15995329 |
| 6 | 2 | L E→E | N1 a, N5 a, N7 a |  | x0 at N1 → ? (Δ -172..268); x1 at N5 → ? (Δ -172..268); x2 at N7 → ? (Δ -527..353) | 5969574, 10545202 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `2b` (block size and back symbol chosen by its probe), 102746 macro steps, about 10^11 machine steps, ended by budget. Each token is a run of one 2-cell block. 4000 end visits (10^10 to 10^11 steps); 90 kinds of change, top 10 cover 58%.

Blocks: `a = 01`, `b = 10`, `c = 11`, `d = 00`

Last tape: `c^1 a^4436 b^4433 c^1`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 497 | R C→C | N2 a, N1 b | at N1: `∅` → `d^*` | x0 at N2 → x0 + 1/2·x1 − 1; x1 at N1 → 1/2·x1 + 1; z0 → 1 | 870, 11686, 16942, … |
| 2 | 341 | L E→E | N2 a | at N0: `a^*` → `∅` | x0 at N2 → x0 + 1 | 10 |
| 3 | 240 | R C→C | N2 a, N1 b | at N2: `∅` → `c^*` | x0 at N2 → 1/2·x1 + 5/2; x1 at N1 → 1/2·x1 − 1/2; z0 → 1 | 70148992, 70450834, 70753324, … |
| 4 | 231 | L E→A | N1 a, N2 b | at N0: `∅` → `b^* a^*` | x0 at N1 → 1; x1 at N2 → 1/2·x1; z0 → 1; z1 → x0 + 1/2·x1 | 1152924, 3128544, 11729188, … |
| 5 | 181 | R C→C | N1 b | at N4: `c^* a^* d^*` → `a^*` | x0 at N1 → x0 + y1 + 4; z0 → 1 | 62764, 70462, 73286, … |
| 6 | 178 | R C→C | N3 a, N1 b | at N2: `d^*` → `∅` | x0 at N3 → 1; x1 at N1 → x1 + x0 + 2 | 23388570, 23489196, 23590038, … |
| 7 | 168 | L A→D | N0 b, N3 a | at N1: `a^* d^*` → `d^* c^*` | x0 at N0 → 1/2·y0 + 1; x1 at N3 → ? (Δ 691..4006); z0 → 1; z1 → 1 | 2891196, 3278196, 3689496, … |
| 8 | 168 | L D→D | N0 b | at N2: `∅` → `b^*` | x0 at N0 → 1; z0 → x0 − 1 | 1445588, 1639088, 1844738, … |

**Phase level, side L.** 10 phase starts, 3 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 4 | L E→D | N3 b | at N0: `a^* d^* a^*` → `d^*` | x0 at N3 → ? (Δ 3139..3907); z0 → 1 | 3109680516, 3950391882, 4891577322, … |
| 2 | 4 | L D→E | N1 b | at N0: `d^*` → `a^* d^* a^*` | x0 at N1 → ? (Δ -4153..-2941); z0 → 1; z1 → 1; z2 → ? (3177..4269) | 478114196, 4400999592, 4808327844, … |
| 3 | 1 | L D→D | N1 b |  | x0 at N1 → x0 + 768 | 26432589740 |

**Phase level, side R.** 73 phase starts, 12 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 17 | R C→C | N1 b |  | x0 at N1 → ? (Δ 12..96) | 376377412, 428094076, 483138868, … |
| 2 | 17 | R C→C | N2 a, N1 b | at N3: `c^*` → `∅` | x0 at N2 → 1; x1 at N1 → ? (Δ 1089..3762) | 148172620, 151458024, 168579064, … |
| 3 | 14 | R C→C | N2 a, N1 b | at N2: `∅` → `c^*` | x0 at N2 → ? (Δ 1081..4270); x1 at N1 → ? (Δ -4200..-1011); z0 → 1 | 560138522, 951133286, 1205910854, … |
| 4 | 10 | R C→C | N2 a, N1 b |  | x0 at N2 → ? (Δ -2649..2343); x1 at N1 → ? (Δ -2331..2745) | 221310328, 221427040, 282043474, … |
| 5 | 5 | R C→C | N2 a, N1 b | at N2: `∅` → `c^* a^* b^*` | x0 at N2 → ? (Δ 1114..1770); x1 at N1 → ? (Δ -7006..-5008); z0 → 1; z1 → ? (1412..1970); z2 → ? (2522..3521) | 757654786, 971422948, 1211721418, … |
| 6 | 3 | R C→C | N2 a, N1 b | at N5: `c^* a^* b^*` → `∅` | x0 at N2 → 1; x1 at N1 → ? (Δ 5776..7102) | 1408981500, 1950756822, 4539501536 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---` and `python3 tools/ruledraft/deepview.py 1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---`.

## Visit rules proved in Lean

`lean/VisitRules.lean` (generated by `tools/ruledraft/autoprove.py`): 4 rules, each for every value of its variables and any tape beyond its window; together they apply to 18971 of the 19998 observed consecutive visits.

- `visit_L_1` (11586 visits): `0^inf E> 0 (01)^v1+2 0 0 (01)^v3+2 1 (01)^v5+2 0^inf` → `0^inf E> 0 (01)^v1+1 0 0 (01)^v3+3 1 (01)^v5+2 0^inf`
- `visit_L_2` (5799 visits): `0^inf E> 0 (01)^v1+2 0 0 (01)^v3+2 1 (01)^v5+2 1 (01)^v7+2 0^inf` → `0^inf E> 0 (01)^v1+1 0 0 (01)^v3+3 1 (01)^v5+2 1 (01)^v7+2 0^inf`
- `visit_L_3` (1550 visits): `0^inf E> 0 (01)^v1+2 0 0 (01)^v3+2 1 (01)^v5+2 1 (01)^v7+2 0 0 0 1 0^inf` → `0^inf E> 0 (01)^v1+1 0 0 (01)^v3+3 1 (01)^v5+2 1 (01)^v7+2 0 0 0 1 0^inf`
- `visit_L_4` (36 visits): `0^inf E> 0 0 1 0 0 (01)^v1+2 1 R` → `0^inf E> 0 0 0 (01)^v1+3 1 R`
