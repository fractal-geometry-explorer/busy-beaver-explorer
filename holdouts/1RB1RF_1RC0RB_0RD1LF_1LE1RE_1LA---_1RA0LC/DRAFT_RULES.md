# Draft rule table: `1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LA---_1RA0LC`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F10. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** Runs of 10 pairs separated by markers, and a unary block 1^m at the right end that doubles in chains (m to 2m+12 or 2m+14) while the last pair run pays for it; the chain step is proved in Lean for all parameters, what happens at a chain's end is not yet worked out.

**Why a rule table is or is not there yet.** At 10^9 steps the 2769 visits to the tape ends show 98 different kinds of change (14 of them first seen in the second half); the 10 most common cover only 84%. A visit often changes the tape far from the end the head came from (54% of visits change a word in the far half; median 2 words changed, 90th percentile 4): the interior is rewritten all the time, as in a gas of moving defects, not only at the ends. The accelerated run (rleaccel_rec, setting 6b) reached about 10^10 steps; between its phase starts there are 22 kinds of change in 27 phases, and 2 exponent laws of the common kinds are not affine in one or two old exponents (with residues up to 8).

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 2771 of 2771 visits (from step 1). **Verdict: scattered** (many kinds of change, none dominant). Kinds: 98 in 2769 consecutive same-side pairs; top 5 cover 65%, top 10 84%, kinds seen 3 or more times 98%. Cells not in repeated words: 0.0%.

Words: `a = 10`, `b = 1`

Last tape (from the left): `a^2621 b^3911 0`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 484 | R C→F | N3 a, N2 b | at N1: `0 b^*` → `∅` | x0 at N3 → x0 − 1; x1 at N2 → x1 + 5 | 92, 156, 188, … |
| 2 | 481 | R F→F | N1 a, N0 b | at N0: `∅` → `0` | x0 at N1 → x0 − 1; x1 at N0 → x1 + 1 | 92, 156, 188, … |
| 3 | 371 | R F→B | N2 a, N1 b | at N0: `0` → `∅` | x0 at N2 → x0 − 1/2·x1 − 7/2; x1 at N1 → 2·x1 + 12 | 2914, 7394, 10402, … |
| 4 | 297 | R B→C | N1 a, N0 b | at N0: `∅` → `0 b^*` | x0 at N1 → x0 − 1/2·x1 − 4; x1 at N0 → 2·x1 + 13; z0 → 2 | 13010, 26258, 44114, … |
| 5 | 174 | R A→C | N1 a, N0 b | at N0: `∅` → `0 b^*` | x0 at N1 → x0 − 1/2·x1 − 5/2; x1 at N0 → 2·x1 + 7; z0 → 2 | 487, 2119, 8839, … |
| 6 | 162 | R A→A | N1 a, N0 b |  | x0 at N1 → x0 − 1; x1 at N0 → x1 + 7 | 37, 453 |
| 7 | 161 | R C→A | N2 a, N0 b | at N1: `00` → `∅` | x0 at N2 → x0 + 1; x1 at N0 → x1 + 8 | 44 |
| 8 | 75 | L C→F | none | at N0: `a^* b^*` → `b^* 0 a^*` | z0 → 2; z1 → y0 | 41, 73, 137, … |
| 9 | 67 | R A→C | N2 a, N0 b |  | x0 at N2 → x0 + 1/2·x1 + 3/2; x1 at N0 → 2 | 79, 151, 331, … |
| 10 | 67 | L C→F | N2 a | at N0: `a^*` → `b^* 0 a^* b^*` | x0 at N2 → x0 − 2; z0 → 2; z1 → y0; z2 → 2 | 25, 121, 137, … |

**Phase level, side L.** 12 phase starts (a change of a kind not seen in the last four), 4 kinds of change between consecutive starts, top 10 cover 100%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 5 | L C→C | N0 a, N2 a |  | x0 at N0 → ? (Δ -592..972); x1 at N2 → ? (Δ -873..755) | 1840235, 46638469, 51814477, … |
| 2 | 2 | L C→C | N0 a, N2 a | at N1: `∅` → `b^*` | x0 at N0 → ? (Δ -82..362); x1 at N2 → ? (Δ 50..343); z0 → 2 | 7353597, 59436968 |
| 3 | 2 | L C→C | N0 a, N3 a |  | x0 at N0 → ? (Δ -128..1384); x1 at N3 → ? (Δ -1100..907) | 32834359, 39773099 |
| 4 | 2 | L C→C | N0 a, N3 a | at N1: `b^*` → `∅` | x0 at N0 → ? (Δ -254..1442); x1 at N3 → ? (Δ -1249..1010) | 62889184, 127719395 |

**Phase level, side R.** 150 phase starts (a change of a kind not seen in the last four), 33 kinds of change between consecutive starts, top 10 cover 77%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 25 | R C→C | N3 a | at N2: `∅` → `0 a^*` | x0 at N3 → ? (Δ -3692..11); z0 → ? (13..3726) | 114366, 127875, 397472, … |
| 2 | 20 | R C→C | N5 a, N3 a |  | x0 at N5 → ? (Δ -2124..960); x1 at N3 → ? (Δ -927..2161) | 250185, 260205, 292665, … |
| 3 | 17 | R C→C | N3 a |  | x0 at N3 → ? (Δ 21..50) | 88210, 98295, 103181, … |
| 4 | 16 | R C→C | N5 a | at N4: `0 a^*` → `∅` | x0 at N5 → ? (Δ 43..1146) | 144617, 183763, 369552, … |
| 5 | 10 | R C→C | N6 a, N5 b, N3 a |  | x0 at N6 → ? (Δ -1299..374); x1 at N5 → ? (Δ -1352..5192); x2 at N3 → ? (Δ -1268..323) | 318732, 336948, 422892, … |
| 6 | 7 | R C→C | N3 a, N2 b |  | x0 at N3 → ? (Δ -1049..821); x1 at N2 → ? (Δ -1600..2176) | 41209, 441177, 1038629, … |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `6b` (block size and back symbol chosen by its probe), 259999 macro steps, about 10^10 machine steps, ended by budget. Each token is a run of one 6-cell block. 4000 end visits (10^9 to 10^10 steps); 474 kinds of change, top 10 cover 28%.

Blocks: `a = 001010`, `b = 101010`, `c = 101001`, `d = 010101`, `e = 010001`, `f = 011111`, `g = 111111`, `h = 010111`, `i = 101011`, `j = 101111`, `k = 111010`, `l = 100101`, `m = 010100`, `n = 000001`, `o = 001111`, `p = 111110`, `q = 010000`, `r = 010010`, `s = 111101`, `t = 100011`, `u = 100010`, `v = 101101`, `w = 101000`, `x = 110101`, `y = 011010`, `z = 000111`

Last tape: `a^1 b^2942 l^1 d^3755 g^2`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 134 | R B→D | N1 d | at N0: `g^*` → `h^* g^* p^*` | x0 at N1 → x0 − y0 − 2; z0 → 1; z1 → 2·y0 + 1; z2 → 1 | 672, 538752, 3833760, … |
| 2 | 127 | R A→D | N1 b, N0 g | at N0: `∅` → `k^*` | x0 at N1 → x0 − x1 − 1; x1 at N0 → 2·x1 + 1; z0 → 1 | 2916, 2232036, 15350724, … |
| 3 | 113 | R D→A | N2 b | at N1: `g^* k^*` → `j^* g^*` | x0 at N2 → x0 − y0 − 3; z0 → 1; z1 → 2·y0 + 4 | 13928, 448904, 872360, … |
| 4 | 112 | R F→B | N2 d, N0 g | at N1: `f^*` → `∅` | x0 at N2 → x0 − x1 − 2; x1 at N0 → 2·x1 + 4 | 672, 3833760, 58277952, … |
| 5 | 112 | R D→B | N3 d, N1 g | at N0: `p^*` → `∅` | x0 at N3 → x0 − x1 − 2; x1 at N1 → 2·x1 + 4 | 2924, 2160908, 15350732, … |
| 6 | 107 | R B→F | N1 d, N0 g |  | x0 at N1 → x0 − x1 − 1; x1 at N0 → 2·x1 + 2 | 2924, 1127852, 15350732, … |
| 7 | 105 | R A→C | N1 b, N0 g | at N0: `∅` → `i^*` | x0 at N1 → x0 − x1 − 2; x1 at N0 → 2·x1 + 2; z0 → 1 | 672, 3833760, 5597952, … |
| 8 | 105 | R F→C | N2 d, N0 g | at N0: `∅` → `s^*` | x0 at N2 → x0 − x1 − 2; x1 at N0 → 2·x1 + 2; z0 → 1 | 2916, 10404, 15350724, … |

**Phase level, side L.** 6 phase starts, 5 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1 | L A→A | N1 b | at N2: `c^* d^* q^*` → `d^*` | x0 at N1 → x0 − 502; z0 → 3887 | 4811884172 |
| 2 | 1 | L A→A | N1 b | at N2: `d^*` → `v^* d^* m^*` | x0 at N1 → x0 + 4151; z0 → 1; z1 → 362; z2 → 1 | 9782153630 |
| 3 | 1 | L A→A | N1 b | at N2: `v^* d^* m^*` → `i^* d^* q^*` | x0 at N1 → x0 + 205; z0 → 1; z1 → 260; z2 → 1 | 2100532178 |
| 4 | 1 | L A→A | N1 b | at N2: `i^* d^* q^*` → `v^* d^* m^*` | x0 at N1 → x0 − 2489; z0 → 1; z1 → 2904; z2 → 1 | 3131049312 |
| 5 | 1 | L A→A | N1 b | at N2: `v^* d^* m^*` → `c^* d^* q^*` | x0 at N1 → x0 − 1445; z0 → 1; z1 → 5261; z2 → 1 | 18612778414 |

**Phase level, side R.** 23 phase starts, 17 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 3 | R B→B | N2 b, N1 d |  | x0 at N2 → ? (Δ -2280..96); x1 at N1 → ? (Δ -48..2564) | 232764116, 250689144, 5929334782 |
| 2 | 2 | R B→F | N2 b, N0 g | at N1: `d^*` → `c^* d^* f^*` | x0 at N2 → ? (Δ 98..206); x1 at N0 → x1 − 1; z0 → 1; z1 → ? (90..164); z2 → 1 | 271968198, 458073404 |
| 3 | 2 | R F→B | N4 b, N0 g | at N3: `c^* d^* f^*` → `d^*` | x0 at N4 → x0 + 50; x1 at N0 → x1 + 1; z0 → ? (66..140) | 127436264, 138056990 |
| 4 | 2 | R A→A | N5 b, N3 d, N1 b |  | x0 at N5 → ? (Δ 200..784); x1 at N3 → ? (Δ -784..-200); x2 at N1 → ? (Δ 50..196) | 272398972, 999583784 |
| 5 | 1 | R B→A | N2 b | at N1: `d^*` → `i^* d^* r^* b^*` | x0 at N2 → x0 − 574; z0 → 1; z1 → 2271; z2 → 1; z3 → 78 | 705041122 |
| 6 | 1 | R A→B | none | at N6: `a^* b^* i^* d^* r^* b^*` → `n^* d^* w28^* b^* d^*` | z0 → 1; z1 → 1645; z2 → 1; z3 → 994; z4 → 398 | 413432004 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LA---_1RA0LC` and `python3 tools/ruledraft/deepview.py 1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LA---_1RA0LC`.

## Visit rules proved in Lean

`lean/VisitRules.lean` (generated by `tools/ruledraft/autoprove.py`): 6 rules, each for every value of its variables and any tape beyond its window; together they apply to 389 of the 2769 observed consecutive visits.

- `visit_R_1` (113 visits): `0^inf (1010)^v1 1 0 1 0 1 0 1 0 1 0 (11)^v0 1 1 1 F> 1 0^inf` → `0^inf (1010)^v1 1 0 1 0 1 0 1 0 (11)^v0 1 1 1 1 1 F> 0 0^inf`
- `visit_R_2` (137 visits): `L 0 (1010)^v1 1 0 1 0 1 0 1 0 (11)^v0 1 1 1 F> 1 0^inf` → `L 0 (1010)^v1 1 0 1 0 1 0 (11)^v0 1 1 1 1 1 F> 0 0^inf`
- `visit_R_3` (84 visits): `0^inf (1010)^v1 1 0 1 0 1 0 1 0 (11)^v0 1 1 1 F> 1 0^inf` → `0^inf (1010)^v1 1 0 1 0 1 0 (11)^v0 1 1 1 1 1 F> 0 0^inf`
- `visit_R_4` (29 visits): `0^inf (1010)^v1 1 0 1 0 1 0 1 0 (11)^v0 1 1 1 A> 1 0^inf` → `0^inf (1010)^v1 1 0 1 0 1 0 (11)^v0 1 1 1 1 1 1 1 1 1 1 A> 1 0^inf`
- `visit_R_5` (7 visits): `0^inf (1010)^v4 1 0 1 0 1 0 1 0 (11)^v3 1 1 1 1 0 (1010)^v1 1 0 1 0 1 0 1 0 (11)^v0 1 1 1 A> 1 0^inf` → `0^inf (1010)^v4 1 0 1 0 1 0 1 0 (11)^v3 1 1 1 1 0 (1010)^v1 1 0 1 0 1 0 (11)^v0 1 1 1 1 1 1 1 1 1 1 A> 1 0^inf`
- `visit_R_6` (19 visits): `0^inf (1010)^v1 1 0 1 0 1 0 1 0 1 0 (11)^v0 1 1 1 A> 1 0^inf` → `0^inf (1010)^v1 1 0 1 0 1 0 1 0 (11)^v0 1 1 1 1 1 1 1 1 1 1 A> 1 0^inf`
