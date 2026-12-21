# Draft rule table: `1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F10. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** At the left end the tape is two to four blocks of 1s separated by single 0s, with lengths in ratios near 2:1 or halved again; at the right end it is an alternating stretch followed by a solid block. Width ~ t^(1/3).

**Why a rule table is or is not there yet.** At 10^9 steps the visits to the tape ends follow 43 kinds of change, and the 10 most common cover 82% of them, so the run inside a phase is a short rule table (below). A visit often changes the tape far from the end the head came from (77% of visits change a word in the far half; median 2 words changed, 90th percentile 4): the interior is rewritten all the time, as in a gas of moving defects, not only at the ends. The accelerated run (rleaccel_rec, setting 4b) reached about 10^11 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 2700 of 2700 visits (from step 1). **Verdict: mostly** (a short table covers most of the run, with rare exceptions). Kinds: 43 in 2698 consecutive same-side pairs; top 5 cover 68%, top 10 82%, kinds seen 3 or more times 99%. Cells not in repeated words: 0.1%.

Words: `a = 1`, `b = 10`

Last tape (from the left): `b^1333 a^1336`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 998 | L D→C | N0 a, N2 a |  | x0 at N0 → x0 − 1; x1 at N2 → x1 + 1 | 10, 12, 16, … |
| 2 | 253 | L C→D | N0 a, N2 a | at N3: `0 a^*` → `∅` | x0 at N0 → 1/2·x0 + x1 + 4; x1 at N2 → 1/2·x0 + y0 | 79, 259, 379, … |
| 3 | 252 | L C→D | N0 a, N2 a | at N2: `∅` → `0 a^*` | x0 at N0 → 1/2·x0 + 5/2; x1 at N2 → 1/2·x1 + 1/2·x0 + 3; z0 → 1/2·x1 − 3/2 | 201, 317, 443, … |
| 4 | 190 | L C→D | N0 a, N2 a, N4 a |  | x0 at N0 → 1/2·x0 + 5/2; x1 at N2 → ? (Δ 1..331); x2 at N4 → 1/2·x1 − 3/2 | 489, 1059, 1637, … |
| 5 | 137 | R E→D | N3 b, N1 b | at N0: `1` → `a^*` | x0 at N3 → 1/2·x0 + 2; x1 at N1 → 1/2·x1 + 1/2·x0 − 1; z0 → x1 + 4 | 490, 922, 1476, … |
| 6 | 129 | L C→D | N0 a, N2 a |  | x0 at N0 → ? (Δ -3..7); x1 at N2 → ? (Δ -3..7) | 59, 257, 3859, … |
| 7 | 109 | R D→E | N1 b | at N0: `a^*` → `0 b^* 1` | x0 at N1 → 1/2·x0 + 1/2·y0 + 2; z0 → 1/2·x0 − 1 | 291, 1613, 4917, … |
| 8 | 59 | R D→D | N3 b, N0 a | at N2: `0 b^*` → `∅` | x0 at N3 → ? (Δ 21..1010); x1 at N0 → 1/2·x0 + y0 + 11/2 | 3145, 5023, 16309, … |
| 9 | 48 | R D→E | N3 b, N1 b | at N0: `a^*` → `1` | x0 at N3 → ? (Δ 10..1207); x1 at N1 → 1/2·x1 + 1/4·x0 − 3/4 | 967, 7681, 11569, … |
| 10 | 47 | R D→D | N3 b, N1 b, N0 a |  | x0 at N3 → 1/2·x0 + 2; x1 at N1 → ? (Δ 1..166); x2 at N0 → x1 + 5 | 1677, 6077, 8275, … |

**Phase level, side L.** 145 phase starts (a change of a kind not seen in the last four), 6 kinds of change between consecutive starts, top 10 cover 100%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 42 | L D→D | N0 a, N2 a, N4 a |  | x0 at N0 → by x2 mod 4: x2≡0: 1/6·x2 + 14/3, x2≡1: x2 + 7, x2≡3: x2 + 11; x1 at N2 → ? (no small affine law); x2 at N4 → by x2 mod 4: x2≡0: 5/4·x2 + 6, x2≡1: 3/2·x2 + 13/2, x2≡3: 3/2·x2 + 23/2 | 11037, 27722, 47033, … |
| 2 | 37 | L D→D | N0 a, N2 a | at N2: `∅` → `0 a^*` | x0 at N0 → 1/2·x0 + 8; x1 at N2 → 3/2·x1 + 18; z0 → 1/4·x0 + 1/2 | 2972, 24518, 66800, … |
| 3 | 36 | L D→D | N0 a, N2 a | at N3: `0 a^*` → `∅` | x0 at N0 → ? (Δ 53..2318); x1 at N2 → ? (Δ -1137..-19) | 7033, 64723, 98394, … |
| 4 | 27 | L D→D | N0 a, N2 a |  | x0 at N0 → ? (Δ 15..27); x1 at N2 → ? (Δ 1..9) | 34953, 248361, 427965, … |
| 5 | 1 | L D→D | N0 a, N2 a, N4 a | at N4: `∅` → `0 a^*` | x0 at N0 → x0 − 341; x1 at N2 → x1 − 517; x2 at N4 → x2 + 530; z0 → 348 | 3503365 |
| 6 | 1 | L D→D | N0 a, N2 a | at N3: `0 a^* 0 a^*` → `∅` | x0 at N0 → x0 + 1424; x1 at N2 → x1 − 4 | 2491783 |

**Phase level, side R.** 5 phase starts (a change of a kind not seen in the last four), 1 kinds of change between consecutive starts, top 10 cover 100%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 4 | R D→D | N3 b, N1 b, N0 a |  | x0 at N3 → ? (Δ -521..144); x1 at N1 → ? (Δ 216..466); x2 at N0 → ? (Δ 144..726) | 51503328, 160479564, 325207728, … |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `4b` (block size and back symbol chosen by its probe), 402038 macro steps, about 10^11 machine steps, ended by budget. Each token is a run of one 4-cell block. 4000 end visits (10^10 to 10^11 steps); 212 kinds of change, top 10 cover 18%.

Blocks: `a = 1111`, `b = 1011`, `c = 1110`, `d = 0101`, `e = 0100`, `f = 1010`, `g = 1000`, `h = 0111`, `i = 0010`, `j = 1101`, `k = 1100`, `l = 1001`, `m = 0001`

Last tape: `a^67 h^1 a^1152 b^1 a^3585 j^1 a^1512 c^1`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 76 | L C→D | N0 a, N4 a | at N1: `h^* a^* h^*` → `b^*` | x0 at N0 → 1/2·x0 + y1 + 3/2; x1 at N4 → x1 + 1/2·x0 + 1/2; z0 → 1 | 296106, 9473226, 10350942, … |
| 2 | 74 | L D→A | N0 a | at N1: `j^* a^*` → `h^* a^* h^* a^* k^*` | x0 at N0 → 1/2·x0 + 1; z0 → 1; z1 → 1/2·x0 + 1/2·y1 + 1/2; z2 → 1; z3 → 1/2·y1 − 3/2; z4 → 1 | 12398370, 12945986, 13558074, … |
| 3 | 74 | L D→A | N0 a | at N1: `h^* a^*` → `b^* a^* b^* a^* k^*` | x0 at N0 → 1/2·x0 + 1/2; z0 → 1; z1 → 1/2·x0 + 1/2·y1 + 1/2; z2 → 1; z3 → 1/2·y1 − 1; z4 → 1 | 12477234, 12820778, 13640538, … |
| 4 | 74 | L C→D | N0 a | at N1: `c^* a^* c^*` → `h^* a^* j^* a^* g^*` | x0 at N0 → 1/2·x0 + 1; z0 → 1; z1 → 1/2·x0 + 1/2·y1 + 1/2; z2 → 1; z3 → 1/2·y1 − 1/2; z4 → 1 | 12763200, 13110632, 13939464, … |
| 5 | 74 | L D→A | N0 a | at N1: `h^* a^*` → `c^* a^* c^* a^* k^*` | x0 at N0 → 1/2·x0; z0 → 1; z1 → 1/2·x0 + 1/2·y1 + 1/2; z2 → 1; z3 → 1/2·y1 − 1/2; z4 → 1 | 12904182, 12994302, 14086782, … |
| 6 | 73 | L A→C | N0 a | at N3: `g^*` → `c^*` | x0 at N0 → x0 + 1; z0 → 1 | 29072278, 31824118, 34700374, … |
| 7 | 71 | L C→D | N0 a | at N1: `b^* a^* c^*` → `c^* a^* b^* a^* g^*` | x0 at N0 → 1/2·x0; z0 → 1; z1 → 1/2·x0 + 1/2·y1 + 3/2; z2 → 1; z3 → 1/2·y1 − 1/2; z4 → 1 | 12091652, 12683436, 13237244, … |
| 8 | 69 | L C→D | N0 a | at N1: `c^* a^* c^*` → `j^* a^* h^* a^* g^*` | x0 at N0 → 1/2·x0 + 1/2; z0 → 1; z1 → 1/2·x0 + 1/2·y1 + 3/2; z2 → 1; z3 → 1/2·y1 − 1; z4 → 1 | 12051252, 12138348, 13194972, … |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB` and `python3 tools/ruledraft/deepview.py 1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB`.

## Visit rules proved in Lean

`lean/VisitRules.lean` (generated by `tools/ruledraft/autoprove.py`): 3 rules, each for every value of its variables and any tape beyond its window; together they apply to 996 of the 2698 observed consecutive visits.

- `visit_L_1` (451 visits): `0^inf D> (1)^v0+2 0 (1)^v2+2 0^inf` → `0^inf C> (1)^v0+1 0 (1)^v2+3 0^inf`
- `visit_L_2` (490 visits): `0^inf D> (1)^v0+2 0 (1)^v2+2 0 (1)^v4+2 0^inf` → `0^inf C> (1)^v0+1 0 (1)^v2+3 0 (1)^v4+2 0^inf`
- `visit_L_3` (55 visits): `0^inf D> (1)^v0+2 0 (1)^v2+2 0 (1)^v4+2 0 (1)^v6+2 0^inf` → `0^inf C> (1)^v0+1 0 (1)^v2+3 0 (1)^v4+2 0 (1)^v6+2 0^inf`
