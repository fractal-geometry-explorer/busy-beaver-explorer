# Draft rule table: `1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LF---_1LA0LE`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F10. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** Decoded: a front halves blocks of 10 pairs with a binary cascade of resets (exact pass map, matches all simulated passes). Rare restarts replay the run from blank inside a buffer; a buffer 2 mod 3 halts. Model: one restart (merges) in 4.29e10 passes, ~1e32 steps. Accelerated run: no halt in 6.33e22 steps.

**Why a rule table is or is not there yet.** At 10^9 steps the visits to the tape ends follow 32 kinds of change, and the 10 most common cover 99% of them, so the run inside a phase is a short rule table (below). A visit often changes the tape far from the end the head came from (76% of visits change a word in the far half; median 2 words changed, 90th percentile 5): the interior is rewritten all the time, as in a gas of moving defects, not only at the ends. The accelerated run (rleaccel_rec, setting 6b) reached about 10^11 steps; between its phase starts there are 27 kinds of change in 51 phases, and 8 exponent laws of the common kinds are not affine in one or two old exponents (with residues up to 8).

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 2093 of 2093 visits (from step 1). **Verdict: mostly** (a short table covers most of the run, with rare exceptions). Kinds: 32 in 2091 consecutive same-side pairs; top 5 cover 76%, top 10 99%, kinds seen 3 or more times 99%. Cells not in repeated words: 0.1%.

Words: `a = 10`, `b = 0`, `c = 1`

Last tape (from the left): `c^4 0 c^2 0 a^1091 c^3 0 a^205`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 504 | L F→A | N0 c, N2 a | at N2: `∅` → `c^* 0` | x0 at N0 → x0 + 2; x1 at N2 → x1 − 1; z0 → 2 | 23 |
| 2 | 498 | L A→F | N0 c, N4 a, N7 a | at N2: `c^* 0` → `∅` | x0 at N0 → x0 − 2; x1 at N4 → ? (Δ -452..518); x2 at N7 → ? (Δ -508..455) | 1510, 1806, 2598, … |
| 3 | 290 | R B→B | N1 a, N0 b |  | x0 at N1 → ? (Δ -424..322); x1 at N0 → ? (Δ -640..852) | 173, 253, 6623, … |
| 4 | 144 | R D→B | N3 a, N2 b | at N0: `b^*` → `∅` | x0 at N3 → x0 + 1; x1 at N2 → x1 + 2 | 160, 188, 216, … |
| 5 | 144 | R B→D | N2 a, N1 b |  | x0 at N2 → x0 + 1/4·x1 − 1/4; x1 at N1 → 1/2·x1 + 3/2 | 97, 187, 305, … |
| 6 | 138 | R B→C | N2 a, N1 b |  | x0 at N2 → x0 + 1/4·x1 − 3/4; x1 at N1 → 1/2·x1 + 5/2 | 101, 191, 309, … |
| 7 | 138 | R C→B | N2 a, N1 b |  | x0 at N2 → x0 + 1; x1 at N1 → x1 − 1 | 83, 111, 139, … |
| 8 | 74 | R D→D | N2 a, N1 b | at N0: `∅` → `b^*` | x0 at N2 → ? (Δ -519..39); x1 at N1 → ? (Δ -77..1039); z0 → 4 | 1330, 2306, 5900, … |
| 9 | 69 | R B→D | N1 a, N0 b | at N0: `∅` → `1 b^*` | x0 at N1 → ? (Δ -429..295); x1 at N0 → ? (Δ -591..857); z0 → 4 | 673, 3331, 18185, … |
| 10 | 68 | R D→B | N2 a, N1 b | at N0: `1` → `∅` | x0 at N2 → ? (Δ -453..22); x1 at N1 → ? (Δ -38..912) | 3518, 6068, 29598, … |

**Phase level, side L.** 4 phase starts (a change of a kind not seen in the last four), 1 kinds of change between consecutive starts, top 10 cover 100%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 3 | L F→F | N2 a, N5 a |  | x0 at N2 → ? (Δ 33..216); x1 at N5 → ? (Δ 4..31) | 458082, 1077366, 20549079 |

**Phase level, side R.** 87 phase starts (a change of a kind not seen in the last four), 9 kinds of change between consecutive starts, top 10 cover 100%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 16 | R B→B | N2 a, N1 b |  | x0 at N2 → ? (Δ -179..101); x1 at N1 → ? (Δ -188..368) | 4025, 290998, 989462, … |
| 2 | 14 | R B→B | N2 a, N1 b | at N0: `1` → `∅` | x0 at N2 → ? (Δ -332..1); x1 at N1 → ? (Δ 31..691) | 28673, 100750, 1705692, … |
| 3 | 11 | R B→B | N1 a, N0 b | at N0: `∅` → `1` | x0 at N1 → ? (Δ 38..459); x1 at N0 → ? (Δ -877..-3) | 266521, 3277912, 4881820, … |
| 4 | 10 | R B→D | N1 a, N0 b | at N0: `∅` → `1 b^*` | x0 at N1 → ? (Δ -423..72); x1 at N0 → ? (Δ -115..883); z0 → 4 | 680601, 857609, 2049531, … |
| 5 | 10 | R B→B | N1 a, N0 b |  | x0 at N1 → ? (Δ -198..312); x1 at N0 → ? (Δ -606..410) | 1018370, 2071588, 3230907, … |
| 6 | 8 | R D→B | N3 a, N2 b | at N1: `1 b^*` → `∅` | x0 at N3 → ? (Δ 3..424); x1 at N2 → ? (Δ -833..9) | 159470, 395906, 404554, … |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `6b` (block size and back symbol chosen by its probe), 544071 macro steps, about 10^11 machine steps, ended by budget. Each token is a run of one 6-cell block. 4000 end visits (10^9 to 10^11 steps); 173 kinds of change, top 10 cover 31%.

Blocks: `a = 000101`, `b = 010101`, `c = 010100`, `d = 000000`, `e = 001000`, `f = 011101`, `g = 101010`, `h = 010111`, `i = 010000`, `j = 110101`, `k = 100000`, `l = 101000`

Last tape: `b^2103 j^1 b^2103`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 176 | L E→E | N0 b, N2 b | at N3: `c^*` → `∅` | x0 at N0 → ? (Δ -1714..1738); x1 at N2 → ? (Δ -1735..1716) | 42704800, 43885342, 45096472, … |
| 2 | 172 | L E→E | N0 b | at N1: `h^* b^* i^*` → `f^* b^* c^*` | x0 at N0 → ? (Δ -1707..1283); z0 → 1; z1 → ? (23..2086); z2 → 1 | 41406202, 43423366, 44967052, … |
| 3 | 135 | R C→B | N0 d | at N2: `g^* k^*` → `a^* b^*` | x0 at N0 → ? (Δ -906..1706); z0 → 1; z1 → ? (443..2980) | 20827614, 24797874, 24962916, … |
| 4 | 124 | L E→E | N0 b, N2 b | at N3: `i^*` → `c^*` | x0 at N0 → ? (Δ -1838..1655); x1 at N2 → ? (Δ -1652..1839); z0 → 1 | 50700672, 52916034, 58192860, … |
| 5 | 111 | L E→E | N0 b | at N1: `f^* b^* c^*` → `j^* b^*` | x0 at N0 → ? (Δ -1436..1097); z0 → 1; z1 → ? (158..2103) | 39572204, 42892202, 44439314, … |
| 6 | 110 | L E→E | N0 b, N2 b |  | x0 at N0 → ? (Δ -1466..1473); x1 at N2 → ? (Δ -1470..1468) | 47187566, 48842474, 51159736, … |
| 7 | 107 | R C→B | N0 d | at N2: `g^* k^*` → `a^* b^* c^*` | x0 at N0 → ? (Δ -953..845); z0 → 1; z1 → ? (558..2874); z2 → 1 | 20552422, 22428172, 22813150, … |
| 8 | 105 | R C→B | N0 d | at N2: `g^* l^*` → `a^* b^*` | x0 at N0 → ? (Δ -130..1472); z0 → 1; z1 → ? (438..2743) | 22365592, 22909720, 24249292, … |

**Phase level, side L.** 39 phase starts, 16 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 10 | L E→E | N0 b, N2 b |  | x0 at N0 → ? (Δ -956..1421); x1 at N2 → ? (Δ -1252..971) | 1529890952, 1665156154, 1770864906, … |
| 2 | 4 | L E→E | N0 b | at N1: `h^* b^* i^*` → `f^* b^* c^*` | x0 at N0 → ? (Δ -423..544); z0 → 1; z1 → ? (799..1393); z2 → 1 | 18816070280, 23896167806, 24962533754, … |
| 3 | 3 | L E→E | N0 b, N2 b | at N1: `f^*` → `j^*` | x0 at N0 → ? (Δ -845..224); x1 at N2 → ? (Δ 194..858); z0 → 1 | 3152859222, 15072314804, 29306296864 |
| 4 | 3 | L E→E | N0 b | at N1: `j^* b^*` → `h^* b^* i^*` | x0 at N0 → ? (Δ 6..909); z0 → 1; z1 → ? (288..1612); z2 → 1 | 3752250290, 6286314630, 18096743314 |
| 5 | 2 | L E→E | N0 b, N2 b | at N3: `c^*` → `∅` | x0 at N0 → ? (Δ 421..833); x1 at N2 → ? (Δ -787..-373) | 4289819880, 10033707318 |
| 6 | 2 | L E→E | N0 b, N2 b | at N1: `h^*` → `f^*` | x0 at N0 → ? (Δ -335..-331); x1 at N2 → ? (Δ 350..356); z0 → 1 | 1491389610, 4048964906 |

**Phase level, side R.** 14 phase starts, 11 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 2 | R B→C | N0 d | at N2: `a^* b^*` → `g^* k^*` | x0 at N0 → ? (Δ 402..677); z0 → ? (960..1939); z1 → 1 | 32451856718, 109168676608 |
| 2 | 2 | R C→B | N0 d | at N2: `g^* k^*` → `a^* b^*` | x0 at N0 → ? (Δ -714..55); z0 → 1; z1 → ? (1366..2589) | 26922502354, 62037272530 |
| 3 | 1 | R D→B | N0 d | at N2: `g^* k^*` → `a^* b^*` | x0 at N0 → x0 + 257; z0 → 1; z1 → 1063 | 36620578432 |
| 4 | 1 | R C→C | N2 g, N0 d | at N1: `k^*` → `l^*` | x0 at N2 → x0 + 959; x1 at N0 → x1 − 664; z0 → 1 | 44572854570 |
| 5 | 1 | R C→B | N0 d | at N2: `g^* l^*` → `a^* b^*` | x0 at N0 → x0 + 846; z0 → 1; z1 → 1141 | 12697027236 |
| 6 | 1 | R B→D | N0 d | at N2: `a^* b^*` → `g^* k^*` | x0 at N0 → x0 − 506; z0 → 1758; z1 → 1 | 21703571008 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LF---_1LA0LE` and `python3 tools/ruledraft/deepview.py 1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LF---_1LA0LE`.
