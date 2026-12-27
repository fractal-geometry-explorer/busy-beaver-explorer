# Draft rule table: `1RB1RF_1LC0LA_---0LD_1LE1RB_0RA0LB_1RE0RE`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F10. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** In 6-cell blocks the tape is the periodic word 110100 with a few phase defects; sweeps move them, and over each phase the largest block grows by about 4/3. 50 cycle rules proved in Lean; no halt in 9*10^11 steps. Large-scale map not found. Accelerated run: no halt in 1.31e1047 steps.

**Why a rule table is or is not there yet.** At 10^9 steps the visits to the tape ends follow 111 kinds of change, and the 10 most common cover 99% of them, so the run inside a phase is a short rule table (below). Changes stay near the ends (only 0% of visits reach the far half; median 2 words changed). The number of words on the tape keeps growing (1 → 13 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (rleaccel_rec, setting 6b) reached about 10^324 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 17052 of 17052 visits (from step 1). **Verdict: mostly** (a short table covers most of the run, with rare exceptions). Kinds: 111 in 17050 consecutive same-side pairs; top 5 cover 99%, top 10 99%, kinds seen 3 or more times 99%. Cells not in repeated words: 0.1%.

Words: `a = 011010`, `b = 011`

Last tape (from the left): `b^2 010 a^11 11 b^4 010 a^2099 11 b^4 010 a^2047 11 b^8667`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 16831 | R B→B | N2 a, N0 b |  | x0 at N2 → ? (Δ -2..-1); x1 at N0 → ? (no small affine law) | 149, 199, 261, … |
| 2 | 34 | R E→E | N1 a | at N0: `0111` → `11 b^* 1` | x0 at N1 → x0 − 1; z0 → 3 | 44 |
| 3 | 34 | R E→B | N3 a, N1 b | at N0: `1` → `∅` | x0 at N3 → x0 − 1; x1 at N1 → x1 + 3 | 88 |
| 4 | 21 | R B→B | N0 b | at N3: `010 a^* 11` → `01001101` | x0 at N0 → x0 + 2·y0 | 199, 261, 311, … |
| 5 | 12 | R B→B | N0 b | at N3: `010 a^* 11` → `01` | x0 at N0 → x0 + 6 | 149, 1045, 1493, … |
| 6 | 8 | R B→B | N0 b | at N1: `01001101` → `01` | x0 at N0 → x0 + 3 | 311, 1095, 1319, … |
| 7 | 3 | R B→E | F4 a, M a, N4 a | at N1: `01 b^*` → `010 a^* 0111` | x0 at F4 → 2·x0 + 1; x1 at M → ? (Δ 47..172); x2 at N4 → ? (Δ -80..26); z0 → ? (577..782) | 259653, 594061, 1356869 |
| 8 | 2 | R B→E | none | at N4: `a^* 11 b^* 01 b^*` → `b^* 010 a^* 11 b^* 010 a^* 0111` | z0 → ? (2..5); z1 → ? (10..33); z2 → 4; z3 → ? (35..36) | 1811, 11231 |
| 9 | 2 | R A→B | N3 a, N1 b | at N0: `01` → `∅` | x0 at N3 → ? (Δ -2..-1); x1 at N1 → ? (Δ 4..6) | 2304, 28674 |
| 10 | 2 | R B→E | F2 a, N4 a | at N1: `01 b^*` → `010 a^* 0111` | x0 at F2 → ? (Δ 3..6); x1 at N4 → ? (Δ 525..1047); z0 → ? (4762..5297) | 7946055, 31234063 |

**Phase level, side R.** 34 phase starts (a change of a kind not seen in the last four), 27 kinds of change between consecutive starts, top 10 cover 48%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 3 | R B→B | F4 a, M a, N6 a, N2 a |  | x0 at F4 → 2·x0 + 1; x1 at M → ? (Δ 47..172); x2 at N6 → ? (Δ -80..26); x3 at N2 → ? (Δ 87..115) | 3255638, 4746682, 6904250 |
| 2 | 2 | R B→B | N6 a, N2 a | at N6: `∅` → `b^* 010` | x0 at N6 → ? (Δ 3..15); x1 at N2 → ? (Δ -4..6); z0 → ? (2..5) | 13139, 31816 |
| 3 | 2 | R B→B | N6 a, N2 a | at F0: `b^* 010` → `01101` | x0 at N6 → ? (Δ 6..8); x1 at N2 → ? (Δ 5..27) | 19765, 118765 |
| 4 | 2 | R B→B | N6 a, N4 b | at N3: `010 a^* 11 b^*` → `∅` | x0 at N6 → ? (Δ -680..-41); x1 at N4 → ? (Δ 161..2044) | 57887, 5727144 |
| 5 | 2 | R B→B | F2 a, N6 a, N2 a |  | x0 at F2 → ? (Δ 3..6); x1 at N6 → ? (Δ 525..1047); x2 at N2 → ? (Δ 535..795) | 203850636, 313510624 |
| 6 | 1 | R B→B | N0 b | at N4: `b^* 01001101` → `01101 a^* 11 b^* 010` | x0 at N0 → x0 − 5; z0 → 4; z1 → 4 | 1528 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `6b` (block size and back symbol chosen by its probe), 1398363 macro steps, about 10^324 machine steps, ended by budget. Each token is a run of one 6-cell block. 2150 end visits (10^69 to 10^324 steps); 1631 kinds of change, top 10 cover 20%.

Blocks: `a = 000001`, `b = 101101`, `c = 101001`, `d = 101011`, `e = 011011`, `f = 010011`, `g = 010110`, `h = 110110`, `i = 100110`, `j = 001101`, `k = 011010`, `l = 110100`, `m = 110101`, `n = 000011`, `o = 101010`, `p = 010111`, `q = 010100`, `r = 101110`, `s = 011101`, `t = 010010`, `u = 111010`, `v = 100101`, `w = 001011`, `x = 100000`, `y = 010000`, `z = 000110`

Last tape: `j^1 c^1305 d^1 e^2 f^1658 g^1 h^5484 i^1020074 b^5339236 j^4645943943267 e^2 k^1371254247739109 h^2 l^17170841660785860294 m^1 b^2 c^14422760084001888504589 d^1 e^2 f^47976134399454371536391051 g^1 h^2 i^142487042970385779549402725409628 b^3 j^19611074411239700699209584909947158 e^2 k^407549332505232166634534227928192620099 h^2 l^294474299967971500056315489931756458959291 m^1 b^2 c^283553203858803843250630566428805144862823680 d^1 e^2 f^165837687952808657459999280376193121681937943224 g^1 h^2 i^53404939300568399397539131470820884145548798303666265 b^3 j^2970290250679098813239901705448132732462`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 124 | R A→B | N0 i | at N0: `∅` → `b^*` | x0 at N0 → ? (no small affine law); z0 → by x0 mod 3: x0≡1: 4/3·x0 − 4/3, x0≡2: 4/3·x0 − 8/3 | ~1e69, ~1e72, ~1e73, … |
| 2 | 71 | R A→A | N1 k, N0 h |  | x0 at N1 → 1; x1 at N0 → ? (Δ ~1e37..~1e161) | ~1e74, ~1e75, ~1e78, … |
| 3 | 65 | R B→B | N0 b | at N2: `l^*` → `∅` | x0 at N0 → x0 + 4/3·y0 | ~1e70, ~1e77, ~1e77, … |
| 4 | 54 | R A→B | none | at N0: `i^*` → `b^*` | z0 → 4/3·y0 | ~1e71, ~1e80, ~1e87, … |
| 5 | 49 | R B→E | none | at N0: `j^*` → `e^*` | z0 → 4/3·y0 − 2/3 | ~1e72, ~1e81, ~1e91, … |
| 6 | 18 | L E→D | none | at N0: `r^* c^*` → `k^* d^*` | z0 → 1; z1 → 1 | 34 |
| 7 | 15 | L E→A | N2 p | at N0: `o^* m^*` → `w^* g^* o^* w28^*` | x0 at N2 → x0 − 2; z0 → 1; z1 → 1; z2 → 1; z3 → 1 | 90 |
| 8 | 15 | L E→D | N1 u | at N0: `o^*` → `s^* t^*` | x0 at N1 → x0 − 1; z0 → 1; z1 → 1 | 30 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB1RF_1LC0LA_---0LD_1LE1RB_0RA0LB_1RE0RE` and `python3 tools/ruledraft/deepview.py 1RB1RF_1LC0LA_---0LD_1LE1RB_0RA0LB_1RE0RE`.

## Visit rules proved in Lean

`lean/VisitRules.lean` (generated by `tools/ruledraft/autoprove.py`): 7 rules, each for every value of its variables and any tape beyond its window; together they apply to 1242 of the 17050 observed consecutive visits.

- `visit_R_1` (390 visits): `0^inf (011010011010)^v8 0 1 1 0 1 0 0 1 1 0 1 0 0 1 1 0 1 0 1 1 0 1 0 (011010011010)^v6 0 1 1 0 1 0 0 1 1 0 1 0 0 1 1 0 1 0 0 1 1 0 1 0 1 1 (011011)^v4 0 1 1 0 1 1 0 1 1 0 1 1 0 1 0 (011010011010)^v2 0 1 1 0 1 0 0 1 1 0 1 0 0 1 1 0 1 0 0 1 1 0 1 0 1 1 (011011)^v0 0 1 1 0 1 1 0 1 1 0 1 1 0 1 B> 1 0^inf` → `0^inf (011010011010)^v8 0 1 1 0 1 0 0 1 1 0 1 0 0 1 1 0 1 0 1 1 0 1 0 (011010011010)^v6 0 1 1 0 1 0 0 1 1 0 1 0 0 1 1 0 1 0 0 1 1 0 1 0 1 1 (011011)^v4 0 1 1 0 1 1 0 1 1 0 1 1 0 1 0 (011010011010)^v2 0 1 1 0 1 0 0 1 1 0 1 0 0 1 1 0 1 0 1 1 (011011)^v0 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 B> 1 0^inf`
- `visit_R_2` (389 visits): `0^inf (011010011010)^v8 0 1 1 0 1 0 0 1 1 0 1 0 0 1 1 0 1 0 1 1 0 1 0 (011010011010)^v6 0 1 1 0 1 0 0 1 1 0 1 0 0 1 1 0 1 0 0 1 1 0 1 0 1 1 (011011)^v4 0 1 1 0 1 1 0 1 1 0 1 1 0 1 0 (011010011010)^v2 0 1 1 0 1 0 0 1 1 0 1 0 0 1 1 0 1 0 0 1 1 0 1 0 0 1 1 0 1 0 1 1 (011011)^v0 0 1 1 0 1 1 0 1 1 0 1 1 0 1 B> 1 0^inf` → `0^inf (011010011010)^v8 0 1 1 0 1 0 0 1 1 0 1 0 0 1 1 0 1 0 1 1 0 1 0 (011010011010)^v6 0 1 1 0 1 0 0 1 1 0 1 0 0 1 1 0 1 0 0 1 1 0 1 0 1 1 (011011)^v4 0 1 1 0 1 1 0 1 1 0 1 1 0 1 0 (011010011010)^v2 0 1 1 0 1 0 0 1 1 0 1 0 0 1 1 0 1 0 0 1 1 0 1 0 1 1 (011011)^v0 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 B> 1 0^inf`
- `visit_R_3` (390 visits): `0^inf (011010011010)^v8 0 1 1 0 1 0 0 1 1 0 1 0 0 1 1 0 1 0 1 1 0 1 0 (011010011010)^v6 0 1 1 0 1 0 0 1 1 0 1 0 0 1 1 0 1 0 0 1 1 0 1 0 1 1 (011011)^v4 0 1 1 0 1 1 0 1 1 0 1 1 0 1 0 (011010011010)^v2 0 1 1 0 1 0 0 1 1 0 1 0 0 1 1 0 1 0 0 1 1 0 1 0 1 1 (011011)^v0 0 1 1 0 1 1 0 1 1 0 1 B> 1 0^inf` → `0^inf (011010011010)^v8 0 1 1 0 1 0 0 1 1 0 1 0 0 1 1 0 1 0 1 1 0 1 0 (011010011010)^v6 0 1 1 0 1 0 0 1 1 0 1 0 0 1 1 0 1 0 0 1 1 0 1 0 1 1 (011011)^v4 0 1 1 0 1 1 0 1 1 0 1 1 0 1 0 (011010011010)^v2 0 1 1 0 1 0 0 1 1 0 1 0 1 1 (011011)^v0 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 B> 1 0^inf`
- `visit_R_4` (33 visits): `L 0 1 0 (011010)^v1+2 0 1 1 E> 1 0^inf` → `L 0 1 0 (011010)^v1+1 1 1 0 1 1 0 1 1 0 1 1 E> 1 0^inf`
- `visit_R_5` (18 visits): `L 0 1 0 (011010011010)^v3 0 1 1 0 1 0 0 1 1 0 1 0 0 1 1 0 1 0 0 1 1 0 1 0 1 1 (011011)^v1 0 1 1 0 1 1 0 1 1 E> 1 0^inf` → `L 0 1 0 (011010011010)^v3 0 1 1 0 1 0 0 1 1 0 1 0 0 1 1 0 1 0 1 1 (011011)^v1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 B> 1 0^inf`
- `visit_R_6` (14 visits): `L 0 1 0 (011010011010)^v3 0 1 1 0 1 0 0 1 1 0 1 0 0 1 1 0 1 0 0 1 1 0 1 0 0 1 1 0 1 0 1 1 (011011)^v1 0 1 1 0 1 1 0 1 1 E> 1 0^inf` → `L 0 1 0 (011010011010)^v3 0 1 1 0 1 0 0 1 1 0 1 0 0 1 1 0 1 0 0 1 1 0 1 0 1 1 (011011)^v1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 B> 1 0^inf`
- `visit_R_7` (8 visits): `L (011011)^v2 0 1 1 0 1 1 0 1 1 0 1 1 0 1 0 0 1 1 0 1 (011011)^v0 0 1 1 0 1 1 0 1 1 0 1 B> 1 0^inf` → `L (011011)^v2 0 1 1 0 1 1 0 1 1 0 1 1 0 1 (011011)^v0 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 B> 1 0^inf`
