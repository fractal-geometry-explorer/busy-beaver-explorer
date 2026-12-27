# Draft rule table: `1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F11. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** Bouncer over a tape of 10/01 domains separated by small defects (000, 0000, a lone 1); the domains and defects change irregularly from sweep to sweep, with no stable block structure in 10^8 steps. No regime proved. Accelerated run: no halt in 7.67e11 steps.

**Why a rule table is or is not there yet.** At 10^9 steps the 19998 visits to the tape ends show 4856 different kinds of change (2381 of them first seen in the second half); the 10 most common cover only 54%. A visit often changes the tape far from the end the head came from (26% of visits change a word in the far half; median 4 words changed, 90th percentile 221): the interior is rewritten all the time, as in a gas of moving defects, not only at the ends. The number of words on the tape keeps growing (9 → 259 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (rleaccel_rec, setting 4b) reached about 10^7 steps; between its phase starts there are 10 kinds of change in 10 phases.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 20000 of 20024 visits (from step 1407). **Verdict: open-ended** (new kinds of change keep appearing). Kinds: 4856 in 19998 consecutive same-side pairs; top 5 cover 37%, top 10 54%, kinds seen 3 or more times 76%. Cells not in repeated words: 0.4%.

Words: `a = 01`, `b = 01010101010`, `c = 0`, `d = 10101010101`, `e = 101010101`

Last tape (from the left): `01 e^2 a^6 1 a^2 1 a^15 1 a^14 1 a^8 1 a^15 1 a^9 1 a^9 c^2 1 a^8 1 a^16 c^2 1 a^43 1 a^12 1 a^6 1 a^16 1 a^8 1 a^7 c^2 1 a^25 1 a^44 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1830 | L D→C | none | at N0: `c^*` → `11 a^*` | z0 → 2 | 21 |
| 2 | 1726 | R F→F | N3 a, N0 a | at N2: `c^*` → `∅` | x0 at N3 → x0 − 1; x1 at N0 → x1 + 4 | 226, 298, 370, … |
| 3 | 1549 | L C→E | N0 a, N1 c | at N0: `∅` → `1 c^* 1` | x0 at N0 → x0 − 1; x1 at N1 → x1 − 2; z0 → 2 | 18, 30, 42, … |
| 4 | 1131 | L C→C | none | at N0: `a^* c^*` → `11 a^*` | z0 → y0 | 38, 50, 62, … |
| 5 | 1130 | L C→C | N1 a, N2 c | at N0: `11` → `∅` | x0 at N1 → x0 + 3; x1 at N2 → x1 − 2 | 32, 44, 56, … |
| 6 | 963 | L E→E | N3 a | at N4: `c^*` → `∅` | x0 at N3 → x0 + 2 | 36, 48, 60, … |
| 7 | 601 | L C→D | none | at N0: `11 a^* c^*` → `c^* 1 a^*` | z0 → 5; z1 → y0 | 36, 48, 60, … |
| 8 | 601 | L E→C | none | at N0: `1 c^* 1 a^* 1 a^* c^*` → `11 a^* c^* 1 a^*` | z0 → y1 + 1; z1 → 4; z2 → y2 + 1 | 112, 136, 160, … |
| 9 | 600 | L E→C | N3 a, N4 c | at N0: `1 c^* 1` → `11` | x0 at N3 → x0 + 3; x1 at N4 → x1 − 2 | 44, 56, 68, … |
| 10 | 578 | L E→E | N6 a | at N2: `1 a^* c^* 1` → `e^*` | x0 at N6 → x0 − 4; z0 → 2 | 36 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `4b` (block size and back symbol chosen by its probe), 1097589 macro steps, about 10^7 machine steps, ended by budget. Each token is a run of one 4-cell block. 2486 end visits (10^6 to 10^7 steps); 1135 kinds of change, top 10 cover 35%.

Blocks: `a = 0101`, `b = 0100`, `c = 1010`, `d = 0001`, `e = 0010`, `f = 1000`, `g = 0000`, `h = 1101`, `i = 1001`, `j = 1011`, `k = 0110`, `l = 1110`, `m = 0111`, `n = 0011`, `o = 1100`

Last tape: `d^1 a^1 e^1 c^4 a^1 k^1 c^7 a^4 b^1 c^1 d^1 a^4 e^1 c^7 a^1 g^1 c^7 i^1 a^2 b^1 e^1 c^8 a^9 g^1 c^22 i^1 a^5 b^1 e^1 c^1 f^1 a^6 g^1 c^10 i^1 a^3 b^1 e^1 c^2 f^1 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 359 | R A→A | N3 c, N1 a | at N2: `i^*` → `j^*` | x0 at N3 → x0 − 1; x1 at N1 → x1 + 2; z0 → 1 | 8002, 8074, 8146, … |
| 2 | 120 | R A→A | N5 a | at N4: `e^* c^* j^*` → `c^* h^*` | x0 at N5 → x0 − 1; z0 → y1 + 3; z1 → 1 | 9492, 9744, 9996, … |
| 3 | 62 | L C→C | N0 c, N2 a | at N1: `f^*` → `h^*` | x0 at N0 → x0 + 2; x1 at N2 → x1 − 1; z0 → 1 | 60, 84, 108, … |
| 4 | 60 | L D→E | none | at N0: `a^* b^*` → `e^* j^* a^*` | z0 → 1; z1 → 1; z2 → y0 | 58, 70, 82, … |
| 5 | 51 | L E→C | none | at N0: `e^* c^* f^*` → `c^*` | z0 → y1 + 2 | 30, 42, 54, … |
| 6 | 50 | L C→D | none | at N0: `c^* d^*` → `a^* k^* c^* j^*` | z0 → 1; z1 → 1; z2 → y0 − 1; z3 → 1 | 84, 108, 132, … |
| 7 | 46 | L E→D | N2 a | at N0: `e^* c^*` → `g^* c^* h^*` | x0 at N2 → x0 − 1; z0 → 1; z1 → y1; z2 → 1 | 34, 46, 58, … |
| 8 | 41 | L C→D | none | at N0: `d^* a^* c^* d^*` → `a^* k^* c^* j^*` | z0 → y1 + 2; z1 → 1; z2 → y2 − 1; z3 → 1 | 182, 206, 230, … |

**Phase level, side L.** 11 phase starts, 10 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1 | L E→C | none | at N0: `e^* c^* f^* a^* g^* c^* i^* a^* e^* c^* a^* b^* c^* i^* a^* b^* e^* c^* a^* b^* c^* i^* a^* e^* c^* a^* g^* c^* i^* a^* b^* e^* c^* a^* b^* c^* i^* a^* c^* i^* a^* b^* e^* c^* a^* g^* c^* h^* a^* g^* c^* d^* a^* b^* e^* c^* f^* a^* b^* c^* i^* a^* c^* d^* a^* e^* c^* f^* a^* b^* c^* i^*` → `c^* i^* a^* b^* e^* c^* f^* a^* g^* c^* h^* a^* k^* c^* f^* a^* b^* c^* d^* a^* e^* c^* f^* a^* b^* c^* d^* a^* b^* e^* c^* f^* a^* b^* c^* i^* a^* b^* e^* c^* a^* b^* c^* i^* a^* b^* e^* c^* f^* a^* k^* c^* f^* a^* g^* c^* d^* a^* b^* e^* c^* a^* b^* c^* i^* a^* e^* c^* a^* g^* c^* i^* a^* b^* e^* c^* a^* b^* c^* d^* a^* b^* e^* c^* f^* a^* g^* c^* d^* a^* e^* c^* f^* a^* g^* c^* i^* a^* b^* e^* c^* j^*` | z0 → 3; z1 → 1; z2 → 6; z3 → 1; z4 → 1; z5 → 4; z6 → 1; z7 → 14; z8 → 1; z9 → 13; z10 → 1; z11 → 6; … | 4909046 |
| 2 | 1 | L C→C | N7 a | at M: `g^* c^* h^* a^* k^* c^* f^* a^* b^* c^* d^* a^* e^* c^* f^* a^* b^* c^* d^* a^* b^* e^* c^* f^* a^* b^* c^* i^* a^* b^* e^* c^* a^* b^* c^* i^* a^* b^* e^* c^* f^* a^* k^* c^* f^* a^* g^* c^* d^* a^* b^* e^* c^* a^* b^* c^* i^* a^* e^* c^* a^* g^* c^* i^* a^* b^* e^* c^* a^* b^* c^* d^* a^* b^* e^* c^* f^* a^* g^* c^* d^* a^* e^* c^* f^* a^* g^* c^* i^* a^* b^* e^* c^* j^*` → `b^* c^* d^* a^* b^* e^* c^* j^* a^* c^* d^* a^* c^* d^* a^* c^* d^* a^* b^* e^* c^* f^* a^* b^* c^* d^* a^* b^* e^* c^* f^* a^* k^* c^* a^* b^* c^* i^* a^* b^* e^* c^* f^* a^* k^* c^* f^* a^* g^* c^* d^* a^* b^* e^* c^* a^* b^* c^* i^* a^* e^* c^* a^* g^* c^* i^* a^* b^* e^* c^* a^* b^* c^* d^* a^* b^* e^* c^* f^* a^* g^* c^* d^* a^* b^* e^* c^* j^* a^* b^* e^* c^* j^* a^* c^* d^*` | x0 at N7 → x0 − 11; z0 → 1; z1 → 5; z2 → 1; z3 → 13; z4 → 1; z5 → 1; z6 → 14; z7 → 1; z8 → 4; z9 → 17; z10 → 1; … | 2395310 |
| 3 | 1 | L C→C | many F c, many M a, many M c, many N a, many N c | at F0: `d^*` → `i^*` | z0 → 1 | 87202 |
| 4 | 1 | L C→E | F1 c | at N0: `c^* i^* a^* b^* e^* c^* f^* a^* b^* c^* d^* a^* b^* e^* c^* j^* a^* c^* d^* a^* c^* d^* a^* c^* d^* a^* b^* e^* c^* f^* a^* b^* c^* d^* a^* b^* e^* c^* f^* a^* k^* c^* a^* b^* c^* i^* a^* b^* e^* c^* f^* a^* k^* c^* f^* a^* g^* c^* d^* a^* b^* e^* c^* a^* b^* c^* i^* a^* e^* c^* a^* g^* c^* i^* a^* b^* e^* c^* a^* b^* c^* d^* a^* b^* e^* c^* f^* a^* g^* c^* d^* a^* b^* e^* c^* j^* a^* b^* e^* c^* j^* a^*` → `e^* c^* j^* a^* b^* e^* c^* a^* b^* c^* i^* a^* b^* e^* c^* a^* g^* c^* i^* a^* c^* i^* a^* e^* c^* f^* a^* k^* c^* a^* b^* c^* i^* a^* e^* c^* a^* k^* c^* f^* a^* k^* c^* a^* g^* c^* d^* a^* e^* c^* a^* b^* c^* h^* a^* k^* c^* j^* a^* e^* c^* a^* b^* c^* i^* a^* e^* c^* j^* a^* b^* e^* c^* f^* a^* g^* c^* d^* a^* e^* c^* f^* a^* b^* c^* d^* a^* b^* e^* c^* a^* b^* c^* i^* a^* e^* c^* a^* b^* c^* d^* a^* b^* e^* c^* f^* a^* b^*` | x0 at F1 → x0 + 142; z0 → 1; z1 → 4; z2 → 1; z3 → 2; z4 → 1; z5 → 1; z6 → 4; z7 → 7; z8 → 1; z9 → 2; z10 → 1; … | 10475182 |
| 5 | 1 | L E→E | N1 c, N3 a, M c, M a, M c, M a | at M: `g^* c^* i^* a^* c^* i^* a^* e^* c^* f^* a^* k^* c^* a^* b^* c^* i^* a^* e^* c^* a^* k^* c^* f^* a^* k^* c^* a^* g^* c^* d^* a^* e^* c^* a^* b^* c^* h^* a^* k^* c^* j^* a^* e^* c^* a^* b^* c^* i^* a^* e^* c^* j^* a^* b^* e^* c^* f^* a^* g^* c^* d^* a^* e^* c^* f^* a^* b^* c^* d^* a^* b^* e^* c^* a^* b^* c^* i^* a^* e^* c^* a^* b^* c^* d^* a^* b^* e^* c^* f^* a^* b^* c^* i^*` → `k^* c^* f^* g^* c^* d^* a^* c^* h^* a^* g^* c^* d^* b^* e^* c^* f^* a^* b^* c^* d^* a^* e^* c^* j^* a^* e^* c^* f^* a^* k^* c^* f^* a^* g^* c^* d^* a^* c^* h^* a^* k^* c^* f^* a^* g^* c^* d^* a^* b^* e^* c^* a^* b^* c^* i^* a^* e^* c^* a^* g^* c^* i^* a^* b^* e^* c^* a^* b^* c^* d^* a^* b^* e^* c^* f^* a^* g^* c^* d^* a^* b^* e^* c^* a^* b^* c^* d^* a^* c^* d^*` | x0 at N1 → x0 + 2; x1 at N3 → x1 + 1; x2 at M → x2 − 1; x3 at M → x3 + 1; x4 at M → x4 − 1; x5 at M → x5 + 10; z0 → 1; z1 → 6; z2 → 1; z3 → 1; z4 → 15; z5 → 1; … | 79182 |
| 6 | 1 | L E→C | none | at N0: `e^* c^* j^* a^* b^* e^* c^* a^* b^* c^* i^* a^* b^* e^* c^* a^* k^* c^* f^* g^* c^* d^* a^* c^* h^* a^* g^* c^* d^* b^* e^* c^* f^* a^* b^* c^* d^* a^* e^* c^* j^* a^* e^* c^* f^* a^* k^* c^* f^* a^* g^* c^* d^* a^* c^* h^* a^* k^* c^* f^* a^* g^* c^* d^* a^* b^* e^* c^* a^* b^* c^* i^* a^* e^* c^* a^* g^* c^* i^* a^* b^* e^* c^* a^* b^* c^* d^* a^* b^* e^* c^* f^* a^* g^* c^* d^* a^* b^* e^* c^* a^* b^* c^* d^* a^* c^* d^*` → `c^* i^* a^* b^* e^* c^* f^* a^* b^* c^* d^* a^* b^* e^* c^* a^* b^* c^* i^* a^* e^* c^* a^* g^* c^* i^* a^* c^* i^* a^* c^* d^* a^* b^* e^* c^* f^* a^* g^* c^* i^* a^* e^* c^* f^* a^* b^* c^* i^* a^* e^* c^* j^* a^* b^* e^* c^* f^* a^* b^* c^* d^* a^* e^* c^* a^* b^* c^* h^* a^* k^* c^* j^* a^* e^* c^* a^* b^* c^* i^* a^* e^* c^* j^* a^* b^* e^* c^* f^* a^* g^* c^* d^* a^* e^* c^* f^* a^* b^* c^* d^* a^* b^* e^* c^* a^* b^* c^* i^* a^* e^* c^* a^* b^* c^* d^* a^* c^* d^* a^* c^* i^*` | z0 → 3; z1 → 1; z2 → 6; z3 → 1; z4 → 1; z5 → 4; z6 → 1; z7 → 3; z8 → 1; z9 → 8; z10 → 1; z11 → 8; … | 8598344 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA` and `python3 tools/ruledraft/deepview.py 1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA`.

## Visit rules proved in Lean

`lean/VisitRules.lean` (generated by `tools/ruledraft/autoprove.py`): 5 rules, each for every value of its variables and any tape beyond its window; together they apply to 2684 of the 19998 observed consecutive visits.

- `visit_L_1` (1457 visits): `0^inf C> 0 1 0 1 0 1 (0101)^v0 0 0 0 0 (00)^v1 1 R` → `0^inf E> 1 0 0 1 0 1 0 1 (0101)^v0 0 0 (00)^v1 1 R`
- `visit_L_2` (84 visits): `0^inf C> 0 1 0 1 0 1 0 1 0 1 (0101)^v0 0 0 0 0 (00)^v1 1 0 1 0 1 0 1 0 1 1 0 1 0 1 0 1 0 1 (101010101101010101)^v2 R` → `0^inf E> 1 0 0 1 0 1 0 1 0 1 0 1 (0101)^v0 0 0 (00)^v1 1 0 1 0 1 0 1 0 1 1 0 1 0 1 0 1 0 1 (101010101101010101)^v2 R`
- `visit_L_3` (8 visits): `0^inf C> 0 1 0 1 0 1 (0101)^v0 0 0 0 0 (00)^v1 1 0 1 0 1 0 1 0 1 1 0 1 0 1 0 1 0 1 (101010101101010101)^v2 R` → `0^inf E> 1 0 0 1 0 1 0 1 (0101)^v0 0 0 (00)^v1 1 0 1 0 1 0 1 0 1 1 0 1 0 1 0 1 0 1 (101010101101010101)^v2 R`
- `visit_L_4` (1130 visits): `0^inf C> 1 1 0 1 0 1 0 1 (0101)^v1 0 0 0 0 (00)^v2 1 R` → `0^inf C> 0 1 0 1 0 1 0 1 0 1 0 1 (0101)^v1 0 0 (00)^v2 1 R`
- `visit_L_5` (5 visits): `0^inf D> (0)^3*v0+8 1 R` → `0^inf C> 1 1 0 1 0 1 (0)^3*v0+3 1 R`
