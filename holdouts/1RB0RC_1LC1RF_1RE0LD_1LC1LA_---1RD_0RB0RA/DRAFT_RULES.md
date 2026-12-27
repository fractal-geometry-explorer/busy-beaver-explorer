# Draft rule table: `1RB0RC_1LC1RF_1RE0LD_1LC1LA_---1RD_0RB0RA`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family R15. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** One big block that alternates between (010)^Y and (10)^X: turning d's into a's doubles it, turning a's back into d's takes two thirds of it, so Y grows by about 4/3 per cycle (a Collatz-like 4/3 map), with the remainders kept in a small counter at the right end. Deepest run so far: no halt in 8.10·10^26,604 steps (region-memo accelerator).

**Why a rule table is or is not there yet.** At 10^9 steps the 19998 visits to the tape ends show 57 different kinds of change (32 of them first seen in the second half); the 10 most common cover only 100%. Changes stay near the ends (only 1% of visits reach the far half; median 2 words changed). The accelerated run (rleaccel_rec, setting 6b) reached about 10^67 steps; between its phase starts there are 97 kinds of change in 100 phases.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 20000 of 43078 visits (from step 289878247). **Verdict: open-ended** (new kinds of change keep appearing). Kinds: 57 in 19998 consecutive same-side pairs; top 5 cover 99%, top 10 100%, kinds seen 3 or more times 100%. Cells not in repeated words: 0.0%.

Words: `a = 010`, `b = 10`

Last tape (from the left): `b^8673 110 a^8617 b^308 a^24 b^14 a^8 110 a^3 b^6 1`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 19327 | L D→D | N0 b, N2 a |  | x0 at N0 → x0 + 2; x1 at N2 → x1 − 1 | 21, 29, 37, … |
| 2 | 216 | L C→D | none | at N0: `1100` → `b^* 1` | z0 → 3 | 19 |
| 3 | 102 | L D→C | N4 b | at N0: `b^* 1 b^* a^*` → `1100 b^* 0101` | x0 at N4 → x0 + 1; z0 → 5 | 83 |
| 4 | 101 | L D→C | N3 a | at N0: `b^* a^* 110110` → `1100 b^* a^* b^* 110` | x0 at N3 → x0 − 2; z0 → 3; z1 → 2; z2 → 5 | 161 |
| 5 | 98 | L D→D | N0 b, N6 a, N7 b, F6 a | at N1: `1 b^* 0101 b^* 110` → `a^* 110110` | x0 at N0 → x0 + 2; x1 at N6 → 2/3·x2 + 12741; x2 at N7 → x2 + 3; x3 at F6 → x3 − 1; z0 → 2 | 497141, 497259, 497349, … |
| 6 | 23 | L D→A | N1 a | at N0: `b^*` → `1 b^* 010110` | x0 at N1 → x0 − 2; z0 → 2 | 39 |
| 7 | 23 | L D→A | none | at N0: `b^* a^* 110` → `1 b^* 010110110` | z0 → 2 | 39 |
| 8 | 21 | L A→D | N3 a, N4 b, N6 a | at N0: `1 b^* 010110` → `b^* a^* 110` | x0 at N3 → x0 − 1; x1 at N4 → x1 + 3; x2 at N6 → x2 − 1; z0 → 2; z1 → 2 | 373072, 373096, 373120, … |
| 9 | 20 | L A→D | N3 a, N4 b, N6 a | at N0: `1 b^* 010110110` → `b^*` | x0 at N3 → x0 + 3; x1 at N4 → x1 + 3; x2 at N6 → x2 − 1; z0 → 2 | 373074, 373098, 373122, … |
| 10 | 12 | L D→D | N0 b, N2 b, N4 a |  | x0 at N0 → x0 − 1; x1 at N2 → x1 + 3; x2 at N4 → x2 − 1 | 115, 123, 80523, … |

**Phase level, side L.** 4 phase starts (a change of a kind not seen in the last four), 3 kinds of change between consecutive starts, top 10 cover 100%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1 | L D→D | N0 b, F1 b | at N1: `a^* b^* 110 a^* b^* a^* 1100` → `110 a^* b^* a^* b^* 0` | x0 at N0 → x0 + 3; x1 at F1 → x1 − 1; z0 → 9563; z1 → 154; z2 → 12; z3 → 7 | 15683818 |
| 2 | 1 | L D→D | N0 b, N7 b | at N1: `110 a^* b^* a^* b^* 0` → `a^* b^* 110 a^* b^* a^*` | x0 at N0 → x0 + 19125; x1 at N7 → x1 − 2; z0 → 102; z1 → 6; z2 → 9; z3 → 8; z4 → 4 | 366286618 |
| 3 | 1 | L D→D | N0 b, N6 a, N7 b | at N1: `a^* b^* 110 a^* b^*` → `110 a^* b^* a^* b^* a^* 110` | x0 at N0 → x0 − 19125; x1 at N6 → x1 − 1; x2 at N7 → x2 + 4; z0 → 12951; z1 → 308; z2 → 24; z3 → 14; z4 → 8 | 56176799 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `6b` (block size and back symbol chosen by its probe), 187800 macro steps, about 10^67 machine steps, ended by budget. Each token is a run of one 6-cell block. 4000 end visits (10^9 to 10^67 steps); 1746 kinds of change, top 10 cover 24%.

Blocks: `a = 100100`, `b = 101101`, `c = 100101`, `d = 010101`, `e = 001001`, `f = 011001`, `g = 001010`, `h = 101010`, `i = 100000`, `j = 011010`, `k = 101001`, `l = 010010`, `m = 101011`, `n = 010100`, `o = 000110`, `p = 111111`, `q = 111110`, `r = 110101`, `s = 010111`, `t = 101000`, `u = 001111`, `v = 111101`, `w = 011111`, `x = 101100`, `y = 110010`, `z = 010110`

Last tape: `k^1 n^1 c^1 d^1 z^1 l^2013540587138881821317649632114963 d^3 z^1 l^14 h^4 k^1 e^5 g^1 h^6 a^2 h^1 i^1`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 120 | L A→A | N4 h, N6 l |  | x0 at N4 → x0 + 2; x1 at N6 → x1 − 1 | 24308736, 24308784, 24308832, … |
| 2 | 109 | L A→A | N0 h, N2 l |  | x0 at N0 → ? (Δ 4..~1e31); x1 at N2 → ? (Δ −~1e30..-3) | 246, 390, 534, … |
| 3 | 108 | L A→A | N0 h, N2 e |  | x0 at N0 → ? (Δ 4..~1e32); x1 at N2 → ? (Δ −~1e32..-3) | 294, 438, 582, … |
| 4 | 103 | L C→A | none | at N0: `k^* n^* c^*` → `h^* r^* n^* b^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 1 | 120 |
| 5 | 97 | L A→A | N5 h, N7 a |  | x0 at N5 → x0 + 2; x1 at N7 → x1 − 1 | 102453200, 102453248, 102453296, … |
| 6 | 97 | L D→C | none | at N0: `l^* h^* c^* h^* y^* l^* h^* y^*` → `k^* n^* c^* d^* z^* l^* d^* z^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 1; z5 → y3 + y5 − 1; z6 → y6 + 1; z7 → 1 | 161906388, 161906596, 161906776, … |
| 7 | 92 | L A→A | N4 h, N6 e |  | x0 at N4 → x0 + 2; x1 at N6 → x1 − 1 | 4315840, 4315888, 4315936, … |
| 8 | 86 | L A→A | N3 h, N5 l |  | x0 at N3 → x0 + 2; x1 at N5 → x1 − 1 | 3234639124, 3234639172, 3234639220, … |

**Phase level, side L.** 101 phase starts, 97 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 2 | L A→A | N4 e, N5 d | at N7: `e^*` → `∅` | x0 at N4 → ? (Δ 10..26); x1 at N5 → ? (Δ 10..26) | 28819620, ~1e35 |
| 2 | 2 | L C→A | none | at N0: `k^* d^* l^* r^* d^* f^* e^* d^* f^* e^*` → `h^* k^* w26^* f^* e^* d^* f^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → ? (3690325..~1e20); z5 → ? (13..17); z6 → 1 | 2878455636, ~1e23 |
| 3 | 2 | L C→D | none | at N0: `k^* n^* c^* d^* z^* l^* d^* z^* l^*` → `l^* h^* c^* h^* y^* l^* h^* y^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 2; z4 → 1; z5 → ? (~1e16..~1e24); z6 → ? (30..84); z7 → 1 | ~1e20, ~1e28 |
| 4 | 1 | L A→A | none | at N0: `k^* w26^* e^* g^* h^* m^* e^* d^* n^* a^* c^* d^* l^* z^* l^* d^*` → `h^* k^* w26^* f^* e^* d^* f^* e^* d^* n^* a^* c^* d^* l^* d^* w30^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 36935; z5 → 4; z6 → 1; z7 → 5; z8 → 4; z9 → 1; z10 → 3; z11 → 1; … | 12347749636 |
| 5 | 1 | L A→C | none | at N0: `h^* k^* w26^* f^* e^* d^* f^* d^* n^* a^* c^* d^* l^* d^*` → `a^* x^* a^* c^* e^* l^* d^* z^* l^* d^* n^* c^* d^* e^*` | z0 → 1; z1 → 1; z2 → 49282; z3 → 1; z4 → 4; z5 → 9; z6 → 4; z7 → 1; z8 → 5; z9 → 8; z10 → 1; z11 → 1; … | 21914326426 |
| 6 | 1 | L C→A | none | at N0: `a^* x^* a^* c^* e^* l^* d^* z^* l^* d^* n^* c^* d^* e^* w30^*` → `k^* e^* g^* l^* h^* k^* e^* g^* h^* m^* e^* d^* n^* a^* c^* d^* l^* d^* n^*` | z0 → 1; z1 → 65717; z2 → 1; z3 → 1; z4 → 18; z5 → 1; z6 → 15; z7 → 1; z8 → 4; z9 → 1; z10 → 5; z11 → 2; … | 39076722946 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0RC_1LC1RF_1RE0LD_1LC1LA_---1RD_0RB0RA` and `python3 tools/ruledraft/deepview.py 1RB0RC_1LC1RF_1RE0LD_1LC1LA_---1RD_0RB0RA`.

## Visit rules proved in Lean

`lean/VisitRules.lean` (generated by `tools/ruledraft/autoprove.py`): 4 rules, each for every value of its variables and any tape beyond its window; together they apply to 19545 of the 19998 observed consecutive visits.

- `visit_L_1` (9563 visits): `0^inf D> (10)^v0+2 1 1 0 (010)^v2+2 (10)^v3+2 (010)^v4+2 (10)^v5+2 0 (10)^v7+2 1 0^inf` → `0^inf D> (10)^v0+4 1 1 0 (010)^v2+1 (10)^v3+2 (010)^v4+2 (10)^v5+2 0 (10)^v7+2 1 0^inf`
- `visit_L_2` (5431 visits): `0^inf D> (10)^v0+2 1 1 0 (010)^v2+2 (10)^v3+2 (010)^v4+2 (10)^v5+2 (010)^v6+2 1 0^inf` → `0^inf D> (10)^v0+4 1 1 0 (010)^v2+1 (10)^v3+2 (010)^v4+2 (10)^v5+2 (010)^v6+2 1 0^inf`
- `visit_L_3` (4335 visits): `0^inf D> (10)^v0+2 1 1 0 (010)^v2+2 (10)^v3+2 (010)^v4+2 (10)^v5+2 (010)^v6+2 1 1 0 (010)^v8+2 (10)^v9+2 1 0^inf` → `0^inf D> (10)^v0+4 1 1 0 (010)^v2+1 (10)^v3+2 (010)^v4+2 (10)^v5+2 (010)^v6+2 1 1 0 (010)^v8+2 (10)^v9+2 1 0^inf`
- `visit_L_4` (216 visits): `0^inf C> 1 1 0 0 (10)^v1+2 R` → `0^inf D> 1 0 1 0 1 0 1 (10)^v1+2 R`
