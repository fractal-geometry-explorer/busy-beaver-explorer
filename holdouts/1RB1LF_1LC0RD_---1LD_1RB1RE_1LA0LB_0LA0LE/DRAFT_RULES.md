# Draft rule table: `1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family R15. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** One long block grows about 4/3 per round while being re-encoded (ones, 100s, 10s), with a list of counters on the left; the round rule is not yet known. Deepest run so far: no halt in 6.62·10^27,877 steps (region-memo accelerator).

**Why a rule table is or is not there yet.** At 10^9 steps the 19998 visits to the tape ends show 68 different kinds of change (21 of them first seen in the second half); the 10 most common cover only 100%. Changes stay near the ends (only 0% of visits reach the far half; median 2 words changed). The accelerated run (rleaccel_rec, setting 6b) reached about 10^76 steps; between its phase starts there are 86 kinds of change in 93 phases.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 20000 of 42714 visits (from step 313753092). **Verdict: scattered** (many kinds of change, none dominant). Kinds: 68 in 19998 consecutive same-side pairs; top 5 cover 100%, top 10 100%, kinds seen 3 or more times 100%. Cells not in repeated words: 0.1%.

Words: `a = 01`, `b = 010`

Last tape (from the left): `1 a^3 0 b^2 1 a^12 0 b^2 1 a^18 0 b^12 1 a^13 0 b^16 1 a^353 0 b^10345 011 a^5815`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 19694 | R D→D | N2 b, N0 a |  | x0 at N2 → x0 − 1; x1 at N0 → x1 + 2 | 21, 29, 37, … |
| 2 | 160 | R D→D | N6 b, N4 a, N0 a |  | x0 at N6 → x0 − 1; x1 at N4 → x1 + 3; x2 at N0 → x2 − 1 | 60147, 60155, 60163, … |
| 3 | 18 | R B→D | none | at N0: `0011` → `1 a^*` | z0 → 3 | 19 |
| 4 | 10 | R B→D | none | at N0: `1010011` → `1011 a^*` | z0 → 3 | 19 |
| 5 | 8 | R D→B | none | at N3: `0 b^* 1011 a^*` → `1 b^* 1 a^* 0011` | z0 → 2; z1 → 3 | 83 |
| 6 | 7 | R D→E | N1 b | at N0: `1` → `011 b^* 11` | x0 at N1 → x0 − 3; z0 → 2 | 39 |
| 7 | 6 | R D→B | N4 b | at N3: `011011 b^* 1 a^*` → `011 a^* 0 b^* 1010011` | x0 at N4 → x0 − 2; z0 → 6; z1 → 2 | 161 |
| 8 | 6 | R D→E | none | at N2: `011 b^* 1` → `011011 b^* 11` | z0 → 2 | 39 |
| 9 | 4 | R D→D | N4 b, N2 b, N0 a | at N2: `∅` → `a^* 0` | x0 at N4 → x0 − 1; x1 at N2 → x1 − 1; x2 at N0 → x2 − 1; z0 → 4 | 107, 60139, 80011 |
| 10 | 2 | R D→D | N0 a | at N3: `0 b^* 011` → `0010011` | x0 at N0 → x0 + 2 | 60029, 79901 |

**Phase level, side R.** 4 phase starts (a change of a kind not seen in the last four), 3 kinds of change between consecutive starts, top 10 cover 100%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1 | R D→D | N0 a | at F1: `a^* 0 b^* 1 a^* 0 b^* 1 a^* 0 b^* 011 b^* 011 a^* 0 b^* 1` → `b^* 1 a^* 0 b^* 1 a^* 0 b^* 1 a^* 0 b^* 011` | x0 at N0 → x0 − 15004; z0 → 7; z1 → 19; z2 → 4; z3 → 25; z4 → 4; z5 → 173; z6 → 9986 | 10012883 |
| 2 | 1 | R D→D | N0 a | at F1: `b^* 1 a^* 0 b^* 1 a^* 0 b^* 1 a^* 0 b^* 011` → `a^* 0 b^* 1 a^* 0 b^* 1 a^* 0 b^* 011 b^* 011 a^* 0 b^* 1` | x0 at N0 → x0 + 19972; z0 → 3; z1 → 6; z2 → 19; z3 → 4; z4 → 25; z5 → 2; z6 → 111; z7 → 7; z8 → 2 | 399536025 |
| 3 | 1 | R D→D | F3 b, F5 a, F7 b, M a, M b, N0 a | at N7: `011 b^* 011 a^* 0 b^* 1` → `1 a^* 0 b^* 1 a^* 0 b^* 011` | x0 at F3 → x0 − 4; x1 at F5 → x1 − 7; x2 at F7 → x2 − 2; x3 at M → x3 − 7; x4 at M → x4 + 10; x5 at N0 → x5 − 19972; z0 → 13; z1 → 16; z2 → 353; z3 → 13250 | 19200385 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `6b` (block size and back symbol chosen by its probe), 215941 macro steps, about 10^76 machine steps, ended by budget. Each token is a run of one 6-cell block. 4000 end visits (10^13 to 10^76 steps); 1761 kinds of change, top 10 cover 20%.

Blocks: `a = 010101`, `b = 111111`, `c = 010111`, `d = 111101`, `e = 011111`, `f = 110111`, `g = 100000`, `h = 000010`, `i = 101010`, `j = 101001`, `k = 001001`, `l = 001010`, `m = 100100`, `n = 010010`, `o = 001101`, `p = 100010`, `q = 100101`, `r = 010100`, `s = 010011`, `t = 011010`, `u = 110101`, `v = 010110`, `w = 101111`, `x = 111100`, `y = 101101`, `z = 010001`

Last tape: `l^1 j^1 k^1 l^1 i^4 m^2 i^13 n^31 t^1 i^14 n^49545774673459608007402706636150342418 t^1 i^1 j^1 l^1 q^1`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 215 | R E→E | N5 m, N3 a |  | x0 at N5 → x0 − 1; x1 at N3 → x1 + 2 | 188664512113972, 188664512114020, 188664512114068, … |
| 2 | 106 | R E→E | N5 n, N3 a |  | x0 at N5 → x0 − 1; x1 at N3 → x1 + 2 | 1067234452, 1067234500, 1067234548, … |
| 3 | 93 | R E→E | N2 m, N0 a |  | x0 at N2 → ? (Δ −~1e36..-3); x1 at N0 → ? (Δ 4..~1e36) | 294, 438, 582, … |
| 4 | 84 | R E→E | N2 n, N0 a |  | x0 at N2 → ? (Δ −~1e35..-3); x1 at N0 → ? (Δ 4..~1e35) | 246, 390, 534, … |
| 5 | 60 | R E→E | N6 n, N4 a |  | x0 at N6 → x0 − 1; x1 at N4 → x1 + 2 | 800420812, 800420860, 800420908, … |
| 6 | 54 | R E→E | N7 k, N5 a |  | x0 at N7 → x0 − 1; x1 at N5 → x1 + 2 | ~1e20, ~1e20, ~1e24, … |
| 7 | 48 | R E→E | N7 n, N5 a |  | x0 at N7 → x0 − 1; x1 at N5 → x1 + 2 | 14165815698612, ~1e16, ~1e16, … |
| 8 | 43 | R E→E | N2 k, N0 a |  | x0 at N2 → ? (Δ −~1e19..-3); x1 at N0 → ? (Δ 4..~1e19) | 342, 486, 630, … |

**Phase level, side R.** 94 phase starts, 86 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 2 | R E→E | N5 i, N4 m | at N7: `m^*` → `∅` | x0 at N5 → ? (Δ 2..24); x1 at N4 → ? (Δ 2..24) | 4038492156768, 795030701291208 |
| 2 | 2 | R E→E | none | at F0: `a^* r^* q^* a^* k^* a^* n^* a^* k^* o^* k^* a^* r^* m^* u^* a^* r^* m^*` → `h^* i^* n^* i^* m^* i^* j^* k^* j^* k^* l^* i^* m^* u^* a^* r^* m^* w32^*` | z0 → 1; z1 → 3; z2 → 1; z3 → 4; z4 → 1; z5 → 2; z6 → 1; z7 → 3; z8 → 1; z9 → 1; z10 → 1; z11 → ? (8..12); … | ~1e38, ~1e46 |
| 3 | 2 | R E→E | none | at F0: `w36^* r^* m^* q^* a^* n^* a^* k^* a^* r^* m^* u^* a^* r^* m^* q^*` → `i^* n^* i^* j^* k^* l^* i^* m^* u^* a^* r^* m^* q^* a^* n^* t^* a^*` | z0 → 2; z1 → 5; z2 → 2; z3 → 1; z4 → 3; z5 → 1; z6 → 2; z7 → 3; z8 → 1; z9 → 4; z10 → 1; z11 → ? (3..11); … | ~1e29, ~1e35 |
| 4 | 2 | R E→E | none | at F0: `i^* n^* i^* j^* k^* l^* i^* m^* u^* a^* r^* m^* q^* a^* n^* t^* a^*` → `l^* j^* l^* i^* m^* i^* n^* s^* a^* n^* r^* m^* w32^* q^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 6; z4 → 10; z5 → 5; z6 → 6; z7 → 1; z8 → 3; z9 → 1; z10 → 1; z11 → ? (~1e25..~1e32); … | ~1e53, ~1e66 |
| 5 | 2 | R E→E | none | at F0: `l^* j^* l^* i^* m^* i^* n^* s^* a^* n^* r^* m^* w32^* q^*` → `w31^* a^* r^* q^* a^* n^* s^* a^* n^* a^* k^* n^* s^* t^* a^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 6; z5 → 7; z6 → 1; z7 → 4; z8 → 4; z9 → 19; z10 → 1; z11 → ? (~1e25..~1e32); … | ~1e29, ~1e35 |
| 6 | 2 | R E→E | F1 a | at F2: `r^* q^* a^* n^* s^* a^* n^* a^* k^* n^* s^* t^* a^*` → `n^* a^* r^* q^* a^* k^* o^* k^* o^* a^* k^* n^* r^* m^* q^*` | x0 at F1 → x0 + 1; z0 → 1; z1 → 4; z2 → 1; z3 → 1; z4 → 2; z5 → 5; z6 → 1; z7 → 17; z8 → 1; z9 → 4; z10 → 9; … | ~1e53, ~1e67 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE` and `python3 tools/ruledraft/deepview.py 1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE`.

## Visit rules proved in Lean

`lean/VisitRules.lean` (generated by `tools/ruledraft/autoprove.py`): 4 rules, each for every value of its variables and any tape beyond its window; together they apply to 10021 of the 19998 observed consecutive visits.

- `visit_R_1` (9986 visits): `0^inf 1 (010)^v14 0 1 0 0 1 0 1 (01)^v12 0 1 0 1 0 (010)^v10 0 1 0 0 1 0 1 (01)^v8 0 1 0 1 0 (010)^v6 0 1 0 0 1 0 1 (01)^v4 0 1 0 1 0 (010)^v2 0 1 0 0 1 0 0 1 1 (01)^v0 0 1 0 D> 1 0^inf` → `0^inf 1 (010)^v14 0 1 0 0 1 0 1 (01)^v12 0 1 0 1 0 (010)^v10 0 1 0 0 1 0 1 (01)^v8 0 1 0 1 0 (010)^v6 0 1 0 0 1 0 1 (01)^v4 0 1 0 1 0 (010)^v2 0 1 0 0 1 1 (01)^v0 0 1 0 1 0 1 0 D> 1 0^inf`
- `visit_R_2` (18 visits): `L (01)^v1+2 0 0 1 B> 1 0^inf` → `L (01)^v1+2 1 0 1 0 1 0 D> 1 0^inf`
- `visit_R_3` (10 visits): `L (010)^v1+2 1 0 1 0 0 1 B> 1 0^inf` → `L (010)^v1+2 1 0 1 1 0 1 0 1 0 D> 1 0^inf`
- `visit_R_4` (7 visits): `L 0 (010)^2*v1+4 D> 1 0^inf` → `L 0 (010)^2*v1+1 0 1 1 0 1 0 0 1 0 1 E> 1 0^inf`
