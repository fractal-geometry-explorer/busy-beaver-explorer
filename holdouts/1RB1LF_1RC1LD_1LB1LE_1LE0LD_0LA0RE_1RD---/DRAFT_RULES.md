# Draft rule table: `1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family R15. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** Each round pushes a new run of 10010s about 6 or 4/3 times the previous top onto a stack that is otherwise frozen; the exact map is not yet known. Deepest run so far: no halt in 10^86 steps (proved in Lean, checked accelerated simulator).

**Why a rule table is or is not there yet.** At 10^9 steps the visits to the tape ends follow 49 kinds of change, and the 10 most common cover 100% of them, so the run inside a phase is a short rule table (below). Changes stay near the ends (only 0% of visits reach the far half; median 3 words changed). The accelerated run (rleaccel_rec, setting 5b) reached about 10^9 steps; between its phase starts there are 15 kinds of change in 15 phases.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 20000 of 35430 visits (from step 186840285). **Verdict: mostly** (a short table covers most of the run, with rare exceptions). Kinds: 49 in 19998 consecutive same-side pairs; top 5 cover 96%, top 10 100%, kinds seen 3 or more times 100%. Cells not in repeated words: 0.1%.

Words: `a = 01011`, `b = 10000`, `c = 0`, `d = 1`

Last tape (from the left): `d^2 0 d^2 a^2779 10 d^2 a^2780 b^1766 1 c^3 b^760 1 c^3 b^566 1 c^3 b^96 1 c^3 b^49 1 c^3 b^26 1 c^3 b^12 1 c^3 b^4 1 c^3 b^9 1 c^3 10 d^3 c^4 b^2 1 c^3 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 4998 | L F→E | none | at N0: `01` → `d^* 0 d^*` | z0 → 2; z1 → 2 | 17 |
| 2 | 4998 | L D→E | N0 c | at N0: `∅` → `d^* 0 d^*` | x0 at N0 → x0 − 3; z0 → 2; z1 → 2 | 14 |
| 3 | 4996 | L E→F | N6 a | at N0: `d^* 0 d^* c^* 10 d^*` → `01` | x0 at N6 → x0 + 2 | 18 |
| 4 | 3532 | L E→D | N3 a, N6 a, N7 b | at N0: `d^* 0` → `c^* 10` | x0 at N3 → x0 − 1; x1 at N6 → x1 + 1; x2 at N7 → x2 − 1; z0 → 6 | 438, 538, 638, … |
| 5 | 729 | L E→D | N3 a, M a, M b | at N0: `d^* 0` → `c^* 10` | x0 at N3 → x0 − 1; x1 at M → x1 + 1; x2 at M → x2 − 1; z0 → 6 | 227882, 227982, 228082, … |
| 6 | 702 | L E→D | N4 b | at N0: `d^* 0` → `c^* 10` | x0 at N4 → x0 − 1; z0 → 6 | 81194, 81294, 81394, … |
| 7 | 1 | L E→D | none | at N0: `d^* 0 d^* a^* b^*` → `c^* 10 d^* a^* 1 c^*` | z0 → 6; z1 → 2; z2 → 3027; z3 → 4 | 151394 |
| 8 | 1 | L E→D | none | at N0: `d^* 0 d^* a^* 1 c^*` → `c^* 10 d^* a^*` | z0 → 6; z1 → 2; z2 → 3029 | 151494 |
| 9 | 1 | L E→D | N7 b | at N0: `d^* 0 d^* a^* 10` → `c^* 10 d^* a^* 10 d^* 010` | x0 at N7 → x0 − 1; z0 → 6; z1 → 2; z2 → 3030; z3 → 2 | 151638 |
| 10 | 1 | L E→D | none | at N0: `d^* 0 d^* a^* 10 d^* 010 d^* c^*` → `c^* 10 d^* a^* 10 d^* a^*` | z0 → 6; z1 → 2; z2 → 3031; z3 → 2; z4 → 2 | 151738 |

**Phase level, side L.** 39 phase starts (a change of a kind not seen in the last four), 14 kinds of change between consecutive starts, top 10 cover 90%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 6 | L D→D | N3 a, M d, M b | at M: `∅` → `010 d^*` | x0 at N3 → x0 + 1; x1 at M → x1 − 1; x2 at M → x2 − 1; z0 → 3 | 227731, 284375, 294019, … |
| 2 | 6 | L D→D | N3 a | at M: `010 d^* c^*` → `a^*` | x0 at N3 → x0 + 1; z0 → 2 | 227831, 284475, 294119, … |
| 3 | 6 | L D→D | N3 a, M a | at M: `b^*` → `1 c^*` | x0 at N3 → x0 + y0 − 1; x1 at M → x1 + y0 − 1; z0 → 4 | 303051, 2418056, 6606886, … |
| 4 | 6 | L D→D | N3 a, M a | at M: `1 c^*` → `∅` | x0 at N3 → x0 + 1; x1 at M → x1 + 1 | 284231, 293875, 298819, … |
| 5 | 5 | L D→D | N3 a, M a, M b |  | x0 at N3 → x0 + 1; x1 at M → x1 + 1; x2 at M → x2 − 1 | 227931, 284575, 294219, … |
| 6 | 1 | L D→D | N3 a | at N4: `1 c^*` → `∅` | x0 at N3 → x0 + 2 | 151543 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `5b` (block size and back symbol chosen by its probe), 117910 macro steps, about 10^9 machine steps, ended by budget. Each token is a run of one 5-cell block. 4000 end visits (10^7 to 10^9 steps); 95 kinds of change, top 10 cover 96%.

Blocks: `a = 10000`, `b = 01011`, `c = 10110`, `d = 10111`, `e = 01101`, `f = 01110`, `g = 11010`, `h = 11101`, `i = 10101`, `j = 11000`, `k = 01000`, `l = 10001`, `m = 00001`, `n = 00010`, `o = 00101`, `p = 10100`, `q = 11011`, `r = 11100`, `s = 00100`, `t = 00000`, `u = 01010`, `v = 01001`, `w = 10010`, `x = 10011`

Last tape: `i^5659 q^1 b^4546 c^760 d^1 e^354 f^1 n^212 s^97 k^50 a^26 l^1 m^12 n^5 s^10 b^1 a^3 l^1 f^1 o^1 a^1`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1118 | L A→F | N2 i | at N0: `k^* o^*` → `∅` | x0 at N2 → x0 + 2 | 30 |
| 2 | 757 | L D→D | N1 g, N3 i, N5 k |  | x0 at N1 → x0 + 1; x1 at N3 → x1 + 1; x2 at N5 → x2 − 1 | 151787, 151887, 151987, … |
| 3 | 757 | L F→A | N0 i, N3 c, N5 m | at N0: `∅` → `k^* o^*` | x0 at N0 → x0 − 1; x1 at N3 → x1 + 1; x2 at N5 → x2 − 1; z0 → 1; z1 → 1 | 454901, 455001, 455101, … |
| 4 | 564 | L D→D | N1 g, N5 b, N6 a |  | x0 at N1 → x0 + 1; x1 at N5 → x1 + 1; x2 at N6 → x2 − 1 | 227831, 227931, 228031, … |
| 5 | 352 | L F→A | N0 i, N5 e, N7 n | at N0: `∅` → `k^* o^*` | x0 at N0 → x0 − 1; x1 at N5 → x1 + 1; x2 at N7 → x2 − 1; z0 → 1; z1 → 1 | 530945, 531045, 531145, … |
| 6 | 94 | L D→D | N1 g, N6 c, M m |  | x0 at N1 → x0 + 1; x1 at N6 → x1 + 1; x2 at M → x2 − 1 | 284475, 284575, 284675, … |
| 7 | 93 | L D→D | N1 c, N7 i, M k |  | x0 at N1 → x0 + 1; x1 at N7 → x1 + 1; x2 at M → x2 − 1 | 132975, 133075, 133175, … |
| 8 | 47 | L D→D | N1 g, M e, M n |  | x0 at N1 → x0 + 1; x1 at M → x1 + 1; x2 at M → x2 − 1 | 294119, 294219, 294319, … |

**Phase level, side L.** 16 phase starts, 15 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1 | L E→E | N1 b, M b, F6 n | at M: `a^* l^* m^*` → `c^* d^* e^* f^*` | x0 at N1 → x0 + 16; x1 at M → x1 + 9; x2 at F6 → x2 − 4; z0 → 4; z1 → 1; z2 → 3; z3 → 1 | 1200644 |
| 2 | 1 | L E→D | none | at N0: `a^* b^* c^* d^* e^* f^* g^* h^* i^* q^* b^* c^* d^* e^* f^* n^* o^* j^* k^* d^* n^* j^*` → `t^* c^* d^* e^* f^* g^* h^* i^* j^* k^* a^* l^* m^* n^* s^* k^* d^* m^* n^* r^* s^* b^* c^*` | z0 → 1; z1 → 1326; z2 → 1; z3 → 760; z4 → 1; z5 → 566; z6 → 1; z7 → 3; z8 → 1; z9 → 93; z10 → 49; z11 → 1; … | 88798978 |
| 3 | 1 | L D→D | N1 c, N7 i, M a | at M: `j^* k^*` → `q^* b^*` | x0 at N1 → x0 + 96; x1 at N7 → x1 + 93; x2 at M → x2 − 3; z0 → 1; z1 → 3 | 13231330 |
| 4 | 1 | L D→D | N1 c, M b, M m | at M: `a^* l^*` → `c^* d^*` | x0 at N1 → x0 + 49; x1 at M → x1 + 46; x2 at M → x2 − 3; z0 → 3; z1 → 1 | 7110961 |
| 5 | 1 | L D→D | N1 c, M c, M n | at M: `m^*` → `e^* f^*` | x0 at N1 → x0 + 26; x1 at M → x1 + 23; x2 at M → x2 − 4; z0 → 3; z1 → 1 | 3871868 |
| 6 | 1 | L D→D | F5 m | at N0: `t^* c^* d^* e^* f^* g^* h^* i^* q^* b^* c^* d^* e^* f^* n^* s^* k^*` → `n^* g^* r^* s^* o^* j^* k^* b^* a^* d^* m^* f^* n^* r^* s^* o^* j^* k^* b^* a^* c^*` | x0 at F5 → x0 − 5; z0 → 1; z1 → 4; z2 → 1; z3 → 1512; z4 → 1; z5 → 1; z6 → 759; z7 → 1; z8 → 566; z9 → 1; z10 → 96; … | 2565224 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---` and `python3 tools/ruledraft/deepview.py 1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---`.

## Visit rules proved in Lean

`lean/VisitRules.lean` (generated by `tools/ruledraft/autoprove.py`): 2 rules, each for every value of its variables and any tape beyond its window; together they apply to 9995 of the 19998 observed consecutive visits.

- `visit_L_1` (4998 visits): `0^inf F> 0 1 (01011)^v1+2 R` → `0^inf E> 1 1 0 1 1 (01011)^v1+2 R`
- `visit_L_2` (4997 visits): `0^inf D> (0)^2*v0+4 1 0 R` → `0^inf E> 1 1 0 1 1 (0)^2*v0+1 1 0 R`
